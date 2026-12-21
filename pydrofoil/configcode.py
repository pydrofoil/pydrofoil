""" Generate the code for the runtime configuration of a model.

The settings are stored as immutable fields of an instance of the generated
class Config, which is stored on machine.g. Lets that depend on the
configuration are stored there too, they are computed when a machine is
created.
"""

from pydrofoil import configschema, jsonparser, parse, types
from pydrofoil.ir import CONFIG_READ_NAME
from pydrofoil.mangle import demangle


def _used_names(ast):
    """ Return the set of all names that are used somewhere in ast. """
    res = set()
    todo = [ast]
    while todo:
        ast = todo.pop()
        if isinstance(ast, (list, tuple)):
            todo.extend(ast)
        elif isinstance(ast, parse.BaseAst):
            if hasattr(ast, "name"):
                res.add(ast.name)
            todo.extend(ast.__dict__.itervalues())
    return res


def uses_config(source, ast):
    """ source is the IR as a string, looking through the whole AST would be
    slow for big models. """
    return CONFIG_READ_NAME in source or any(
        isinstance(decl, parse.ConfigType) for decl in ast.declarations
    )


def find_dependent_names(ast):
    """ Return the names of all the functions, lets, registers and types that
    need the configuration, directly or indirectly. """
    used_by = {}  # name -> set of the declarations that use it
    todo = []
    for decl in ast.declarations:
        if isinstance(decl, parse.ConfigType):
            todo.append(decl.name)
        elif isinstance(decl, (parse.Function, parse.Let, parse.Register)):
            for name in _used_names(decl.body):
                used_by.setdefault(name, set()).add(decl.name)
    todo.append(CONFIG_READ_NAME)
    res = set()
    while todo:
        name = todo.pop()
        if name not in res:
            res.add(name)
            todo.extend(used_by.get(name, ()))
    return res


class ConfigCodegen(object):
    def __init__(self, codegen, ast, schema_source, fixed_source):
        if schema_source is None:
            raise ValueError("the model has a configuration, but no schema was given")
        self.codegen = codegen
        self.schema_source = schema_source
        self.fixed_source = fixed_source or "{}"
        self.schema = jsonparser.loads(schema_source)
        configschema.check_schema(self.schema)
        jsonparser.loads(self.fixed_source)  # check syntax
        self.dependent_names = find_dependent_names(ast)
        self.settings = {}  # (key, typ) -> name
        self.fields = []  # (fieldname, key, typ)
        self.lets = []
        self.limits = {}  # name of setting -> (low, high)
        self.converters = {}  # typ -> name

    def depends_on_config(self, name):
        return name in self.dependent_names

    def add_setting(self, key, typ):
        """ Return the global name under which a setting can be read """
        if (key, typ) in self.settings:
            return self.settings[key, typ]
        # the same key can be used with different types, so the number is needed
        fieldname = "s%s_%s" % (len(self.fields), key.replace(".", "_"))
        name = "config_" + fieldname
        self.settings[key, typ] = name
        self.fields.append((fieldname, key, typ))
        pyname = "_config(machine).%s" % fieldname
        if isinstance(typ, types.Struct):
            pyname += ".copy_into(machine)"
        self.codegen.add_global(name, pyname, typ)
        if typ in (types.Int(), types.MachineInt()):
            schema = configschema.find_schema(self.schema, key)
            self.limits[name] = configschema.get_limits(schema)
        return name

    def copy_limits(self, name, othername):
        if name in self.limits:
            self.limits[othername] = self.limits[name]

    def add_let(self, name):
        self.lets.append(name)
        return "_config(machine).%s" % name

    # code generation

    def emit_machine_init(self):
        emit = self.codegen.emit
        emit("    def __init__(self, config):")
        emit("        self.l = Machine.l")
        emit("        self.g = supportcode.Globals()")
        emit("        self.init_with_config(config)")
        emit("    def init_with_config(self, config):")
        emit("        self.g.config = config")
        emit("        config_init(self)")
        emit("        func_zinitializze_registers(self, ())")
        emit("@objectmodel.always_inline")
        with self.codegen.emit_indent("def _config(machine):"):
            emit("config = machine.g.config")
            emit("assert isinstance(config, Config)")
            emit("return config")

    def emit_code(self):
        codegen = self.codegen
        emit = codegen.emit
        # the JSON objects are created before translation
        emit("from pydrofoil import configsupport, jsonparser")
        emit("_config_schema = jsonparser.loads(%r)" % self.schema_source)
        emit("_config_fixed = jsonparser.loads(%r)" % self.fixed_source)
        converters = [self.converter(typ) for _, _, typ in self.fields]
        with codegen.emit_indent("class Config(configsupport.ConfigBase):"):
            names = [name for name, _, _ in self.fields] + self.lets
            emit("_attrs_ = _immutable_fields_ = %r" % (names,))
            # reads every setting, too many constants for a JIT code
            emit("@jit.dont_look_inside")
            with codegen.emit_indent("def __init__(self, json):"):
                emit("pass")
                for (fieldname, key, typ), converter in zip(self.fields, converters):
                    value = "%s(configsupport.lookup(json, %r))" % (
                        converter, key.split("."))
                    emit("self.%s = %s" % (fieldname, value))
        with codegen.emit_indent("def load_config(source):"):
            emit('""" Create a Config from a string with JSON. Raises configsupport.ConfigError """')
            emit("return Config(configsupport.load(source, _config_schema, _config_fixed))")
        emit("@jit.dont_look_inside")
        with codegen.emit_indent("def config_init(machine):"):
            emit("pass")
            for line in codegen.configinit:
                emit(line)

    def converter(self, typ):
        """ Return the name of a function that converts a JSON value to typ """
        if typ in self.converters:
            return self.converters[typ]
        simple = {
            types.Bool(): "to_bool",
            types.Unit(): "to_unit",
            types.String(): "to_string",
            types.Int(): "to_int",
            types.MachineInt(): "to_machineint",
            types.GenericBitVector(): "to_genericbitvector",
        }
        if typ in simple:
            name = "configsupport." + simple[typ]
        else:
            name = "convert_config_%s" % len(self.converters)
            self.converters[typ] = name  # don't recurse
            lines = self._converter_body(typ)
            with self.codegen.emit_indent("def %s(json): # %s" % (name, typ)):
                for line in lines:
                    self.codegen.emit(line)
        self.converters[typ] = name
        return name

    def _converter_body(self, typ):
        codegen = self.codegen
        if isinstance(typ, types.SmallFixedBitVector):
            return ["return configsupport.to_smallfixedbitvector(json, %s)" % typ.width]
        if isinstance(typ, types.BigFixedBitVector):
            return ["return configsupport.to_bigfixedbitvector(json, %s)" % typ.width]
        if isinstance(typ, types.Enum):
            lines = ["name = json.value_string()"]
            for element in typ.elements:
                lines.append("if name == %r: return %s" % (
                    demangle(element), codegen.getname(element)))
            return lines + ["raise configsupport.ConfigError(['unknown value %s' % name])"]
        if isinstance(typ, types.Struct):
            args = []
            for name in typ.names:
                value = "%s(configsupport.lookup(json, [%r]))" % (
                    self.converter(typ.fieldtyps[name]), demangle(name))
                if isinstance(typ.internalfieldtyps[name], types.Packed):
                    value = typ.fieldtyps[name].packed_field_pack(value)
                args.append(value)
            return ["return %s(" % codegen.namedtypes[typ.name].pyname] + [
                "    %s," % arg for arg in args] + [")"]
        if isinstance(typ, types.Union):
            lines = ["name = configsupport.variant(json)"]
            for name, argtyp in zip(typ.names, typ.typs):
                info = codegen.getinfo(name)
                # a variant of a polymorphic union is called "Some<b>"
                sailname = demangle(name).split("<")[0]
                value = "%s(configsupport.lookup(json, [%r]))" % (
                    self.converter(argtyp), sailname)
                lines.append("if name == %r: return %s" % (
                    sailname,
                    info.ast.constructor(info, info.pyname, value, [argtyp])))
            return lines + ["raise configsupport.ConfigError(['unknown variant %s' % name])"]
        if isinstance(typ, types.List):
            return [
                "res = None",
                "lst = json.value_array()",
                "for i in range(len(lst) - 1, -1, -1):",
                "    res = %s(None, %s(lst[i]), res)" % (typ.pyname, self.converter(typ.typ)),
                "return res",
            ]
        raise NotImplementedError("setting of type %s" % typ)
