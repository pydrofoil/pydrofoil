from pydrofoil.effectinfo import EffectInfo, compute_all_effects
from rpython.rlib.rsre import rsre_constants

rsre_constants.V37 = False  # horrible hack, circumvent weird skip

import os
import sys
import time
from contextlib import contextmanager
from rpython.tool.pairtype import pair

from pydrofoil import (
    parse,
    types,
    binaryop,
    operations,
    supportcode,
    specialize,
)
from pydrofoil.emitfunction import emit_function_code
from pydrofoil.mangle import demangle


assert sys.maxint == 2 ** 63 - 1, "only 64 bit platforms are supported!"


class NameInfo(object):
    def __init__(self, pyname, typ, ast, write_pyname=None):
        self.pyname = pyname
        self.typ = typ
        self.ast = ast
        self.write_pyname = write_pyname

    def __repr__(self):
        return "NameInfo(%r, %r, %r, %r)" % (
            self.pyname,
            self.typ,
            self.ast,
            self.write_pyname,
        )


class Codegen(specialize.FixpointSpecializer):
    def __init__(
        self,
        promoted_registers=frozenset(),
        should_inline=None,
        entrypoints=None,
    ):
        specialize.FixpointSpecializer.__init__(self, entrypoints=entrypoints)
        self.declarations = []
        self.runtimeinit = []
        self.configinit = []
        self.code = []
        self.level = 0
        self.last_enum = 0
        self.globalnames = {}
        self.builtin_names = {}
        self.namedtypes = {}
        self.tuplestruct = {}
        # seen typs
        self.seen_typs = set()
        self.declarationcache = {}
        self.gensym = {}  # prefix -> number
        self.localnames = None
        for name, (
            spec,
            unwrapped_name,
        ) in supportcode.all_unwraps.iteritems():
            self.add_global(
                "@" + unwrapped_name, "supportcode." + unwrapped_name
            )
        self.add_global("false", "False", types.Bool())
        self.add_global("true", "True", types.Bool())
        self.add_global("bitzero", "r_uint(0)", types.Bit())
        self.add_global("bitone", "r_uint(1)", types.Bit())
        self.add_global("$zupdate_fbits", "supportcode.zupdate_fbits")
        self.add_global(
            "@vector_subrange_fixed_bv_i_i",
            "supportcode.vector_subrange_fixed_bv_i_i",
        )
        self.add_global(
            "@vector_update_subrange_fixed_bv_i_i_bv",
            "supportcode.vector_update_subrange_fixed_bv_i_i_bv",
        )
        self.add_global(
            "@slice_fixed_bv_i_i", "supportcode.slice_fixed_bv_i_i"
        )
        self.add_global(
            "@vector_subrange_o_i_i_unwrapped_res",
            "supportcode.vector_subrange_o_i_i_unwrapped_res",
        )
        self.add_global(
            "@shiftr_subrange_o_i_i_i_unwrapped_res",
            "supportcode.shiftr_subrange_o_i_i_i_unwrapped_res",
        )
        self.add_global(
            "@vector_slice_o_i_i_unwrapped_res",
            "supportcode.vector_slice_o_i_i_unwrapped_res",
        )
        self.add_global(
            "@helper_vector_update_inplace_o_i_o",
            "supportcode.helper_vector_update_inplace_o_i_o",
        )
        self.add_global("@eq_bits", "supportcode.eq_bits")
        self.add_global("@eq_bits_bv_bv", "supportcode.eq_bits_bv_bv")
        self.add_global("@neq_bits_bv_bv", "supportcode.neq_bits_bv_bv")
        self.add_global("@or_reduce_bv", "supportcode.or_reduce_bv")
        self.add_global("@eq_int_o_i", "supportcode.eq_int_o_i")
        self.add_global("@eq_int_i_i", "supportcode.eq_int_i_i")
        self.add_global(
            "@add_i_i_wrapped_res", "supportcode.add_i_i_wrapped_res"
        )
        self.add_global("@add_i_i_must_fit", "supportcode.add_i_i_must_fit")
        self.add_global(
            "@add_o_i_wrapped_res", "supportcode.add_o_i_wrapped_res"
        )
        self.add_global(
            "@add_unsigned_bv64_unsigned_bv64_wrapped_res",
            "supportcode.add_unsigned_bv64_unsigned_bv64_wrapped_res",
        )
        self.add_global(
            "@sub_unsigned_bv64_unsigned_bv64_wrapped_res",
            "supportcode.sub_unsigned_bv64_unsigned_bv64_wrapped_res",
        )
        self.add_global(
            "@lteq_add4_unsigned_bv64", "supportcode.lteq_add4_unsigned_bv64"
        )
        self.add_global(
            "@lteq_add4_unsigned_bv64_i",
            "supportcode.lteq_add4_unsigned_bv64_i",
        )
        self.add_global(
            "@tmod_unsigned_bv64_i", "supportcode.tmod_unsigned_bv64_i"
        )
        self.add_global(
            "@sub_i_i_wrapped_res", "supportcode.sub_i_i_wrapped_res"
        )
        self.add_global("@sub_i_i_must_fit", "supportcode.sub_i_i_must_fit")
        self.add_global(
            "@sub_o_i_wrapped_res", "supportcode.sub_o_i_wrapped_res"
        )
        self.add_global(
            "@sub_i_o_wrapped_res", "supportcode.sub_i_o_wrapped_res"
        )
        self.add_global(
            "@mult_i_i_wrapped_res", "supportcode.mult_i_i_wrapped_res"
        )
        self.add_global("@mult_i_i_must_fit", "supportcode.mult_i_i_must_fit")
        self.add_global(
            "@mult_o_i_wrapped_res", "supportcode.mult_o_i_wrapped_res"
        )
        self.add_global("@abs_i_wrapped_res", "supportcode.abs_i_wrapped_res")
        self.add_global("@abs_i_must_fit", "supportcode.abs_i_must_fit")
        self.add_global("@ediv_int_i_ipos", "supportcode.ediv_int_i_ipos")
        self.add_global("@emod_int_i_ipos", "supportcode.emod_int_i_ipos")
        self.add_global("@tdiv_int_i_i", "supportcode.tdiv_int_i_i")
        self.add_global("@max_i_i_must_fit", "supportcode.max_i_i_must_fit")
        self.add_global("@min_i_i_must_fit", "supportcode.min_i_i_must_fit")
        self.add_global(
            "@unsigned_bv64_rshift_int_result",
            "supportcode.unsigned_bv64_rshift_int_result",
        )
        self.add_global(
            "@shl_int_i_i_wrapped_res", "supportcode.shl_int_i_i_wrapped_res"
        )
        self.add_global(
            "@shl_int_i_i_must_fit", "supportcode.shl_int_i_i_must_fit"
        )
        self.add_global(
            "@get_slice_int_i_o_i_unwrapped_res",
            "supportcode.get_slice_int_i_o_i_unwrapped_res",
        )
        self.add_global(
            "@get_slice_int_i_i_i", "supportcode.get_slice_int_i_i_i"
        )
        self.add_global("@xor_vec_bv_bv", "supportcode.xor_vec_bv_bv")
        self.add_global("@or_vec_bv_bv", "supportcode.or_vec_bv_bv")
        self.add_global("@and_vec_bv_bv", "supportcode.and_vec_bv_bv")
        self.add_global("@not_vec_bv", "supportcode.not_vec_bv")
        self.add_global(
            "@bitvector_concat_bv_bv", "supportcode.bitvector_concat_bv_bv"
        )
        self.add_global(
            "@bitvector_concat_bv_gbv_wrapped_res",
            "supportcode.bitvector_concat_bv_gbv_wrapped_res",
        )
        self.add_global(
            "@bitvector_concat_bv_n_zeros_wrapped_res",
            "supportcode.bitvector_concat_bv_n_zeros_wrapped_res",
        )
        self.add_global(
            "@bitvector_concat_bv_gbv_truncate_to",
            "supportcode.bitvector_concat_bv_gbv_truncate_to",
        )
        self.add_global(
            "@bitvector_concat_bv_bv_n_zeros_truncate",
            "supportcode.bitvector_concat_bv_bv_n_zeros_truncate",
        )
        self.add_global(
            "@ones_zero_extended_unwrapped_res",
            "supportcode.ones_zero_extended_unwrapped_res",
        )
        self.add_global("@signed_bv", "supportcode.signed_bv")
        self.add_global(
            "@unsigned_bv_wrapped_res", "supportcode.unsigned_bv_wrapped_res"
        )
        self.add_global("@unsigned_bv", "supportcode.unsigned_bv")
        self.add_global(
            "@zero_extend_bv_i_i", "supportcode.zero_extend_bv_i_i"
        )
        self.add_global(
            "@zero_extend_o_i_unwrapped_res",
            "supportcode.zero_extend_o_i_unwrapped_res",
        )
        self.add_global(
            "@sign_extend_bv_i_i", "supportcode.sign_extend_bv_i_i"
        )
        self.add_global(
            "@sign_extend_o_i_unwrapped_res",
            "supportcode.sign_extend_o_i_unwrapped_res",
        )
        self.add_global(
            "@vector_access_bv_i", "supportcode.vector_access_bv_i"
        )
        self.add_global("@add_bits_bv_bv", "supportcode.add_bits_bv_bv")
        self.add_global("@add_bits_int_bv_i", "supportcode.add_bits_int_bv_i")
        self.add_global("@sub_bits_bv_bv", "supportcode.sub_bits_bv_bv")
        self.add_global("@sub_bits_int_bv_i", "supportcode.sub_bits_int_bv_i")
        self.add_global("@shiftl_bv_i", "supportcode.shiftl_bv_i")
        self.add_global("@shiftr_bv_i", "supportcode.shiftr_bv_i")
        self.add_global("@arith_shiftr_bv_i", "supportcode.arith_shiftr_bv_i")
        self.add_global(
            "@length_unwrapped_res", "supportcode.length_unwrapped_res"
        )
        self.add_global(
            "@vec_length_unwrapped_res", "supportcode.vec_length_unwrapped_res"
        )
        self.add_global(
            "@truncate_unwrapped_res", "supportcode.truncate_unwrapped_res"
        )
        self.add_global("@truncate_bv_i", "supportcode.truncate_bv_i")
        self.add_global("@replicate_bv_i_i", "supportcode.replicate_bv_i_i")
        self.add_global(
            "@platform_read_mem_o_i_bv_i",
            "supportcode.platform_read_mem_o_i_bv_i",
        )
        self.add_global(
            "@fast_read_mem_i_bv_i_isfetch",
            "supportcode.fast_read_mem_i_bv_i_isfetch",
        )
        self.add_global("@lt_unsigned64", "supportcode.lt_unsigned64")
        self.add_global("@lteq_unsigned64", "supportcode.lteq_unsigned64")
        self.add_global("@gt_unsigned64", "supportcode.gt_unsigned64")
        self.add_global("@sail_unsigned", "supportcode.sail_unsigned")
        self.add_global("@gteq_unsigned64", "supportcode.gteq_unsigned64")
        self.add_global(
            "@pack_smallfixedbitvector", "supportcode.pack_smallfixedbitvector"
        )
        self.add_global("@pack_machineint", "supportcode.pack_machineint")
        self.add_global(
            "@packed_field_cast_smallfixedbitvector",
            "supportcode.packed_field_cast_smallfixedbitvector",
        )
        self.add_global(
            "@packed_field_int_to_int64",
            "supportcode.packed_field_int_to_int64",
        )
        self.add_global("zsail_assert", "supportcode.sail_assert")
        self.add_global("UINT64_C", "supportcode.uint64c")
        self.add_global("NULL", "None")
        self.add_global(
            "have_exception",
            "machine.have_exception",
            types.Bool(),
            write_pyname="machine.have_exception",
        )
        self.add_global(
            "throw_location",
            "machine.throw_location",
            types.String(),
            write_pyname="machine.throw_location",
        )
        self.promoted_registers = promoted_registers
        self.all_registers = {}
        self.inlinable_functions = {}
        # a function that returns True, False or None
        self.should_inline = (
            should_inline if should_inline is not None else lambda name: None
        )
        self.let_values = {}
        self.config = None  # set if the model has a runtime configuration
        self.keep_instr_announce = False
        # (graphs, funcs, args, kwargs) to emit at the end
        self._all_graphs = []
        self._effect_infos = None

    def add_global(self, name, pyname, typ=None, ast=None, write_pyname=None):
        assert isinstance(typ, types.Type) or typ is None
        if name in self.globalnames:
            assert isinstance(ast, parse.GlobalVal)
            assert ast == self.globalnames[name].ast
            return
        self.globalnames[name] = NameInfo(pyname, typ, ast, write_pyname)

    def add_named_type(self, name, pyname, typ, ast):
        assert isinstance(typ, types.Type)
        assert name not in self.namedtypes
        self.namedtypes[name] = NameInfo(pyname, typ, ast)

    def get_named_type(self, name):
        return self.namedtypes[name].typ

    def add_local(self, name, pyname, typ, ast):
        assert isinstance(typ, types.Type)
        self.localnames[name] = NameInfo(pyname, typ, ast, pyname)

    def getname(self, name):
        if self.localnames is None or name not in self.localnames:
            return self.globalnames[name].pyname
        return name

    def getinfo(self, name):
        if self.localnames is not None and name in self.localnames:
            return self.localnames[name]
        else:
            return self.globalnames[name]

    def gettyp(self, name):
        return self.getinfo(name).typ

    @contextmanager
    def enter_scope(self, ast):
        old_localnames = self.localnames
        self.localnames = {}
        yield
        if ast:
            ast.localnames = self.localnames
        self.localnames = old_localnames

    @contextmanager
    def emit_indent(self, line=None):
        if line is not None:
            self.emit(line)
        self.level += 1
        yield
        self.level -= 1

    @contextmanager
    def emit_code_type(self, attr):
        oldlevel = self.level
        self.level = 0
        oldcode = self.code
        self.code = getattr(self, attr)
        yield
        assert self.level == 0
        self.code = oldcode
        self.level = oldlevel

    def emit(self, line=""):
        if (
            self.level == 0
            and line.startswith(("def ", "class "))
            and not (self.code and self.code[-1].startswith("@"))
        ):
            self.code.append("")
        if not line.strip():
            self.code.append("")
        else:
            self.code.append("    " * self.level + line)

    def emit_declaration(self, line):
        self.declarations.append(line)

    @contextmanager
    def cached_declaration(self, key, nameprefix):
        tup = key, nameprefix
        if tup in self.declarationcache:
            self.dummy = []
            with self.emit_code_type("dummy"):
                yield self.declarationcache[tup]
        else:
            num = self.gensym.get(nameprefix, 0) + 1
            self.gensym[nameprefix] = num
            name = self.declarationcache[tup] = "%s_%s" % (nameprefix, num)
            with self.emit_code_type("declarations"):
                yield name

    def getcode(self):
        self.finish_graphs()
        res = ["\n".join(self.declarations)]
        res.append(
            "def let_init(machine):\n    "
            + "\n    ".join(self.runtimeinit or ["pass"])
        )
        if self.config:
            self.config.emit_code()
        res.append("\n".join(self.code))
        res.append("let_init(Machine)")
        return "\n\n".join(res)

    def emit_extra_graph(self, graph, functyp):
        pyname = "func_" + graph.name
        self.add_global(graph.name, pyname, functyp)

        def emit_extra(graph, codegen):
            args = [arg.name for arg in graph.args]
            arg_is_unit = [
                arg.resolved_type is types.Unit() for arg in graph.args
            ]
            joined_args = ", ".join(args)
            first = "def %s(machine, %s):" % (pyname, joined_args)
            is_pure = graph in codegen._purified_graphs
            if is_pure:
                # regular:
                # def f(machine, a, b, c):
                #     body_generated_from_graph

                # if pure:
                # def f(machine, a, b, c):
                #     if jit.isconstant(a) and jit.isconstant(b) and jit.isconstant(c):
                #         return elidable_f(a, b, c)
                #     return impl_f(machine, a, b, c)
                # @jit.elidable
                # def elidable_f(a, b, c):
                #     return f_impl(None, a, b, c)
                # def impl_f(machine, a, b, c):
                #     body_generated_from_graph
                impl_func = "impl_%s" % pyname
                impl_call = "return %s(machine, %s)" % (
                    impl_func,
                    joined_args,
                )
                elidable_func = "elidable_%s" % pyname
                with codegen.emit_indent(first):
                    is_constant_checks = []
                    for arg, is_unit in zip(args, arg_is_unit):
                        if not is_unit:
                            is_constant_checks.append(
                                "jit.isconstant(%s)" % arg
                            )
                    with codegen.emit_indent(
                        "if %s:" % " and ".join(is_constant_checks)
                    ):
                        codegen.emit(
                            "return %s(%s)" % (elidable_func, joined_args)
                        )
                    codegen.emit(impl_call)
                codegen.emit("@jit.elidable")
                with codegen.emit_indent(
                    "def %s(%s):" % (elidable_func, joined_args)
                ):
                    codegen.emit("machine = None")
                    codegen.emit(impl_call)
                first = "def %s(machine, %s):" % (impl_func, joined_args)

            with codegen.emit_indent(first):
                emit_function_code(graph, None, codegen)
            argument_converters = (
                "["
                + ", ".join(
                    [arg.resolved_type.convert_from_pypy for arg in graph.args]
                )
                + "]"
            )
            result_converter = functyp.restype.convert_to_pypy
            codegen.emit(
                "Machine._all_functions.append((%r, %r, %s, %s, %s, %r))"
                % (
                    pyname,
                    demangle(graph.name).replace(
                        "speciali\x8cd", "specialized"
                    ),
                    pyname,
                    argument_converters,
                    result_converter,
                    repr(functyp),
                )
            )

        self.add_graph(graph, emit_extra)

    def add_graph(self, graph, emit_function=None, *args, **kwargs):
        if emit_function is None:
            emit_function = self.emit_regular_function
            args = (graph.name,)
        self.schedule_graph_specialization(graph)
        self._all_graphs.append((graph, emit_function, args, kwargs))

    def _optimize_with_effect_info(self):
        from pydrofoil.ir import print_stats, cse_field_reads, cse_global_reads

        self._effect_infos = compute_all_effects(
            self.all_graph_by_name, self.method_graphs_by_name
        )
        for graph in self.all_graph_by_name.itervalues():
            cse_field_reads(graph, self)
            cse_global_reads(graph, self)

    def _interprocedural_range_analysis(self):
        from pydrofoil.absinterp import apply_interprocedural_optimizations

        apply_interprocedural_optimizations(self)

    def _purify_graphs(self):
        from pydrofoil.ir.purify import purify_all_graphs

        purified = purify_all_graphs(self)
        self._purified_graphs = purified

    def finish_graphs(self):
        self.print_persistent_msg("============== FINISHING ==============")
        from pydrofoil.ir import print_stats

        t1 = time.time()
        self._optimize_with_effect_info()
        self._interprocedural_range_analysis()
        self._purify_graphs()
        self.specialize_all()
        unspecialized_graphs = []
        if self.program_entrypoints is None:
            program_entrypoints_graphs = [g for g, _, _, _ in self._all_graphs]
        else:
            program_entrypoints = self.program_entrypoints + [
                "zinitializze_registers"
            ]
            program_entrypoints_graphs = []
            for name in program_entrypoints:
                if name in self.all_graph_by_name:
                    program_entrypoints_graphs.append(
                        self.all_graph_by_name[name]
                    )
                elif name in self.method_graphs_by_name:
                    for graph in self.method_graphs_by_name[name].values():
                        program_entrypoints_graphs.append(graph)
                else:
                    assert 0, "should be unreachable"
        extra_graphs = self.extract_needed_extra_graphs(
            program_entrypoints_graphs
        )
        graphs_to_emit = set(program_entrypoints_graphs)
        for graph, typ in extra_graphs:
            if typ is not None:
                self.emit_extra_graph(graph, typ)
            graphs_to_emit.add(graph)
        for graph, func, args, kwargs in self._all_graphs:
            if graph in graphs_to_emit:
                func(graph, self, *args, **kwargs)
        t2 = time.time()
        self.print_persistent_msg("DONE, took seconds", round(t2 - t1, 2))
        print_stats()

    def add_struct_type(self, name, pyname, structtyp, ast=None):
        if structtyp in self.seen_typs:
            return
        self.seen_typs.add(structtyp)
        # if sum(bits_needed(typ) for typ in structtyp.typs) <= 64:
        #    import pdb;pdb.set_trace()
        self.add_named_type(name, pyname, structtyp, ast)
        uninit_arg = []
        with self.emit_code_type("declarations"), self.emit_indent(
            "class %s(supportcode.ObjectBase):" % pyname
        ):
            self.emit("_field_info = []")
            for fieldname, fieldtyp in zip(structtyp.names, structtyp.typs):
                self.emit(
                    "_field_info.append((%r, %s, %s, %r, %r))"
                    % (
                        fieldname,
                        fieldtyp.convert_to_pypy,
                        fieldtyp.convert_from_pypy,
                        repr(fieldtyp),
                        demangle(fieldname),
                    )
                )
            self.emit("@objectmodel.always_inline")
            with self.emit_indent(
                "def __init__(self, %s):" % ", ".join(structtyp.names)
            ):
                for arg, fieldtyp in zip(
                    structtyp.names, structtyp.internaltyps
                ):
                    fieldname = "self." + arg
                    self.emit(
                        fieldtyp.packed_field_write(fieldname, arg, bare=True)
                    )
                    uninit_arg.append(fieldtyp.uninitialized_value)
            # self.emit("@objectmodel.always_inline")
            with self.emit_indent("def copy_into(self, machine, res=None):"):
                self.emit(
                    "if res is None: res = objectmodel.instantiate(self.__class__)"
                )
                for arg, fieldtyp in zip(structtyp.names, structtyp.typs):
                    self.emit(
                        fieldtyp.packed_field_copy(
                            "res.%s" % arg, "self.%s" % arg
                        )
                    )
                self.emit("return res")
            self.emit("@objectmodel.always_inline")
            with self.emit_indent("def eq(self, other):"):
                self.emit("assert isinstance(other, %s)" % (pyname,))
                for arg, fieldtyp in zip(structtyp.names, structtyp.typs):
                    leftfield = fieldtyp.packed_field_read("self.%s" % arg)
                    rightfield = fieldtyp.packed_field_read("other.%s" % arg)
                    self.emit(
                        "if %s: return False"
                        % (
                            fieldtyp.make_op_code_special_neq(
                                None,
                                (leftfield, rightfield),
                                (fieldtyp, fieldtyp),
                                types.Bool(),
                            )
                        )
                    )
                self.emit("return True")
            emit_pypy_typ = False
            if len(structtyp.names) == 1:  # for now
                name = structtyp.names[0]
                fieldtyp = structtyp.fieldtyps[name]
                internalfieldtyp = structtyp.internalfieldtyps[name]
                self.emit(
                    "_convert_from = staticmethod(%s)"
                    % fieldtyp.convert_from_pypy
                )
                self.emit(
                    "_convert_to = staticmethod(%s)" % fieldtyp.convert_to_pypy
                )
                self.emit("@staticmethod")
                with self.emit_indent("def convert_to_pypy(space, self):"):
                    self.emit(
                        "return %s._convert_to(space, %s)"
                        % (pyname, internalfieldtyp.packed_field_read(
                            "self.%s" % name))
                    )
                self.emit("@staticmethod")
                with self.emit_indent(
                    "def convert_from_pypy(space, w_value):"
                ):
                    value = "%s._convert_from(space, w_value)" % (pyname,)
                    if isinstance(internalfieldtyp, types.Packed):
                        value = fieldtyp.packed_field_pack(value)
                    self.emit("return %s(%s)" % (pyname, value))
            elif structtyp.tuplestruct:
                self.emit("@staticmethod")
                with self.emit_indent("def convert_to_pypy(space, self):"):
                    self.emit("return space.newtuple([")
                    for name in structtyp.names:
                        fieldtyp = structtyp.fieldtyps[name]
                        internalfieldtyp = structtyp.internalfieldtyps[name]
                        field = internalfieldtyp.packed_field_read(
                            "self.%s" % name
                        )
                        self.emit(
                            "    %s(space, %s),"
                            % (fieldtyp.convert_to_pypy, field)
                        )
                    self.emit("])")
                self.emit("@staticmethod")
                with self.emit_indent(
                    "def convert_from_pypy(space, w_value):"
                ):
                    self.emit(
                        "args = space.unpackiterable_unroll(w_value, %s)"
                        % (len(structtyp.names),)
                    )
                    self.emit("return %s(" % pyname)
                    for index, name in enumerate(structtyp.names):
                        fieldtyp = structtyp.fieldtyps[name]
                        internalfieldtyp = structtyp.internalfieldtyps[name]
                        value = "%s(space, args[%s])" % (
                            fieldtyp.convert_from_pypy,
                            index,
                        )
                        if isinstance(internalfieldtyp, types.Packed):
                            value = fieldtyp.packed_field_pack(value)
                        self.emit("    %s," % (value,))
                    self.emit(")")
            else:
                emit_pypy_typ = True
                self.emit("@staticmethod")
                with self.emit_indent("def convert_to_pypy(space, self):"):
                    self.emit("return self")
                self.emit("@staticmethod")
                with self.emit_indent(
                    "def convert_from_pypy(space, w_value):"
                ):
                    self.emit("return space.interp_w(%s, w_value)" % (pyname,))
            structtyp.convert_to_pypy = "%s.convert_to_pypy" % pyname
            structtyp.convert_from_pypy = "%s.convert_from_pypy" % pyname
        if emit_pypy_typ:
            self.emit(
                "Machine._all_type_names.append((%r, %r, %s, %r))"
                % (pyname, demangle(structtyp.name), pyname, repr(structtyp))
            )

        structtyp.uninitialized_value = "%s(%s)" % (
            pyname,
            ", ".join(uninit_arg),
        )

    def get_effects(self, function_name):
        # type: (str) -> EffectInfo | None
        if self._effect_infos is None:
            return None  # only available after all CFGs are generated
        return self._effect_infos.get(function_name)


def parse_and_make_code(
    s,
    support_code,
    promoted_registers=set(),
    should_inline=None,
    entrypoints=None,
    config_schema=None,
    fixed_config=None,
    keep_instr_announce=False,
):
    """ config_schema and fixed_config are only needed for models that have a
    runtime configuration. They are strings with the JSON schema that Sail
    generates for the model, and with the values that were already fixed when
    the IR was generated. Calls of instr_announce are removed, unless
    keep_instr_announce is true. """
    from pydrofoil.infer import infer
    from pydrofoil.configcode import ConfigCodegen, uses_config

    t1 = time.time()
    ast = parse.parser.parse(parse.lexer.lex(s))
    t2 = time.time()
    print "parsing took", round(t2 - t1, 2)
    context = infer(ast)
    t3 = time.time()
    print "infer took", round(t3 - t2, 2)
    c = Codegen(
        promoted_registers,
        should_inline=should_inline,
        entrypoints=entrypoints,
    )
    c.keep_instr_announce = keep_instr_announce
    if uses_config(s, ast):
        c.config = ConfigCodegen(c, ast, config_schema, fixed_config)
    with c.emit_code_type("declarations"):
        c.emit("from rpython.rlib import jit")
        c.emit("from rpython.rlib.rbigint import rbigint")
        c.emit("from rpython.rlib import objectmodel")
        c.emit("from rpython.rlib.rarithmetic import r_uint, intmask")
        c.emit("import operator")
        c.emit(support_code)
        c.emit("from pydrofoil import bitvector")
        c.emit("from pydrofoil.bitvector import Integer")
        c.emit("class Lets(supportcode.LetsBase): pass")
        c.emit("class Machine(supportcode.RegistersBase):")
        c.emit("    _immutable_fields_ = ['g']")
        c.emit("    _all_register_names = []")
        c.emit("    _all_type_names = []")
        c.emit("    _all_functions = []")
        c.emit("    l = Lets()")
        if c.config:
            c.config.emit_machine_init()
        else:
            c.emit("    def __init__(self):")
            c.emit(
                "        self.l  = Machine.l; func_zinitializze_registers(self, ())"
            )
            c.emit("        self.g = supportcode.Globals()")
        c.emit("UninitInt = bitvector.Integer.fromint(-0xfefee)")
    ast.make_code(c)
    return c.getcode()


# ____________________________________________________________
# declarations


class __extend__(parse.BaseAst):
    def is_constant(self, codegen):
        return False


class __extend__(parse.File):
    def make_code(self, codegen):
        import traceback

        failure_count = 0
        t1 = time.time()
        for index, decl in enumerate(self.declarations):
            codegen.print_highlevel_task(
                "MAKING IR FOR %s/%s" % (index, len(self.declarations)),
                type(decl).__name__,
                getattr(decl, "name", decl),
            )
            try:
                decl.make_code(codegen)
            except Exception as e:
                import pdb

                if os.getenv("GITHUB_ACTIONS") is None and hasattr(pdb, "xpm"):
                    pdb.xpm()
                print failure_count, "COULDN'T GENERATE CODE FOR", index, getattr(
                    decl, "name", decl
                )
                print (traceback.format_exc())
                failure_count += 1
                codegen.level = 0
            codegen.emit()
        t2 = time.time()
        codegen.print_persistent_msg(
            "AST WALKING DONE, took seconds:", round(t2 - t1, 2)
        )
        if failure_count:
            raise Exception(
                "couldn't generate code for %s declarations, see above"
                % failure_count
            )


class __extend__(parse.Declaration):
    def make_code(self, codegen):
        raise NotImplementedError("abstract base class")


class __extend__(parse.Enum):
    def resolve_type(self, codegen):
        return types.Enum(self.name, tuple(self.names))

    def make_code(self, codegen):
        name = "Enum_" + self.name
        typ = self.resolve_type(codegen)
        self.pyname = name
        codegen.add_global(self.name, self.pyname, typ, self)
        with codegen.emit_code_type("declarations"):
            with codegen.emit_indent(
                "class %s(supportcode.ObjectBase):" % name
            ):
                for index, name in enumerate(
                    self.names, start=codegen.last_enum
                ):
                    codegen.add_global(
                        name, "%s.%s" % (self.pyname, name), typ, self
                    )
                    codegen.emit("%s = %s" % (name, index))
                codegen.emit("@staticmethod")
                with codegen.emit_indent("def convert_to_uint(e):"):
                    codegen.emit(
                        "return r_uint(e - %s.%s)"
                        % (self.pyname, self.names[0])
                    )

                codegen.emit("@staticmethod")
                with codegen.emit_indent("def convert_from_uint(u):"):
                    codegen.emit(
                        "res = intmask(u) + %s.%s"
                        % (self.pyname, self.names[0])
                    )
                    codegen.emit(
                        "assert res <= %s.%s" % (self.pyname, self.names[-1])
                    )
                    codegen.emit("return res")

                codegen.last_enum += len(self.names) + 1  # gap of 1
                codegen.add_named_type(self.name, self.pyname, typ, self)
                typ.uninitialized_value = "-1"
                # dicts instead of chains of comparisons: enums can have
                # more variants than a JIT code can have constants
                codegen.emit(
                    "_names_to_values = {%s}"
                    % ", ".join(
                        "%r: %s" % (demangle(name), name)
                        for name in self.names
                    )
                )
                codegen.emit(
                    "_values_to_names = {%s}"
                    % ", ".join(
                        "%s: %r" % (name, demangle(name))
                        for name in self.names
                    )
                )
                codegen.emit("@staticmethod")
                codegen.emit("@jit.elidable")
                with codegen.emit_indent("def convert_name_to_value(name):"):
                    codegen.emit(
                        "res = %s._names_to_values.get(name, -1)" % self.pyname
                    )
                    codegen.emit("if res == -1: raise ValueError")
                    codegen.emit("return res")
                codegen.emit("@staticmethod")
                codegen.emit("@jit.elidable")
                with codegen.emit_indent("def convert_value_to_name(value):"):
                    codegen.emit(
                        "res = %s._values_to_names.get(value, None)"
                        % self.pyname
                    )
                    codegen.emit("if res is None: raise ValueError")
                    codegen.emit("return res")
                typ.convert_to_pypy = (
                    "supportcode.generate_convert_to_pypy_enum(%s, %r)"
                    % (self.pyname, demangle(self.name))
                )
                typ.convert_from_pypy = (
                    "supportcode.generate_convert_from_pypy_enum(%s, %r)"
                    % (self.pyname, demangle(self.name))
                )


class __extend__(parse.Union):
    def make_code(self, codegen):
        name = "Union_" + self.name
        self.pyname = name
        # pre-declare the types
        rtyps = [typ.resolve_type(codegen) for typ in self.types]
        with codegen.emit_code_type("declarations"):
            self.pynames = []
            names = tuple(self.names)
            uniontyp = types.Union(self.name, names, tuple(rtyps))
            codegen.add_named_type(self.name, self.pyname, uniontyp, self)
            uniontyp.compact_union = False
            bits = bits_needed(uniontyp)
            if bits <= 64:
                uniontyp.compact_union = True
                self._implement_compact_union(codegen, uniontyp)
                return
            with codegen.emit_indent(
                "class %s(supportcode.ObjectBase):" % name
            ):
                codegen.emit("_all_subclasses = []")
                codegen.emit("@objectmodel.always_inline")
                with codegen.emit_indent("def eq(self, other):"):
                    codegen.emit("return False")
            codegen.emit("%s.singleton = %s()" % (name, name))
            uniontyp.uninitialized_value = "%s.singleton" % (name,)
            with codegen.emit_indent(
                "def convert_from_pypy_%s(space, w_arg):" % self.name
            ):
                codegen.emit("return space.interp_w(%s, w_arg)" % (name,))
            with codegen.emit_indent(
                "def convert_to_pypy_%s(space, arg):" % self.name
            ):
                codegen.emit("return arg")
            codegen.emit(
                "Machine._all_type_names.append((%r, %r, %s, %r))"
                % (name, demangle(self.name), name, repr(uniontyp))
            )
            for name, typ in zip(self.names, self.types):
                rtyp = typ.resolve_type(codegen)
                pyname = self.pyname + "_" + name
                codegen.add_global(name, pyname, uniontyp, self)
                self.pynames.append(pyname)
                with codegen.emit_indent(
                    "class %s(%s):" % (pyname, self.pyname)
                ):
                    codegen.emit("_field_info = []")
                    # default field values
                    if isinstance(rtyp, types.Struct):
                        for fieldname, internalfieldtyp in sorted(
                            rtyp.internalfieldtyps.iteritems()
                        ):
                            codegen.emit(
                                internalfieldtyp.packed_field_write(
                                    fieldname,
                                    internalfieldtyp.uninitialized_value,
                                    bare=True,
                                )
                            )
                        for fieldname, internalfieldtyp in sorted(
                            rtyp.internalfieldtyps.iteritems()
                        ):
                            fieldtyp = rtyp.fieldtyps[fieldname]
                            getter = None
                            if isinstance(internalfieldtyp, types.Packed):
                                getter = "get_" + fieldname
                                with codegen.emit_indent(
                                    "def %s(self):" % (getter,)
                                ):
                                    codegen.emit(
                                        "return %s"
                                        % fieldtyp.packed_field_read(
                                            "self.%s" % fieldname
                                        )
                                    )
                            codegen.emit(
                                "_field_info.append((%r, %s, %s, %r, %r, %s))"
                                % (
                                    fieldname,
                                    fieldtyp.convert_to_pypy,
                                    fieldtyp.convert_from_pypy,
                                    repr(fieldtyp),
                                    demangle(fieldname),
                                    getter,
                                )
                            )
                    elif rtyp is not types.Unit():
                        codegen.emit("a = %s" % (rtyp.uninitialized_value,))
                        codegen.emit(
                            "_field_info.append(('a', %s, %s, %r, '?', None))"
                            % (
                                rtyp.convert_to_pypy,
                                rtyp.convert_from_pypy,
                                repr(rtyp),
                            )
                        )
                    codegen.emit()
                    self.make_init(codegen, rtyp, typ, pyname)
                    self.make_eq(codegen, rtyp, typ, pyname)
                    self.make_convert(codegen, rtyp, typ, pyname)
                    self.make_check_variant(codegen, rtyp, typ, pyname)
                if rtyp is types.Unit():
                    codegen.emit("%s.singleton = %s(())" % (pyname, pyname))
                if type(rtyp) is types.Enum:
                    # for enum union options, we make singletons
                    for enum_value in rtyp.elements:
                        subclassname = "%s_%s" % (pyname, enum_value)
                        with codegen.emit_indent(
                            "class %s(%s):" % (subclassname, pyname)
                        ):
                            codegen.emit(
                                "a = %s" % (codegen.getname(enum_value),)
                            )
                        codegen.emit(
                            "%s.singleton = %s()"
                            % (subclassname, subclassname)
                        )
                codegen.emit(
                    "%s._all_subclasses.append((%r, %r, %s))"
                    % (self.pyname, pyname, demangle(name), pyname)
                )

            if uniontyp.is_bitvector_option():
                self.make_packed_option(codegen, uniontyp)

        if self.name == "zexception":
            codegen.add_global(
                "current_exception",
                "machine.current_exception",
                uniontyp,
                self,
                "machine.current_exception",
            )

    def make_packed_option(self, codegen, uniontyp):
        index = uniontyp.typs.index(types.Unit())
        none_pyname = self.pynames[index]
        some_pyname = self.pynames[1 - index]
        for pyname, value in [
            (none_pyname, "(-1, r_uint(0), None)"),
            (some_pyname, "self.a.pack()"),
        ]:
            with codegen.emit_indent("def pack_option(self):"):
                codegen.emit("return %s" % value)
            codegen.emit("%s.pack_option = pack_option" % (pyname,))
        # never called, the base class is only used for the uninitialized value
        with codegen.emit_indent("def pack_option(self):"):
            codegen.emit("return (-1, r_uint(0), None)")
        codegen.emit("%s.pack_option = pack_option" % (self.pyname,))
        codegen.emit("@objectmodel.always_inline")
        with codegen.emit_indent("def unpack_option(width, val, data):"):
            codegen.emit("if width < 0: return %s.singleton" % (none_pyname,))
            codegen.emit(
                "return %s(bitvector.BitVector.unpack(width, val, data))"
                % (some_pyname,)
            )
        codegen.emit(
            "%s.unpack_option = staticmethod(unpack_option)" % (self.pyname,)
        )

    def make_init(self, codegen, rtyp, typ, pyname):
        if type(rtyp) is types.Enum:
            codegen.emit("@staticmethod")
            codegen.emit("@objectmodel.specialize.arg_or_var(0)")
            with codegen.emit_indent("def construct(a):"):
                for enum_value in rtyp.elements:
                    codegen.emit(
                        "if a == %s: return %s_%s.singleton"
                        % (codegen.getname(enum_value), pyname, enum_value)
                    )
                codegen.emit("raise ValueError")
            return
        with codegen.emit_indent("def __init__(self, a):"):
            if rtyp is types.Unit():
                codegen.emit("pass")
            elif isinstance(rtyp, types.Struct):
                codegen.emit("# %s" % typ)
                for fieldname, fieldtyp in sorted(rtyp.fieldtyps.iteritems()):
                    codegen.emit(
                        fieldtyp.packed_field_copy(
                            "self.%s" % fieldname, "a.%s" % (fieldname,)
                        )
                    )
            else:
                codegen.emit("self.a = a # %s" % (typ,))

    def make_eq(self, codegen, rtyp, typ, pyname):
        codegen.emit("@objectmodel.always_inline")
        with codegen.emit_indent("def eq(self, other):"):
            codegen.emit("if not isinstance(other, %s): return False" % pyname)
            codegen.emit("if type(self) is not type(other): return False")
            codegen.emit("assert isinstance(other, %s)" % pyname)
            if rtyp is types.Unit():
                codegen.emit("return True")
                return
            elif isinstance(rtyp, types.Struct):
                codegen.emit("# %s" % typ)
                for fieldname, fieldtyp in sorted(rtyp.fieldtyps.iteritems()):
                    codegen.emit(
                        "if %s: return False"
                        % (
                            fieldtyp.make_op_code_special_neq(
                                None,
                                (
                                    fieldtyp.packed_field_read(
                                        "self.%s" % fieldname
                                    ),
                                    fieldtyp.packed_field_read(
                                        "other.%s" % fieldname
                                    ),
                                ),
                                (fieldtyp, fieldtyp),
                                types.Bool(),
                            )
                        )
                    )
            else:
                codegen.emit(
                    "if %s: return False # %s"
                    % (
                        rtyp.make_op_code_special_neq(
                            None,
                            ("self.a", "other.a"),
                            (rtyp, rtyp),
                            types.Bool(),
                        ),
                        typ,
                    )
                )
            codegen.emit("return True")

    def make_convert(self, codegen, rtyp, typ, pyname):
        codegen.emit("@staticmethod")
        codegen.emit("@objectmodel.always_inline")
        with codegen.emit_indent("def convert(inst):"):
            with codegen.emit_indent("if isinstance(inst, %s):" % pyname):
                if rtyp is types.Unit():
                    codegen.emit("return ()")
                elif isinstance(rtyp, types.Struct):
                    codegen.emit("res = %s" % rtyp.uninitialized_value)
                    for fieldname, fieldtyp in sorted(
                        rtyp.fieldtyps.iteritems()
                    ):
                        codegen.emit(
                            fieldtyp.packed_field_copy(
                                "res.%s" % fieldname, "inst.%s" % (fieldname,)
                            )
                        )
                    codegen.emit("return res")
                else:
                    codegen.emit("return inst.a")
            with codegen.emit_indent("else:"):
                codegen.emit("raise TypeError")

    def make_check_variant(self, codegen, rtyp, typ, pyname):
        codegen.emit("@staticmethod")
        codegen.emit("@objectmodel.always_inline")
        with codegen.emit_indent("def check_variant(inst):"):
            codegen.emit("return isinstance(inst, %s)" % pyname)

    def constructor(self, info, op, args, argtyps):
        if info.typ.compact_union or (
            len(argtyps) == 1 and type(argtyps[0]) is types.Enum
        ):
            return "%s.construct(%s)" % (op, args)
        if argtyps == [types.Unit()]:
            return "%s.singleton" % (op,)
        return "%s(%s)" % (op, args)

    def _implement_compact_union(self, codegen, uniontyp):
        from rpython.rlib.rarithmetic import r_uint

        bits_tag = len(uniontyp.typs).bit_length()
        with codegen.emit_indent(
            "class %s(object): # only used as namespace" % self.pyname
        ):
            codegen.emit("SHIFT = %s" % (bits_tag,))
            codegen.emit("TAG_MASK = 0x%x" % ((1 << bits_tag) - 1,))

            for number, (name, typ) in enumerate(zip(self.names, self.types)):
                codegen.emit("%s_tag = r_uint(0x%x)" % (name, number))
            number += 1
            uninitialized_value = r_uint(
                hash(str(uniontyp))
            )  # deterministic and based on the type
            uninitialized_value = (uninitialized_value << bits_tag) | number
            codegen.emit("UNINIT = r_uint(0x%x)" % (uninitialized_value,))
        uniontyp.uninitialized_value = "%s.UNINIT" % (self.pyname,)
        for name, typ in zip(self.names, self.types):
            rtyp = typ.resolve_type(codegen)
            pyname = self.pyname + "_" + name
            codegen.add_global(name, pyname, uniontyp, self)
            self.pynames.append(pyname)
            with codegen.emit_indent("class %s(%s):" % (pyname, self.pyname)):
                codegen.emit("# typ: %s" % rtyp)
                codegen.emit("@staticmethod")
                codegen.emit("@objectmodel.specialize.arg_or_var(0)")
                with codegen.emit_indent("def construct(a):"):
                    codegen.emit("tag = %s.%s_tag" % (self.pyname, name))
                    converted = to_uint_bits(codegen, rtyp, "a")
                    codegen.emit(
                        "return (%s << %s.SHIFT) | tag"
                        % (converted, self.pyname)
                    )
                codegen.emit()
                codegen.emit("@staticmethod")
                codegen.emit("@objectmodel.specialize.arg_or_var(0)")
                with codegen.emit_indent("def check_variant(a):"):
                    codegen.emit("tag = %s.%s_tag" % (self.pyname, name))
                    codegen.emit(
                        "return a & %s.TAG_MASK == tag" % (self.pyname,)
                    )
                codegen.emit()
                codegen.emit("@staticmethod")
                codegen.emit("@objectmodel.specialize.arg_or_var(0)")
                with codegen.emit_indent("def convert(u):"):
                    codegen.emit("tag = %s.%s_tag" % (self.pyname, name))
                    codegen.emit(
                        "assert u & %s.TAG_MASK == tag" % (self.pyname,)
                    )
                    codegen.emit("u >>= %s.SHIFT" % (self.pyname,))
                    converted = from_uint_bits(codegen, rtyp, "u")
                    codegen.emit("return %s" % (converted,))
        # python support, bit messy
        wrapped_basename = self.pyname + "_W"
        with codegen.emit_indent(
            "class %s(supportcode.ObjectBase):" % (wrapped_basename,)
        ):
            codegen.emit("_all_subclasses = []")
            codegen.emit("_field_info = []")
            codegen.emit("@staticmethod")
            codegen.emit("@objectmodel.specialize.arg_or_var(0)")
            with codegen.emit_indent("def convert_to_pypy(a):"):
                for name, typ, pyname in zip(
                    self.names, self.types, self.pynames
                ):
                    with codegen.emit_indent(
                        "if %s.check_variant(a):" % (pyname,)
                    ):
                        codegen.emit(
                            "return %s_W(%s.convert(a))" % (pyname, pyname)
                        )
                codegen.emit("assert 0, 'unreachable'")
            with codegen.emit_indent("def to_sail(self):"):
                codegen.emit(
                    "raise NotImplementedError('abstract base class')"
                )
            with codegen.emit_indent("def eq(self, other):"):
                codegen.emit(
                    "if not isinstance(other, %s): return False"
                    % wrapped_basename
                )
                codegen.emit("return self.to_sail() == other.to_sail()")
        for name, typ, pyname in zip(self.names, self.types, self.pynames):
            wrapped_pyname = pyname + "_W"
            with codegen.emit_indent(
                "class %s(%s):" % (wrapped_pyname, wrapped_basename)
            ):
                rtyp = typ.resolve_type(codegen)
                codegen.emit("val = %s" % rtyp.uninitialized_value)
                codegen.emit("_field_info = []")
                with codegen.emit_indent("def __init__(self, a):"):
                    codegen.emit("self.val = a")
                with codegen.emit_indent("def to_sail(self):"):
                    codegen.emit("return %s.construct(self.val)" % (pyname,))
                codegen.emit(
                    "_field_info.append(('val', %s, %s, %r, '?', None))"
                    % (
                        rtyp.convert_to_pypy,
                        rtyp.convert_from_pypy,
                        repr(rtyp),
                    )
                )
            codegen.emit(
                "%s._all_subclasses.append((%r, %r, %s))"
                % (
                    wrapped_basename,
                    wrapped_pyname,
                    demangle(name),
                    wrapped_pyname,
                )
            )
        with codegen.emit_indent(
            "def convert_from_pypy_%s(space, w_arg):" % self.name
        ):
            codegen.emit("return w_arg.to_sail()")
        with codegen.emit_indent(
            "def convert_to_pypy_%s(space, arg):" % self.name
        ):
            codegen.emit("return %s.convert_to_pypy(arg)" % wrapped_basename)
        codegen.emit(
            "Machine._all_type_names.append((%r, %r, %s, %r))"
            % (
                self.pyname,
                demangle(self.name),
                wrapped_basename,
                repr(uniontyp),
            )
        )


def to_uint_bits(codegen, typ, name):
    if isinstance(typ, types.Enum):
        typname = codegen.getname(typ.name)
        return "%s.convert_to_uint(%s)" % (typname, name)
    elif isinstance(typ, types.SmallFixedBitVector):
        return name
    elif isinstance(typ, types.Unit):
        return "0"
    elif isinstance(typ, types.Bool):
        return "r_uint(%s)" % name
    elif isinstance(typ, types.Union):
        assert typ.compact_union
        return name
    else:
        assert 0


def from_uint_bits(codegen, typ, name):
    if isinstance(typ, types.Enum):
        typname = codegen.getname(typ.name)
        return "%s.convert_from_uint(%s)" % (typname, name)
    elif isinstance(typ, types.SmallFixedBitVector):
        return "supportcode.debug_check_bv_fits(%s, %s)" % (name, typ.width)
    elif isinstance(typ, types.Unit):
        return ()
    elif isinstance(typ, types.Bool):
        return "bool(%s)" % name
    elif isinstance(typ, types.Union):
        assert typ.compact_union
        return name
    else:
        assert 0


def bits_needed(typ):
    if isinstance(typ, types.Enum):
        return len(typ.elements).bit_length()
    elif isinstance(typ, types.SmallFixedBitVector):
        return typ.width
    elif isinstance(typ, types.Unit):
        return 1
    elif isinstance(typ, types.Bool):
        return 1
    # elif isinstance(typ, types.Struct):
    #    return sum(bits_needed(typ) for typ in typ.typs)
    elif isinstance(typ, types.Union):
        bits_tag = len(typ.typs).bit_length()  # over-approximation
        return max(bits_needed(typ) for typ in typ.typs) + bits_tag
    # elif isinstance(typ, (types.String, types.GenericBitVector, types.Int)):
    #    return sys.maxint
    return sys.maxint


class __extend__(parse.Struct):
    def make_code(self, codegen):
        name = self.name
        pyname = "Struct_" + name
        self.pyname = pyname
        # predeclare types
        typs = [typ.resolve_type(codegen) for typ in self.types]
        tuplestruct = name in codegen.tuplestruct
        structtyp = types.Struct(
            name, tuple(self.names), tuple(typs), tuplestruct
        )
        codegen.add_struct_type(name, pyname, structtyp, ast=self)


class __extend__(parse.GlobalVal):
    def make_code(self, codegen):
        typ = self.typ.resolve_type(
            codegen
        )  # XXX should use self.resolve_type?
        if self.definition is not None:
            name = eval(self.definition)
            if "->" in name:
                if name == "%i->%i64":
                    name = "int_to_int64"
                elif name == "%i64->%i":
                    name = "int64_to_int"
                elif name == "%string->%i":
                    name = "string_to_int"
                elif name == "%string->%real":
                    name = "string_to_real"
                elif name == "%vec(%bv)->%vec(%bv8)":
                    name = "vec_gbv_to_vec_bv8"
                elif name == "%vec(%bv)->%vec(%bv16)":
                    name = "vec_gbv_to_vec_bv16"
                else:
                    import pdb

                    pdb.set_trace()
            if name == "not":
                name = "not_"
            if name == "print":
                name = "print_"
            funcname = "supportcode.%s" % (name,)

            if name == "cons":
                funcname = self.resolved_type.restype.pyname
            elif (
                isinstance(typ.restype, types.Struct)
                and typ.restype.tuplestruct
            ):
                funcname = self._make_tuple_wrapper(codegen, typ, funcname)
            codegen.add_global(self.name, funcname, typ, self)
            codegen.builtin_names[self.name] = name
        else:
            # a sail function, invent the name now
            pyname = "func_" + self.name
            codegen.add_global(self.name, pyname, typ, self)


    def _make_tuple_wrapper(self, codegen, typ, funcname):
        # the support code returns an RPython tuple, which the wrapper
        # turns into an instance of the struct that sail uses for the tuple
        pyname = "extern_" + self.name
        args = ", ".join(["a%s" % i for i in range(len(typ.argument_list))])
        restyp = typ.restype
        structname = codegen.namedtypes[restyp.name].pyname
        codegen.emit("@objectmodel.try_inline")
        with codegen.emit_indent("def %s(machine, %s):" % (pyname, args)):
            codegen.emit("res = %s(machine, %s)" % (funcname, args))
            fields = ", ".join(
                ["res[%s]" % i for i in range(len(restyp.names))]
            )
            codegen.emit("return %s(%s)" % (structname, fields))
        return pyname


class __extend__(parse.Abstract):
    def make_code(self, codegen):
        typ = self.typ.resolve_type(
            codegen
        )  # XXX should use self.resolve_type?
        pyname = "func_" + self.name
        codegen.add_global(self.name, pyname, typ, self)
        codegen.emit("# %s" % self)
        codegen.emit("def %s(*args): return ()" % (pyname,))


class __extend__(parse.Register):
    def make_code(self, codegen):
        from pydrofoil.ir import construct_ir

        self.pyname = "_reg_%s" % (self.name,)
        typ = self.typ.resolve_type(codegen)
        read_pyname = write_pyname = "machine.%s" % self.pyname
        default = "Machine.%s = %s" % (self.pyname, typ.uninitialized_value)
        is_packed = False
        if self.name in codegen.promoted_registers:
            read_pyname = "jit.promote(%s)" % write_pyname
        elif isinstance(typ, types.Struct):
            register_ref_name = self.make_register_ref(codegen, read_pyname)
            read_pyname = "%s.deref(machine)" % (register_ref_name,)
            write_pyname = "%s.update_with(machine, %%s)" % (
                register_ref_name,
            )
        elif isinstance(typ, types.Union) and typ.is_bitvector_option():
            # don't allocate an object for the option and one for the bitvector
            names = "machine.%s_width, machine.%s_val, machine.%s_data" % (
                (self.pyname,) * 3
            )
            read_pyname = "%s.unpack_option(%s)" % (
                codegen.namedtypes[typ.name].pyname,
                names,
            )
            write_pyname = "(%s) = %%s.pack_option()" % (names,)
            # no default for self.pyname, code that still uses it should fail
            default = "%s = -1, r_uint(0), None" % (
                names.replace("machine.", "Machine."),
            )
            is_packed = True
        else:
            read_pyname = typ.packed_field_read(read_pyname)
            write_pyname = typ.packed_field_write(
                write_pyname, "%s"
            )  # bit too much string processing magic
            # if the type is packed, this sets the fields, not self.pyname
            default = typ.packed_field_write(
                "Machine.%s" % self.pyname, typ.uninitialized_value
            )
            is_packed = typ.packed_field_size is not None
        codegen.all_registers[self.name] = self
        codegen.add_global(self.name, read_pyname, typ, self, write_pyname)
        with codegen.emit_code_type("declarations"):
            codegen.emit(default)
            # functions to access the register from the outside, they hide how it
            # is stored
            read = write = "machine.%s" % self.pyname
            if is_packed:
                read, write = read_pyname, write_pyname
            if "%s" not in write:
                write += " = %s"
            with codegen.emit_indent("def read%s(machine):" % self.pyname):
                codegen.emit("return %s" % read)
            with codegen.emit_indent(
                "def write%s(machine, value):" % self.pyname
            ):
                codegen.emit(write % "value")
            codegen.emit(
                "Machine._all_register_names.append((read%s, write%s, %r, %s, %s, %r))"
                % (
                    self.pyname,
                    self.pyname,
                    demangle(self.name),
                    typ.convert_to_pypy,
                    typ.convert_from_pypy,
                    repr(typ),
                )
            )

        if self.body is None:
            return
        graph = construct_ir(self, codegen, singleblock=True)

        def emit_register(graph, codegen):
            with codegen.emit_code_type(
                init_code_type(self, codegen)
            ), codegen.enter_scope(self):
                emit_function_code(graph, self, codegen)

        codegen.add_graph(graph, emit_register)
        if codegen.program_entrypoints:
            codegen.program_entrypoints.append(graph.name)

    def make_register_ref(self, codegen, read_pyname=None):
        if hasattr(self, "register_ref_name"):
            return self.register_ref_name
        if read_pyname is None:
            read_pyname = codegen.globalnames[self.name].pyname
        typ = self.typ.resolve_type(codegen)
        name = "ref_%s" % (self.pyname,)
        with codegen.cached_declaration(self.name, name) as pyname:
            with codegen.emit_indent(
                "class %s(supportcode.RegRef):" % (pyname,)
            ):
                with codegen.emit_indent("def deref(self, machine):"):
                    codegen.emit("return %s" % (read_pyname,))
                with codegen.emit_indent(
                    "def update_with(self, machine, res):"
                ):
                    if isinstance(typ, types.Struct):
                        codegen.emit(
                            "res.copy_into(machine, machine.%s)"
                            % (self.pyname,)
                        )
                    else:
                        codegen.emit("assert 0, 'not implemented'")
            codegen.emit("%s = %s() # singleton" % (pyname, pyname))
            self.register_ref_name = pyname
        return pyname


def iterblockops(blocks):
    for blockpc, block in sorted(blocks.items()):
        for op in block:
            yield blockpc, op


class __extend__(parse.Function):
    def make_code(self, codegen):
        from pydrofoil.ir import construct_ir, should_inline
        from pydrofoil.specialize import (
            Specializer,
            usefully_specializable,
            enum_switch_arg_indexes,
        )
        from pydrofoil.splitgraph import split_completely

        pyname = codegen.getname(self.name)
        assert pyname.startswith("func_")
        # if codegen.globalnames[self.name].pyname is not None:
        #    print "duplicate!", self.name, codegen.globalnames[self.name].pyname
        #    return
        self.pyname = pyname
        typ = codegen.globalnames[self.name].ast.typ
        blocks = self._prepare_blocks()
        if self.detect_union_switch(blocks[0]):
            codegen.print_debug_msg("making method!", self.name)
            self._emit_methods(blocks, codegen)
            argument_converters = (
                "["
                + ", ".join(
                    [
                        arg.convert_from_pypy
                        for arg in self.resolved_type.argtype.elements
                    ]
                )
                + "]"
            )
            result_converter = self.resolved_type.restype.convert_to_pypy
            codegen.emit(
                "Machine._all_functions.append((%r, %r, %s, %s, %s, %r))"
                % (
                    pyname,
                    demangle(self.name),
                    pyname,
                    argument_converters,
                    result_converter,
                    repr(self.resolved_type),
                )
            )
            return
        codegen.print_debug_msg("making SSA IR")
        graph = construct_ir(self, codegen)
        inlinable = should_inline(graph, codegen.should_inline)
        if inlinable:
            codegen.inlinable_functions[self.name] = graph
        elif (
            graph.has_more_than_n_blocks(150)
            and not (graph.has_loop and usefully_specializable(graph))
            and not (
                enum_switch_arg_indexes(graph) and usefully_specializable(graph)
            )
        ):
            codegen.print_debug_msg("splitting", self.name)
            functyp = codegen.globalnames[self.name].typ
            for graph2, graph2typ in split_completely(
                graph, self, functyp, codegen
            ):
                codegen.add_global(graph2.name, graph2.name, graph2typ)
                codegen.add_graph(
                    graph2, self.emit_regular_function, graph2.name
                )
        else:
            if usefully_specializable(graph):
                codegen.specialization_functions[self.name] = Specializer(
                    graph, codegen
                )

        codegen.add_graph(graph, self.emit_regular_function, pyname)
        del self.body  # save memory, don't need to keep the parse tree around

    def emit_regular_function(self, graph, codegen, pyname):
        from pydrofoil.ir import Return

        functyp = self.resolved_type
        if graph.name != self.name:
            # a part of a function that was split, it has its own arguments
            functyp = codegen.globalnames[graph.name].typ

        with self._scope(codegen, pyname, actual_args=graph.args):
            emit_function_code(graph, self, codegen)
        argument_converters = (
            "["
            + ", ".join(
                [arg.resolved_type.convert_from_pypy for arg in graph.args]
            )
            + "]"
        )
        result_converter = None
        for block in graph.iterblocks():
            if isinstance(block.next, Return):
                result_converter = (
                    block.next.value.resolved_type.convert_to_pypy
                )
        codegen.emit(
            "Machine._all_functions.append((%r, %r, %s, %s, %s, %r))"
            % (
                pyname,
                demangle(graph.name),
                pyname,
                argument_converters,
                result_converter,
                repr(functyp),
            )
        )
        codegen.emit()

    @contextmanager
    def _scope(
        self, codegen, pyname, method=False, actual_args=None, pure=False
    ):
        # extra_args is a list of tuples (name, typ)
        if actual_args is not None:
            args = [arg.name for arg in actual_args]
        else:
            args = self.args
        if not method:
            first = "def %s(machine, %s):" % (pyname, ", ".join(args))
        else:
            # bit messy, need the self
            first = "def %s(%s, machine, %s):" % (
                pyname,
                args[0],
                ", ".join(args[1:]),
            )
        typ = codegen.globalnames[self.name].typ
        with codegen.enter_scope(self), codegen.emit_indent(first):
            if self.name in codegen.inlinable_functions:
                codegen.emit("# inlinable")
            codegen.add_local("return", "return_", typ.restype, self)
            for i, arg in enumerate(self.args):
                codegen.add_local(arg, arg, typ.argtype.elements[i], self)
            if actual_args:
                for arg in actual_args:
                    codegen.add_local(
                        arg.name, arg.name, arg.resolved_type, self
                    )
            yield

    def _prepare_blocks(self):
        # bring operations into a block format:
        # a dictionary {label-as-int: [list of operations]}
        # every list of operations ends with a goto, return or failure

        # first check which ops can be jumped to
        jumptargets = {getattr(op, "target", 0) for op in self.body}
        for i, op in enumerate(self.body):
            if isinstance(op, parse.ConditionalJump):
                jumptargets.add(i + 1)

        # now split into blocks
        blocks = {}
        for i, op in enumerate(self.body):
            if i in jumptargets:
                blocks[i] = block = []
            block.append(op)

        # insert goto at the end to make have no "fall throughs"
        for blockpc, block in sorted(blocks.items()):
            lastop = block[-1]
            if lastop.end_of_block:
                continue
            block.append(parse.Goto(blockpc + len(block)))
        return blocks

    @staticmethod
    def _compute_entrycounts(blocks):
        entrycounts = {0: 1}  # pc, count
        for pc, block in blocks.iteritems():
            for op in block:
                if isinstance(op, (parse.Goto, parse.ConditionalJump)):
                    entrycounts[op.target] = entrycounts.get(op.target, 0) + 1
        return entrycounts

    def _find_first_non_decl(self, block):
        # return first operation that's not a declaration
        for op in block:
            if isinstance(op, parse.LocalVarDeclaration):
                continue
            return op

    def detect_union_switch(self, block):
        # heuristic: if the function starts with a switch on the first
        # argument, turn it into a method
        op = self._find_first_non_decl(block)
        if self._is_union_switch(op):
            return op
        else:
            return None

    def _is_union_switch(self, op):
        return (
            isinstance(op, parse.ConditionalJump)
            and isinstance(op.condition, parse.UnionVariantCheck)
            and isinstance(op.condition.var, parse.Var)
            and op.condition.var.name == self.args[0]
        )

    def _emit_methods(self, blocks, codegen):
        from pydrofoil.ir import build_ssa, should_inline

        typ = codegen.globalnames[self.name].typ
        uniontyp = typ.argtype.elements[0]
        # make the implementations
        switches = []
        curr_offset = 0
        while 1:
            curr_block = blocks[curr_offset]
            op = self.detect_union_switch(curr_block)
            if op is None:
                switches.append((curr_block, curr_offset, None))
                break
            switches.append((curr_block, curr_offset, op))
            curr_offset = op.target
        generated_for_class = {}
        all_graphs = {}
        codegen.method_graphs_by_name[self.name] = all_graphs
        for i, (block, oldpc, cond) in enumerate(switches):
            if cond is not None:
                clsname = codegen.getname(cond.condition.variant)
                known_cls = cond.condition.variant
            else:
                clsname = codegen.namedtypes[uniontyp.name].pyname
                known_cls = None
            if clsname in generated_for_class:
                continue
            copyblock = []
            # add all var declarations of all the previous blocks
            for prevblock, _, prevcond in switches[:i]:
                copyblock.extend(prevblock[: prevblock.index(prevcond)])
            # now add all operations except the condition
            b = block[:]
            if cond:
                del b[block.index(cond)]
            copyblock.extend(b)
            local_blocks = self._find_reachable(
                copyblock, oldpc, blocks, known_cls
            )
            propername = self.name
            try:
                self.name += "_" + (
                    cond.condition.variant if cond else "default"
                )
                graph = build_ssa(
                    local_blocks, self, self.args, codegen, startpc=oldpc
                )
                pyname = self.name
            finally:
                self.name = propername
            generated_for_class[clsname] = pyname, known_cls
            codegen.add_global(graph.name, graph.name, typ)
            codegen.add_graph(graph, self.emit_method, pyname, clsname)
            inlinable = should_inline(graph, codegen.should_inline)
            if inlinable:
                codegen.inlinable_functions[graph.name] = graph
            if codegen.program_entrypoints:
                codegen.program_entrypoints.append(graph.name)
            all_graphs[cond.condition.variant if cond else None] = graph
        # make method calling function
        with self._scope(codegen, self.pyname):
            if uniontyp.compact_union:
                # ouch, need to implement tag-based dispatch
                default = None
                basename = codegen.namedtypes[uniontyp.name].pyname
                codegen.emit(
                    "tag = %s & %s.TAG_MASK"
                    % (
                        self.args[0],
                        basename,
                    )
                )
                prefix = ""
                for clsname, (
                    pyname,
                    known_cls,
                ) in generated_for_class.iteritems():
                    if not known_cls:
                        default = pyname
                        continue
                    with codegen.emit_indent(
                        "%sif tag == %s.%s_tag:"
                        % (prefix, basename, known_cls)
                    ):
                        codegen.emit(
                            "return %s(machine, %s, %s)"
                            % (pyname, self.args[0], ", ".join(self.args[1:]))
                        )
                    prefix = "el"
                if default:
                    with codegen.emit_indent("else:"):
                        codegen.emit(
                            "return %s(machine, %s, %s)"
                            % (default, self.args[0], ", ".join(self.args[1:]))
                        )
                codegen.emit("assert 0, 'should be unreachable'")
            else:
                basename = codegen.namedtypes[uniontyp.name].pyname
                codegen.emit(
                    "return %s.meth_%s(machine, %s)"
                    % (self.args[0], self.name, ", ".join(self.args[1:]))
                )

    def emit_method(self, graph, codegen, pyname, clsname):
        with self._scope(codegen, pyname, method=True):
            emit_function_code(graph, self, codegen)
        codegen.emit("%s.meth_%s = %s" % (clsname, self.name, pyname))
        codegen.emit("%s_static = %s" % (pyname, pyname))
        with self._scope(codegen, pyname):
            args = self.args
            codegen.emit(
                "return %s_static(%s, machine, %s)"
                % (pyname, args[0], ", ".join(args[1:]))
            )

    def _find_reachable(self, block, blockpc, blocks, known_cls=None):
        # return all the blocks reachable from "block", where self.args[0] is
        # know to be an instance of known_cls
        def process(index, current):
            current = current[:]
            for i, op in enumerate(current):
                if self._is_union_switch(op):
                    if op.condition.variant == known_cls:
                        # always True: can remove
                        current[i] = None
                        continue
                    elif known_cls is not None:
                        # always false, replace with Goto
                        current[i] = parse.Goto(op.target)
                        del current[i + 1 :]
                if isinstance(op, (parse.Goto, parse.ConditionalJump)):
                    if op.target not in added:
                        added.add(op.target)
                        assert op.target in blocks
                        todo.append(op.target)
            res.append((index, [op for op in current if op is not None]))

        added = set()
        res = []
        todo = []
        process(blockpc, block)
        while todo:
            index = todo.pop()
            current = blocks[index]
            process(index, current)
        return {k: v for k, v in res}


class __extend__(parse.Pragma):
    def make_code(self, codegen):
        codegen.emit("# %s" % (self,))
        if self.name == "tuplestruct":
            codegen.tuplestruct[self.content[0]] = self


class __extend__(parse.Files):
    def make_code(self, codegen):
        codegen.emit("# %s" % (self,))


def init_code_type(ast, codegen):
    """ Lets and the initial values of registers are usually computed during
    translation. If they depend on the configuration, it needs to be done when a
    machine is created. """
    if codegen.config and codegen.config.depends_on_config(ast.name):
        return "configinit"
    return "runtimeinit"


class __extend__(parse.ConfigType):
    def make_code(self, codegen):
        typ = self.typ.resolve_type(codegen)
        name = codegen.config.add_setting(self.key, typ)
        pyname = codegen.globalnames[name].pyname
        codegen.add_global(self.name, pyname, typ, self)
        codegen.config.copy_limits(name, self.name)


class __extend__(parse.Let):
    def make_code(self, codegen):
        from pydrofoil.ir import construct_ir, extract_global_value

        if codegen.config and codegen.config.depends_on_config(self.name):
            pyname = codegen.config.add_let(self.name)
        else:
            pyname = "machine.l.%s" % self.name
        if isinstance(self.resolved_type, types.Struct):
            read_pyname = pyname + ".copy_into(machine)"
        else:
            read_pyname = pyname
        codegen.add_global(
            self.name,
            read_pyname,
            self.typ.resolve_type(codegen),
            self,
            pyname,
        )
        with codegen.emit_code_type(
            init_code_type(self, codegen)
        ), codegen.enter_scope(self):
            codegen.emit(
                " # let %s : %s"
                % (
                    self.name,
                    self.typ,
                )
            )
            graph = construct_ir(self, codegen, singleblock=True)
            emit_function_code(graph, self, codegen)
            value = extract_global_value(graph, self.name)
            if value is not None:
                codegen.let_values[self.name] = value


# ____________________________________________________________
# types


class __extend__(parse.Type):
    def resolve_type(self, codegen):
        raise NotImplementedError


class __extend__(parse.NamedType):
    def resolve_type(self, codegen):
        name = self.name
        if name == "%bool":
            return types.Bool()
        if name == "%i":
            return types.Int()
        if name == "%bv":
            return types.GenericBitVector()
        if name.startswith("%bv"):
            size = int(name[3:])
            if size <= 64:
                return types.SmallFixedBitVector(size)
            else:
                return types.BigFixedBitVector(size)
        if name == "%unit":
            return types.Unit()
        if name == "%i64":
            return types.MachineInt()
        if name == "%bit":
            return types.Bit()
        if name == "%string":
            return types.String()
        if name == "%real":
            return types.Real()
        assert False, "unknown type"


class __extend__(parse.EnumType):
    def resolve_type(self, codegen):
        return codegen.get_named_type(self.name)


class __extend__(parse.UnionType):
    def resolve_type(self, codegen):
        return codegen.get_named_type(self.name)


class __extend__(parse.StructType):
    def resolve_type(self, codegen):
        return codegen.get_named_type(self.name)


class __extend__(parse.ListType):
    def resolve_type(self, codegen):
        typ = types.List(self.typ.resolve_type(codegen))
        with codegen.cached_declaration(typ, "List") as pyname:
            with codegen.emit_indent(
                "class %s(supportcode.ObjectBase): # %s" % (pyname, self)
            ):
                codegen.emit("_immutable_fields_ = ['head', 'tail']")
                codegen.emit(
                    "def __init__(self, machine, head, tail): self.head, self.tail = head, tail"
                )
            typ.pyname = pyname
        return typ


class __extend__(parse.FunctionType):
    def resolve_type(self, codegen):
        return types.Function(
            self.argtype.resolve_type(codegen),
            self.restype.resolve_type(codegen),
        )


class __extend__(parse.RefType):
    def resolve_type(self, codegen):
        return types.Ref(self.refto.resolve_type(codegen))


class __extend__(parse.VecType):
    def resolve_type(self, codegen):
        return types.Vec(self.of.resolve_type(codegen))


class __extend__(parse.FVecType):
    def resolve_type(self, codegen):
        return types.FVec(self.number, self.of.resolve_type(codegen))


class __extend__(parse.TupleType):
    def resolve_type(self, codegen):
        # tuples are only used for FunctionType arguments now
        typ = types.Tuple(
            tuple([e.resolve_type(codegen) for e in self.elements])
        )
        typ.uninitialized_value = "unreachable"
        return typ


def can_constfold(op):
    return op in {"supportcode.int64_to_int"}


def constfold(op, sargs, ast, codegen):
    if op == "supportcode.int64_to_int":
        name = "smallintconst%s" % sargs[0]
        name = name.replace("-", "_minus_")
        with codegen.cached_declaration(sargs[0], name) as pyname:
            codegen.emit(
                "%s = bitvector.SmallInteger(%s)" % (pyname, sargs[0])
            )
        return pyname
    else:
        assert 0
