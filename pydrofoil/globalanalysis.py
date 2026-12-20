from collections import defaultdict
from pydrofoil import ir, parse, types, supportcode

def analyze(codegen):
    # for now, find struct types that we never write to, and never take the ref
    seen_structtypes = defaultdict(list)
    never_saw_mutation = set()

    def see_value(val):
        typ = val.resolved_type
        if not isinstance(typ, types.Struct):
            return
        if typ not in seen_structtypes:
            never_saw_mutation.add(typ)
        seen_structtypes[typ].append(graph)

    for stuff in codegen._all_graphs:
        graph = stuff[0]
        for val in graph.args:
            see_value(val)
        for block in graph.iterblocks():
            for op in block.operations:
                see_value(op)
                if isinstance(op, ir.FieldWrite):
                    typ = op.args[0].resolved_type
                    never_saw_mutation.discard(typ)
                if isinstance(op, ir.RefOf):
                    import pdb;pdb.set_trace()
                if isinstance(op, ir.RefAssignment):
                    import pdb;pdb.set_trace()
    
    re_simplify = set()
    for typ in seen_structtypes:
        if typ.tuplestruct:
            continue
        if typ in never_saw_mutation:
            print "===", typ
            for graph in seen_structtypes[typ]:
                typ.tuplestruct = True # bit evil
                print "    ", graph.name
                if "SV_Params" in typ.name:
                    import pdb;pdb.set_trace()
                ir.light_simplify(graph, codegen)
