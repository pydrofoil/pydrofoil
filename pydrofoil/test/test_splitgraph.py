import pytest

from pydrofoil.types import *
from pydrofoil.ir import *
from pydrofoil.splitgraph import split_completely, has_cycle
from pydrofoil.test.test_ir import FakeCodeGen

TYP = Function(Tuple((MachineInt(),)), MachineInt())


def make_loop(arg):
    """ the equivalent of: i = 0; while i != arg: i += 1; return i """
    start, header, body, exit = [Block() for _ in range(4)]
    start.next = Goto(header, None)
    i = header.emit_phi([start, body], [MachineIntConstant(0), None], MachineInt())
    cond = header.emit(Operation, '@eq', [i, arg], Bool(), None, None)
    header.next = ConditionalGoto(cond, exit, body, None)
    i.prevvalues[1] = body.emit(
        Operation, '@iadd', [i, MachineIntConstant(1)], MachineInt(), None, None)
    body.next = Goto(header, None)
    exit.next = Return(i, None)
    return start


def make_dispatch(num, loop_index=-1):
    """ a long chain of if arg == <n>: return ..., optionally with a loop in one
    of the cases """
    arg = Argument('arg', MachineInt())
    blocks = [Block() for _ in range(num)]
    for index, block in enumerate(blocks):
        if index == loop_index:
            case = make_loop(arg)
        else:
            case = Block()
            case.next = Return(MachineIntConstant(index * 10), None)
        if index == num - 1:
            block.next = Goto(case, None)
            break
        cond = block.emit(Operation, '@eq', [arg, MachineIntConstant(index)],
                          Bool(), None, None)
        block.next = ConditionalGoto(cond, case, blocks[index + 1], None)
    return Graph('f', [arg], blocks[0], loop_index >= 0)


def interpret(graphs, name, arg):
    graph = graphs[name]
    env = {graph.args[0]: arg}
    def get(value):
        if isinstance(value, MachineIntConstant):
            return value.number
        return env[value]
    prev, block = None, graph.startblock
    while 1:
        for op in block.operations:
            if isinstance(op, Phi):
                env[op] = get(op.prevvalues[op.prevblocks.index(prev)])
            elif op.name == '@eq':
                env[op] = get(op.args[0]) == get(op.args[1])
            elif op.name == '@iadd':
                env[op] = get(op.args[0]) + get(op.args[1])
            else:
                env[op] = interpret(graphs, op.name, *map(get, op.args))
        next = block.next
        if isinstance(next, Return):
            return get(next.value)
        prev = block
        if isinstance(next, Goto):
            block = next.target
        elif get(next.booleanvalue):
            block = next.truetarget
        else:
            block = next.falsetarget


@pytest.mark.parametrize("loop_index", [-1, 0, 1, 25, 30, 48, 49])
def test_split(loop_index):
    graph = make_dispatch(50, loop_index)
    graphs = {"f": graph}
    for graph2, typ in split_completely(graph, None, TYP, FakeCodeGen(), 10):
        graphs[graph2.name] = graph2
    assert len(graphs) > 2
    for g in graphs.values():
        g.check()
        assert g.has_loop == has_cycle(g)
    # the loop is in one of the parts only
    assert sum(g.has_loop for g in graphs.values()) == (loop_index >= 0)
    for i in range(50):
        expected = i if i == loop_index else i * 10
        assert interpret(graphs, "f", i) == expected


def test_has_cycle():
    assert not has_cycle(make_dispatch(5000))
    assert has_cycle(make_dispatch(5000, 4000))
