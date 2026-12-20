from collections import defaultdict
from typing import TYPE_CHECKING
from pydrofoil.ir import (
    Cast,
    FieldWrite,
    GlobalRead,
    Graph,
    GlobalWrite,
    Operation,
    FieldAccess,
    Phi,
    VectorInit,
)
from pydrofoil.types import Struct

if TYPE_CHECKING:
    from pydrofoil import makecode


class EffectInfo(object):
    def __init__(
        self,
        register_reads=frozenset(),
        register_writes=frozenset(),
        struct_reads=frozenset(),
        struct_writes=frozenset(),
        called_builtins=frozenset(),
    ):
        # type: (frozenset[str], frozenset[str], frozenset[tuple[Struct, str]], frozenset[tuple[Struct, str]], frozenset[str]) -> None
        self.register_reads = register_reads
        self.register_writes = register_writes
        self.struct_reads = struct_reads
        self.struct_writes = struct_writes
        self.called_builtins = called_builtins

    def add_register_write(self, register_name):
        # type: (str) -> EffectInfo
        return self.extend(
            EffectInfo(register_writes=frozenset({register_name}))
        )

    def add_register_read(self, register_name):
        # type: (str) -> EffectInfo
        return self.extend(
            EffectInfo(register_reads=frozenset({register_name}))
        )

    def add_struct_write(self, struct_type, field_name):
        # type: (Struct, str) -> EffectInfo
        return self.extend(
            EffectInfo(struct_writes=frozenset({(struct_type, field_name)}))
        )

    def add_struct_read(self, struct_type, field_name):
        # type: (Struct, str) -> EffectInfo
        return self.extend(
            EffectInfo(struct_reads=frozenset({(struct_type, field_name)}))
        )

    def add_called_builtin(self, builtin_name):
        # type: (str) -> EffectInfo
        return self.extend(
            EffectInfo(called_builtins=frozenset({builtin_name}))
        )

    def extend(self, other):
        # type: (EffectInfo) -> EffectInfo
        """Create a new EffectInfo with all effects from 'other' added."""
        return EffectInfo(
            self.register_reads | other.register_reads,
            self.register_writes | other.register_writes,
            self.struct_reads | other.struct_reads,
            self.struct_writes | other.struct_writes,
            self.called_builtins | other.called_builtins,
        )

    def extend_all(self, others):
        # type: (list[EffectInfo]) -> EffectInfo
        """Like calling extend with all the others, but a lot faster."""
        if not others:
            return self
        return EffectInfo(
            self.register_reads.union(*[o.register_reads for o in others]),
            self.register_writes.union(*[o.register_writes for o in others]),
            self.struct_reads.union(*[o.struct_reads for o in others]),
            self.struct_writes.union(*[o.struct_writes for o in others]),
            self.called_builtins.union(*[o.called_builtins for o in others]),
        )

    def __repr__(self):
        return (
            "EffectInfo("
            "register_reads=%s, "
            "register_writes=%s, "
            "struct_reads=%s, "
            "struct_writes=%s, "
            "called_builtins=%s)"
        ) % (
            self.register_reads,
            self.register_writes,
            self.struct_reads,
            self.struct_writes,
            self.called_builtins,
        )

    def __eq__(self, other):
        return (
            isinstance(other, EffectInfo)
            and self.register_reads == other.register_reads
            and self.register_writes == other.register_writes
            and self.struct_reads == other.struct_reads
            and self.struct_writes == other.struct_writes
            and self.called_builtins == other.called_builtins
        )

    def __ne__(self, other):
        return not self == other


BOTTOM = EffectInfo()


class _EffectComputationState(object):
    def __init__(self, graph_map, methods):
        # type: (dict[str, Graph], dict[str, dict[str, Graph]]) -> None
        self.effect_map = defaultdict(
            EffectInfo
        )  # type: dict[str, EffectInfo]
        self.caller_map = defaultdict(set)  # type: dict[str, set[str]]
        self.graph_map = graph_map
        self.methods = methods
        # graph name -> (local EffectInfo, list of callee names)
        self.local_info = {}  # type: dict[str, tuple[EffectInfo, list[str]]]

    def analyze_all(self):
        # The graphs don't change here, so their own effects and their callees
        # only need to be computed once.
        names = set(self.graph_map)
        for method_dict in self.methods.itervalues():
            for graph in method_dict.itervalues():
                names.add(graph.name)
        for graph_name in names:
            self._compute_local_info(self.graph_map[graph_name])
        # start with the callees, then most graphs are only visited once
        todo = self._callees_first(names)
        todo.reverse()
        todo_set = set(todo)
        while todo:
            graph_name = todo.pop()
            todo_set.remove(graph_name)
            effect_info, callees = self.local_info[graph_name]
            effect_info = effect_info.extend_all(
                [self.effect_map[callee_name] for callee_name in callees]
            )
            old_effects = self.effect_map[graph_name]
            self.effect_map[graph_name] = effect_info

            # Update all callers
            if old_effects != effect_info:
                for caller_name in self.caller_map[graph_name]:
                    if caller_name not in todo_set:
                        todo_set.add(caller_name)
                        todo.append(caller_name)

        return self.effect_map

    def _callees_first(self, names):
        # type: (set[str]) -> list[str]
        """Post-order of the call graph."""
        result = []
        seen = set()
        for start in names:
            if start in seen:
                continue
            seen.add(start)
            stack = [(start, iter(self.local_info[start][1]))]
            while stack:
                name, callees = stack[-1]
                for callee in callees:
                    if callee not in seen:
                        seen.add(callee)
                        stack.append(
                            (callee, iter(self.local_info[callee][1]))
                        )
                        break
                else:
                    stack.pop()
                    result.append(name)
        return result

    def _compute_local_info(self, graph):
        # type: (Graph) -> None
        builtins = set()
        all_callees = set()
        for block in graph.iterblocks():
            for op in block.operations:
                if type(op) is not Operation:
                    continue
                if op.name in self.methods:
                    for called_graph in self.methods[op.name].itervalues():
                        all_callees.add(called_graph.name)
                elif op.name in self.graph_map:
                    all_callees.add(op.name)
                else:
                    builtins.add(op.name)
        effect_info = local_effects(graph).extend(
            EffectInfo(called_builtins=frozenset(builtins))
        )
        for callee_name in all_callees:
            self.caller_map[callee_name].add(graph.name)
        self.local_info[graph.name] = effect_info, sorted(all_callees)


def _registers_of_list(value):
    # type: (Value) -> set[str]
    """ Return the names of the registers that the list value can come from. """
    result = set()
    seen = set()
    todo = [value]
    while todo:
        value = todo.pop()
        if value in seen:
            continue
        seen.add(value)
        if isinstance(value, GlobalRead):
            result.add(value.name)
        elif isinstance(value, Cast):
            todo.append(value.args[0])
        elif isinstance(value, Phi):
            todo.extend(value.prevvalues)
        else:
            # a new list, not a register
            assert isinstance(value, VectorInit), value
    return result


def local_effects(graph):
    # type: (Graph) -> EffectInfo
    register_reads = set()
    register_writes = set()
    struct_reads = set()
    struct_writes = set()
    called_builtins = set()
    for block in graph.iterblocks():
        for op in block.operations:
            if isinstance(op, GlobalWrite):
                register_writes.add(op.name)
            elif isinstance(op, GlobalRead):
                register_reads.add(op.name)
            elif isinstance(op, FieldWrite):
                struct_writes.add((op.args[0].resolved_type, op.name))
            elif isinstance(op, FieldAccess):
                struct_reads.add((op.args[0].resolved_type, op.name))
            elif isinstance(op, Operation) and op.name[0] in ("@", "$"):
                called_builtins.add(op.name)
                if op.name == "@helper_vector_update_inplace_o_i_o":
                    # _optimize_GlobalWrite has removed the GlobalWrite
                    register_writes.update(_registers_of_list(op.args[0]))

    return EffectInfo(
        frozenset(register_reads),
        frozenset(register_writes),
        frozenset(struct_reads),
        frozenset(struct_writes),
        frozenset(called_builtins),
    )


def compute_all_effects(graph_map, methods={}):
    # type: (dict[str, Graph], dict[str, dict[str, Graph]]) -> dict[str, EffectInfo]
    # TODO just pass codegen as arg
    state = _EffectComputationState(graph_map, methods)
    return state.analyze_all()


def compute_all_effects_and_call_graph(codegen):
    # type: (makecode.Codegen) -> tuple[dict[str, EffectInfo], dict[str, set[str]]]
    state = _EffectComputationState(
        codegen.all_graph_by_name, codegen.method_graphs_by_name
    )
    return state.analyze_all(), state.caller_map
