"""The witness format and verifier for Section 2.1.

Edges are globally identified keys of a dictionary mapping to endpoint pairs.
A route is a tuple of host edge keys, read from the image of the first
endpoint. Marks map vertices to their incident edge keys in prescribed order.
The default label order is equality. Supply leq for other quasi-orders.
"""

from dataclasses import dataclass, field
from operator import eq


@dataclass
class Graph:
    labels: dict
    edges: dict
    marks: dict = field(default_factory=dict)

    def degrees(self):
        degrees = dict.fromkeys(self.labels, 0)
        for u, v in self.edges.values():
            degrees[u] += 1
            degrees[v] += 1
        return degrees


class Rejected(ValueError):
    """The witness violates the definition."""


def _check_walks(pattern, host, vertex_map, routes, simple):
    if vertex_map.keys() != pattern.labels.keys():
        raise Rejected("vertex map domain")
    branch = set(vertex_map.values())
    if len(branch) != len(vertex_map) or not branch <= host.labels.keys():
        raise Rejected("vertex map is not an injection into host")
    if routes.keys() != pattern.edges.keys():
        raise Rejected("route domain")
    used = set()
    for e, (u, v) in pattern.edges.items():
        if u not in vertex_map or v not in vertex_map:
            raise Rejected("edge endpoint is missing")
        start, end = vertex_map[u], vertex_map[v]
        route = routes[e]
        if not route:
            raise Rejected("empty route")
        current = start
        seen = {start}
        for i, f in enumerate(route):
            if f not in host.edges:
                raise Rejected("unknown host edge")
            if f in used:
                raise Rejected("host edge reused")
            used.add(f)
            a, b = host.edges[f]
            if a not in host.labels or b not in host.labels:
                raise Rejected("edge endpoint is missing")
            if current == a:
                current = b
            elif current == b:
                current = a
            else:
                raise Rejected("route does not walk")
            if i < len(route) - 1:
                if current in branch:
                    raise Rejected("branch vertex inside route")
                if simple and current in seen:
                    raise Rejected("route repeats a vertex")
                seen.add(current)
            elif current != end:
                raise Rejected("wrong route endpoint")


def check_trails(pattern, host, vertex_map, walks, ends=None):
    """Check raw trails, optionally prescribing the first and last edge of each."""
    _check_walks(pattern, host, vertex_map, walks, simple=False)
    if ends is not None:
        if ends.keys() != walks.keys():
            raise Rejected("prescribed edge domain")
        for e, walk in walks.items():
            if (walk[0], walk[-1]) != ends[e]:
                raise Rejected("wrong first or last edge")
    return True


def verify(pattern, host, vertex_map, routes, leq=eq):
    """Raise Rejected for an invalid comparison and return True otherwise."""
    for graph in (pattern, host):
        incident = {v: set() for v in graph.marks}
        for e, (u, v) in graph.edges.items():
            if u not in graph.labels or v not in graph.labels:
                raise Rejected("edge endpoint is missing")
            if u == v and u in incident:
                raise Rejected("marked vertex has a loop")
            if u in incident:
                incident[u].add(e)
            if v in incident:
                incident[v].add(e)
        for v, order in graph.marks.items():
            if v not in graph.labels or len(order) != len(set(order)) or set(order) != incident[v]:
                raise Rejected("mark is not an incident-edge ordering")

    _check_walks(pattern, host, vertex_map, routes, simple=True)

    for u, v in vertex_map.items():
        if not leq(pattern.labels[u], host.labels[v]):
            raise Rejected("label decreases")
        if (u in pattern.marks) != (v in host.marks):
            raise Rejected("mark mismatch")
        if u in pattern.marks:
            source, target = pattern.marks[u], host.marks[v]
            if len(source) != len(target):
                raise Rejected("marked degree mismatch")
            if any(f not in routes[e] for e, f in zip(source, target)):
                raise Rejected("marked edge order mismatch")
    return True


def expect_rejection(pattern, host, vertex_map, routes, reason, leq=eq, *, check=verify):
    try:
        if check is verify:
            verify(pattern, host, vertex_map, routes, leq)
        else:
            check(pattern, host, vertex_map, routes)
    except Rejected as error:
        if str(error) != reason:
            raise AssertionError(f"expected {reason!r}, got {str(error)!r}") from error
    else:
        raise AssertionError(f"checker accepted control for {reason}")
