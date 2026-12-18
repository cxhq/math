"""Small multigraph construction and path utilities shared by the tests."""

from collections import defaultdict, deque
from itertools import combinations

from checker import Graph


def subsets(vertices):
    vertices = tuple(vertices)
    for size in range(len(vertices) + 1):
        for chosen in combinations(vertices, size):
            yield set(chosen)


def graph(vertices, pairs, marks=None):
    return Graph(dict.fromkeys(vertices, 0), dict(enumerate(pairs)), marks or {})


def cut(edges, side):
    return {e for e, (u, v) in edges.items() if (u in side) != (v in side)}


def identity(vertices):
    return {v: v for v in vertices}


def consolidate(original, groups, labels=None, marks=None):
    where = {v: port for port, group in groups.items() for v in group}
    edges = {}
    for e, (u, v) in original.edges.items():
        a, b = where.get(u, u), where.get(v, v)
        if a != b:
            edges[e] = a, b
    new_labels = {v: label for v, label in original.labels.items() if v not in where}
    new_labels.update({port: 0 for port in groups})
    new_labels.update(labels or {})
    new_marks = {v: order for v, order in original.marks.items() if v not in where}
    new_marks.update(marks or {})
    return Graph(new_labels, edges, new_marks)


def split(original, names, tag="stub"):
    labels = {v: label for v, label in original.labels.items() if v not in names}
    edges = {}
    for e, endpoints in original.edges.items():
        ends = []
        for i, v in enumerate(endpoints):
            if v in names:
                v, name = (tag, e, i), names[v]
                labels[v] = (tag, name)
            ends.append(v)
        edges[e] = tuple(ends)
    assert not (names.keys() & original.marks.keys())
    return Graph(labels, edges, original.marks.copy())


def vertices_on(edges, start, route):
    vertices = [start]
    for e in route:
        u, v = edges[e]
        assert vertices[-1] in (u, v), (vertices, e, (u, v))
        vertices.append(v if vertices[-1] == u else u)
    return vertices


def erase_cycles(edges, start, route):
    """Extract a path from an open walk by deleting closed subwalks."""
    pos, path = {start: 0}, []
    for e, v in zip(route, vertices_on(edges, start, route)[1:]):
        if v in pos:
            del path[pos[v]:]
            pos = {w: i for w, i in pos.items() if i <= pos[v]}
        else:
            path.append(e)
            pos[v] = len(path)
    return tuple(path)


def max_paths(edges, source, sink, with_shore=False):
    """Integral unit-capacity undirected flow with separate parallel edges.

    Adapted from old-checks/simplified-checks/check_new_lemmas.py. Cancel
    reverse flow on an augmenting path and decompose the resulting flow.
    """
    adj = defaultdict(list)
    for e, (u, v) in edges.items():
        assert u != v
        adj[u].append((e, v))
        adj[v].append((e, u))
    flow = {}
    while True:
        prev = {source: None}
        queue = deque([source])
        while queue and sink not in prev:
            u = queue.popleft()
            for e, v in adj[u]:
                if v not in prev and flow.get(e) != (u, v):
                    prev[v] = e, u
                    queue.append(v)
        if sink not in prev:
            break
        v = sink
        while v != source:
            e, u = prev[v]
            if e in flow:
                del flow[e]
            else:
                flow[e] = u, v
            v = u

    outgoing = defaultdict(list)
    for e, (u, v) in flow.items():
        outgoing[u].append((e, v))
    paths = []
    while outgoing[source]:
        route = []
        v = source
        while v != sink:
            e, v = outgoing[v].pop()
            route.append(e)
        paths.append(erase_cycles(edges, source, route))
    return (paths, set(prev)) if with_shore else paths


def transport_marks(original, host, mapping, routes):
    """Put the source orders on the first/last segment of construction routes."""
    for u, order in original.marks.items():
        host.marks[mapping[u]] = tuple(
            routes[e][0] if original.edges[e][0] == u else routes[e][-1] for e in order
        )
