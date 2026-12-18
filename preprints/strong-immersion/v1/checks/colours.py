"""Left-to-right colouring of Lemma 6.4 and its trail checks."""

from collections import Counter

from common import vertices_on


def colour(line, packings, b, independent_rng=None):
    assignments, wire_colours = [], {}
    for i, packing in enumerate(packings):
        labels = [None] * len(packing.paths)
        if independent_rng is None:
            for j, path in enumerate(packing.paths):
                start = path.vertices[0]
                if start in line.wires[i]:
                    labels[j] = wire_colours[start]
        available = [c for c in range(1, b + 1) if c not in labels]
        if independent_rng is not None:
            independent_rng.shuffle(available)
        for j, path in enumerate(packing.paths):
            if labels[j] is None and (path.vertices[0] in line.wires[i]
                                      or path.vertices[-1] in line.wires[i + 1]):
                labels[j] = available.pop(0)
        for j, label in enumerate(labels):
            if available and label is None:
                labels[j] = available.pop(0)
        for path, c in zip(packing.paths, labels):
            if path.vertices[-1] in line.wires[i + 1]:
                wire_colours[path.vertices[-1]] = c
        assignments.append(labels)
    return assignments, wire_colours


def by_colour(packing, assignments):
    return {c: path for c, path in zip(assignments, packing.paths) if c is not None}


def check_colouring(line, packings, assignments, b, totals):
    for i, (packing, labels) in enumerate(zip(packings, assignments)):
        assert Counter(c for c in labels if c is not None) == Counter(range(1, b + 1))
        for path, c in zip(packing.paths, labels):
            if c is None:
                assert (path.vertices[0], path.vertices[-1]) == tuple(line.sites[i:i + 2])
            totals["coloured paths" if c is not None else "ordinary paths"] += 1
        cut_labels = [labels[index] for index in packing.by_cut.values()]
        assert Counter(c for c in cut_labels if c is not None) == Counter(range(1, b + 1))
    by_band = [by_colour(packing, labels) for packing, labels in zip(packings, assignments)]
    violations = 0
    for i in range(1, len(line.sites) - 1):
        previous, current = by_band[i - 1:i + 1]
        for c in range(1, b + 1):
            violations += previous[c].vertices[-1] != current[c].vertices[0]
            totals["consecutive-band colour checks"] += 1
    return violations


def trails(line, packings, assignments, wire_colours, b):
    for wires in line.wires:
        assert len(wires) == len({wire_colours[v] for v in wires})
    by_band = [by_colour(packing, labels) for packing, labels in zip(packings, assignments)]
    result = {}
    for c in range(1, b + 1):
        route = tuple(e for band in by_band for e in band[c].edges)
        assert len(route) == len(set(route))
        assert vertices_on(line.subdivided.edges, line.sites[0], route)[-1] == line.sites[-1]
        result[c] = route
    return result
