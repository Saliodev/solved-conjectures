"""Count connected four-colorings on the slanted three-row strip."""
from collections import Counter
from functools import cache
from itertools import product

EMPTY = ((), (), (), (), frozenset())


@cache
def step(state, rows, colors):
    old_rows, old_colors, degrees, labels, closed = state
    if closed.intersection(colors):
        return None
    size = len(old_rows)
    deg = list(degrees) + [0] * len(rows)
    # Old component labels are indices of their first boundary vertices.
    block = list(labels) + list(range(size, len(deg)))
    edges = []
    for j, row in enumerate(rows):
        if row in old_rows:
            i = old_rows.index(row)
            if old_colors[i] == colors[j]:
                edges.append((i, size+j))
        if j and row == rows[j-1]+1 and colors[j] == colors[j-1]:
            edges.append((size+j-1, size+j))
    for i, j in edges:
        deg[i] += 1
        deg[j] += 1
        if max(deg[i], deg[j]) > 2:
            return None
        first, second = block[i], block[j]
        block = [first if x == second else x for x in block]
    live = block[size:]
    done = set(closed)
    for component in set(block[:size]).difference(live):
        color = old_colors[block.index(component)]
        if color in done or color in colors:
            return None
        done.add(color)
    return (rows, colors, tuple(deg[size:]),
            tuple(live.index(x) for x in live), frozenset(done))


@cache
def transitions(state, pattern):
    rows = tuple(i for i, x in enumerate(pattern) if x is not None)
    choices = [(pattern[i],) if pattern[i] else range(1, 5) for i in rows]
    out = Counter()
    for colors in product(*choices):
        target = step(state, rows, colors)
        if target is not None:
            out[target] += 1
    return out


def advance(vector, pattern):
    out = Counter()
    for state, count in vector.items():
        for target, mult in transitions(state, pattern).items():
            out[target] += count * mult
    return Counter({s: c for s, c in out.items() if c})


def finish(vector):
    for pattern in [(2, 0, 0), (None, 0, 0), (None, None, 4), (None,)*3]:
        vector = advance(vector, pattern)
    return sum(vector.values())


def brute(n):
    cells = {(i, j) for i in range(3) for j in range(i, i+n)}
    corners = {(0, 0): 1, (0, n-1): 2, (2, 2): 3, (2, n+1): 4}
    free = sorted(cells - corners.keys())
    neighbors = {(i,j): {(i-1,j),(i+1,j),(i,j-1),(i,j+1)} & cells
                 for i,j in cells}
    count = 0
    for values in product(range(1,5), repeat=len(free)):
        grid = corners | dict(zip(free, values))
        reached = set(corners)
        queue = list(corners)
        while queue:
            cell = queue.pop()
            same = {p for p in neighbors[cell] if grid[p] == grid[cell]}
            if len(same) > 2:
                break
            queue.extend(same - reached)
            reached.update(same)
        else:
            count += (reached == cells)
    return count


def main():
    print("Direct enumeration, widths 2..4:", [brute(n) for n in range(2,5)])
    vector = Counter({EMPTY: 1})
    for pattern in [(1, None, None), (0, 0, None), (0, 0, 3)]:
        vector = advance(vector, pattern)
    full = (0, 0, 0)
    vectors = {}
    for n in range(4, 14):
        vectors[n] = vector
        vector = advance(vector, full)
    print("a(4)..a(13):", [finish(v) for v in vectors.values()])
    error = Counter()
    for n, weight in [(13, 1), (12, -2), (11, 1)]:
        for state, count in vectors[n].items():
            error[state] += weight * count
    # Restrict to states which can ever lead to an accepted ending.
    states = set().union(*vectors.values())
    pending = list(states)
    while pending:
        for target in transitions(pending.pop(), full):
            if target not in states:
                states.add(target)
                pending.append(target)
    good = {s for s in states if finish(Counter({s: 1}))}
    while True:
        larger = good | {s for s in states if good.intersection(transitions(s, full))}
        if larger == good:
            break
        good = larger
    print("reachable, productive:", len(states), len(good))
    assert all(error[s] == 0 for s in good)
    print("zero productive vector at 13")


if __name__ == "__main__":
    main()
