"""Compare the Lean rules with queryspy's own functions on random runs.

    PYTHONPATH=<queryspy/src> python compare.py <path of the rules binary> <0|1|2>

0 is for a queryspy before 0.14.0, 1 for 0.14.0, and 2 for the one after 0.15.0.
"""
import random, subprocess, sys
from queryspy import _batches as b

class Column:
    def __init__(self, primary_key): self.primary_key = primary_key
KEYS = {True: Column(True), False: Column(False)}
R = random.Random(20261230)

def cursor(n):
    how, step = R.randrange(5), R.choice([1, 2, 3, 10, 50])
    start = R.randrange(5)
    if how == 0: return [start + i * step for i in range(n)]
    if how == 1: return [start - i * step for i in range(n)]
    if how == 2: return [start] * n
    c = [start + i * step for i in range(n)]
    if how == 3: c[-1] = c[-2] + R.randrange(-2, 4)
    if how == 4: c = [R.randrange(12) for _ in range(n)]
    return c
def pieces(n):
    size = R.choice([1, 2, 3, 49, 50, 51]); keys = list(range(size * n))
    if R.random() < .3: keys[R.randrange(len(keys))] = R.choice(keys)
    out = [keys[i * size:(i + 1) * size] for i in range(n)]
    if R.random() < .5: out[-1] = out[-1][:R.randrange(1, size + 1)]
    if R.random() < .3: R.shuffle(out)
    return out
def ranges(n):
    size, pk = R.choice([1, 2, 5]), R.random() < .85
    out = [[pk, i * size, (i + 1) * size] for i in range(n)]
    if R.random() < .4: out[-1][2] -= R.randrange(0, size + 1)
    if R.random() < .4: out.reverse()
    if R.random() < .15: out[R.randrange(n)][1] += 1
    return out
def rows(n):
    """Positions in an order of two columns: of a pager, or near to one."""
    size, row, out = R.choice([2, 3, 10, 50]), [R.randrange(3), R.randrange(60)], []
    for _ in range(n):
        out.append(list(row))
        if R.random() < .6: row[1] += size * R.choice([1, 1, 2]) if R.random() < .85 else R.choice([-size, -1, 0, 1])
        else:
            row[0] += R.choice([1, 1, 1, 2, -1])
            if R.random() < .5: row[1] = R.randrange(60)
    if R.random() < .2: out.reverse()
    if R.random() < .2: out = [[5, *row] for row in out]
    return [(size, None, row, [], None, R.random() < .95) for row in out]
def case():
    if R.random() < .25: return rows(R.choice([2, 3, 4, 5]))
    n, kind = R.choice([2, 2, 3, 4, 5]), R.randrange(4)
    limits = [R.choice([None, 1, 2, 3, 10, 50])] * n
    if R.random() < .05: limits[-1] = 7
    offsets, bounds, lists, rs = [None] * n, [[] for _ in range(n)], [[] for _ in range(n)], [None] * n
    if kind == 0:
        offsets = cursor(n)
        if R.random() < .4: offsets[0] = None
    if kind == 1 or R.random() < .1:
        cols = [cursor(n) for _ in range(R.choice([1, 1, 2, 3]))]
        bounds = [list(row) for row in zip(*cols)]
    if kind == 2 or R.random() < .1:
        cols = [pieces(n) for _ in range(R.choice([1, 1, 2]))]
        if R.random() < .3: cols.append(cols[0])
        lists = [list(row) for row in zip(*cols)]
        if R.random() < .7: limits = [None] * n
    if kind == 3: rs = ranges(n)
    after = R.random() < .6
    return [(limits[i], offsets[i], bounds[i], lists[i], rs[i], after) for i in range(n)]
def bit(x): return "1" if x else "0"
def many(xs, f): return " ".join([str(len(xs)), *map(f, xs)])
def line(flags, ways, runs):
    def one(r):
        limit, offset, bounds, lists, rng, after = r
        return " ".join(["n" if limit is None else str(limit), "n" if offset is None else str(offset),
            many(bounds, str), many(lists, lambda l: many(l, str)),
            "0" if rng is None else f"1 {bit(rng[0])} {rng[1]} {rng[2]}", bit(after)])
    return " ".join([*map(bit, flags), many(ways, str), many(runs, one)])
def python(per_item, is_split, over_items, ways, runs):
    more = {"ways": ways} if version == 2 else {}
    vs = [b._Values(**more, limit=l, offset=o, bounds=bs, lists=ls, after_a_row=a,
          range=None if g is None else b._Range(KEYS[g[0]], g[1], g[2])) for l, o, bs, ls, g, a in runs]
    def ask(f):
        try: return bit(f())
        except Exception: return "0"   # is_batched() excuses nothing then
    source = [lambda: per_item, lambda: over_items][:1 + (version == 2)]
    return ask(lambda: b._is_walk(vs, *source)) + ask(lambda: b._is_chunked(vs, lambda: is_split)) + ask(lambda: b._is_split_by_key(vs))

version = int(sys.argv[2])
fixed = version > 0
def flags(): return [R.random() < .5 for _ in range(3)]
def ways(runs):
    if R.random() < .4: return [0] * len(runs[0][2])
    return [R.choice([0, 0, 1, -1]) for _ in runs[0][2]]
cases = [(flags(), ways(runs), runs) for runs in (case() for _ in range(100_000))]
out = subprocess.run([sys.argv[1]], input="\n".join(line((fixed, *f), w, r) for f, w, r in cases), text=True, capture_output=True, check=True).stdout.split("\n")[:-1]
# The second verdict of the model is on the walk of the newest queryspy.
out = [said[version == 2] + said[2:] for said in out]
mine = [python(*f, w, r) for f, w, r in cases]
assert len(out) == len(mine)
bad = [(c, l, p) for c, l, p in zip(cases, out, mine) if l != p]
print(f"version={version} cases={len(mine):_} differences={len(bad)} excused by walk/chunks/ranges:", [sum(p[i] == "1" for p in mine) for i in range(3)])
for c in bad[:4]: print(c)
sys.exit(bool(bad))
