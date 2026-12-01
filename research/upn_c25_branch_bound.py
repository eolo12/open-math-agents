# Two-sided branch and bound for core c = 25 with one free factor 5 (class a = 2 mod 4, 5 not | a/2).
# Decide membership in P of the odd primes in increasing order (5 excluded, 13 and 7 forced).
import sys
from sympy import primerange, factorint
sys.setrecursionlimit(100000)
TMAX = int(sys.argv[1]); SLOTS = int(sys.argv[2]) if len(sys.argv) > 2 else 1
RHO = 25 / 13 * (1 - 1e-12)
PR = [p for p in primerange(3, TMAX) if p != 5]
FAC = {p: factorint(p + 1) for p in PR}
MERS = [2 ** k - 1 for k in range(2, 120) if all((2 ** k - 1) % d for d in range(3, 2000, 2) if d * d <= 2 ** k - 1) or 2 ** k - 1 < 4e6]
from sympy import isprime
MERS = [q for q in (2 ** k - 1 for k in range(2, 200)) if isprime(q)]
def B(x): return (x + 1) / (x - 1)
def mtail(T):
    r = 1.0
    for q in MERS:
        if q >= T: r *= B(q)
    return r
stats = {"nodes": 0, "open": []}
def rec(i, inP, U, slot, L):
    stats["nodes"] += 1
    T = PR[i] if i < len(PR) else TMAX
    up = L * mtail(T)
    for y in U: up *= B(max(T, 2 * y - 1))
    if slot: up *= B(T) ** slot
    if L > 25 / 13 or up < RHO: return
    if i >= len(PR):
        stats["open"].append((sorted(inP), sorted(U), slot, L, up)); return
    y = PR[i]
    # option in
    ok = True; nU = set(U); ns = slot
    for z, k in FAC[y].items():
        if z == 2: continue
        if z == 13 or (z == 7 and y != 13) or k > 1 and z != 5: ok = False; break
        if z == 5:
            if k > 1 or ns == 0: ok = False; break
            ns -= 1
        elif z in nU: nU.discard(z)
        else: ok = False; break
    if ok:
        if y != 13: nU.add(y)   # source still to come (13's source is 26)
        rec(i + 1, inP | {y}, frozenset(nU), ns, L * (1 + 1 / y))
    # option out (13 and 7 are forced in)
    if y not in (7, 13):
        rec(i + 1, inP, U, slot, L)
rec(0, frozenset(), frozenset(), SLOTS, 1.0)
print("nodes", stats["nodes"], "open", len(stats["open"]))
common = set.intersection(*[set(o[0]) for o in stats["open"]]) if stats["open"] else set()
print("in every open case:", sorted(common))
import collections
sm = collections.Counter(tuple(p for p in o[0] if p < 400) for o in stats["open"])
for k, v in sm.most_common(): print(v, k)
for o in stats["open"][:0]: print([p for p in o[0] if p < 2000], "U", [u for u in o[1] if u < 2000], o[2], round(o[3], 6), round(o[4], 6))
