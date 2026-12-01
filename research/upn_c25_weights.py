# Graham-type weights for core c = 25, class a = 2 mod 4, odd primes of a >= 971.
# Small primes p (< 3885, p != 5) never divide 2^a + 1, so their source is s + 1 for s in P (13: 26).
from fractions import Fraction as F
from sympy import factorint, isprime, primerange
from functools import lru_cache
import sys
CUT = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
def B(p): return F(p + 1, p - 1)
def odd(n):
    while n % 2 == 0: n //= 2
    return n
@lru_cache(None)
def ok_member(p, banned=frozenset()):
    """Basic constraints for p to lie in P: p+1 odd part has no square, 5 at most once,
    no 13, 7 only if p = 13, no prime of banned."""
    if p in (2, 5) or p in banned: return False
    f = factorint(odd(p + 1))
    for q, k in f.items():
        if k > 1: return False
        if q == 13: return False
        if q == 7 and p != 13: return False
        if q in banned: return False
    return True
def kept_child(p):
    f = [q for q in factorint(odd(p + 1)) if q != 5]
    return min(f) if f else None
def parents(c, banned, limit):
    """Primes x < limit with kept child c that may lie in P."""
    out = []
    m = 2 * c
    x = m - 1
    while x < limit:
        if isprime(x) and kept_child(x) == c and ok_member(x, banned): out.append(x)
        x += m
    return out
@lru_cache(None)
def beta(c, banned=frozenset(), depth=0):
    """Upper weight: max over kept parents x of (1+1/c) beta(x); parents >= CUT get B(CUT)."""
    if c >= CUT or depth > 12: return B(c)
    best = F(1)  # c is a top (source not kept): weight 1 + 1/c
    for x in parents(c, banned, CUT):
        best = max(best, beta(x, banned, depth + 1))
    best = max(best, B(CUT))  # some parent >= CUT
    return min(B(c), (1 + F(1, c)) * best)
need = F(2 * 25, 26)
print("need", float(need))
for c in [3, 7, 11, 19, 31, 43, 79, 127, 1279]:
    print(c, float(beta(c)), "parents<200:", parents(c, frozenset(), 200))
