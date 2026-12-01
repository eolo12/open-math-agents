from math import gcd
from itertools import combinations
from sympy import primerange, divisors
def halves(e):
    s = (e + 1) // 2
    return 2**e + 2**s + 1, 2**e + 1 - 2**s   # M, L
def prim_halves(e):
    """Primitive parts of the two Aurifeuillian halves of 2^(2e)+1 (e odd > 1): divide out
    the gcd with 2^(2f)+1 for proper divisors f of e."""
    M, L = halves(e)
    out = []
    for H in (M, L):
        for f in divisors(e):
            if f == e: continue
            g = gcd(H, 2**(2*f) + 1)
            while g > 1:
                H //= g; g = gcd(H, 2**(2*f) + 1)
        while H % 5 == 0: H //= 5
        out.append(H)
    return out
good = [p for p in primerange(3, 60) if p % 8 in (1, 3)]
print("allowed primes", good)
kills = []
for r in (2, 3):
    for combo in combinations(good, r):
        e = 1
        for p in combo: e *= p
        hs = prim_halves(e)
        res = [h % 3 for h in hs]
        if 2 in res: kills.append((combo, res))
        print(combo, e % 8, res)
