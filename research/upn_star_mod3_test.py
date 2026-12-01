# Test (*): for odd t whose primes are all 1 or 3 mod 8, does (4^t+1)/5 have a prime factor = 2 mod 3?
# Use the cyclotomic/Aurifeuillian halves of each divisor and trial + ECM factoring with a time cap.
import signal, sys
from sympy import factorint, primefactors
from sympy.ntheory import factor_
class TO(Exception): pass
def handler(s, f): raise TO()
signal.signal(signal.SIGALRM, handler)
def ok(t): return all(p % 8 in (1, 3) for p in primefactors(t))
def found_two_mod_three(N, budget):
    """Return a prime factor = 2 mod 3 if found, 'none' if fully factored with none, None on timeout."""
    signal.alarm(budget)
    try:
        f = factorint(N, use_ecm=True)
        signal.alarm(0)
        for p in f:
            if p % 3 == 2: return p
        return "none"
    except TO:
        return None
for t in range(3, int(sys.argv[1]), 2):
    if not ok(t): continue
    N = (4**t + 1) // 5
    # quick: small primes first
    r = None
    for p in range(11, 200000, 6):  # p = 5 mod 6 candidates
        if N % p == 0:
            r = p; break
    if r is None:
        r = found_two_mod_three(N, 60)
    print(t, "factor 2 mod 3:" , r, flush=True)
