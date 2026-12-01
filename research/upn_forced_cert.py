"""Forced-prime certificates for fixed cores c of erdos_1052 (steps R2.H2.R1.H2.R1, R2.H2.R1.H3.R1).

For an odd powerful core c, every odd prime outside c dividing sigma*(c) lies in S, and so does every
odd prime outside c dividing 1 + f for an f already forced. A certificate is the forced list L (in
order of discovery) and an odd prime q outside c with q^2 | sigma*(c) * prod_{x in L} (1 + x).
Such a core has no completion (proved in Lean in proofs/Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.lean).

Usage: python3 research/upn_forced_cert.py N   (prime powers p^e < N^3 with 3 <= p < N)
"""
import sys
from collections import Counter
from sympy import factorint, primerange


def odd_part(n):
    while n % 2 == 0:
        n //= 2
    return n


def certificate(fc):
    """Return (L, q) or None for the core with factorization fc."""
    pf = set(fc)
    sig = 1
    for p, e in fc.items():
        sig *= 1 + p ** e
    val = Counter(factorint(odd_part(sig)))
    L, queue = [], sorted(q for q in val if q not in pf)
    while True:
        bad = [q for q, k in val.items() if q not in pf and k >= 2]
        if bad:
            return L, min(bad)
        if not queue or len(L) > 300:
            return None
        f = queue.pop(0)
        L.append(f)
        for r, k in factorint(odd_part(f + 1)).items():
            val[r] += k
            if r not in pf and r not in L and r not in queue:
                queue.append(r)


def check(c, L, q):
    """Independent check of the certificate conditions of H1."""
    fc = factorint(c)
    D = 1
    for p, e in fc.items():
        D *= 1 + p ** e
    assert len(set(L)) == len(L)
    prod = 1
    for x in L:
        assert x % 2 and c % x and (D * prod) % x == 0 and len(factorint(x)) == 1
        prod *= 1 + x
    assert q % 2 and c % q and (D * prod) % (q * q) == 0
    return True


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    stats, survivors = Counter(), []
    for p in primerange(3, N):
        e = 2
        while p ** e < N ** 3:
            cert = certificate({p: e})
            if cert:
                check(p ** e, *cert)
                stats["certified"] += 1
            else:
                stats["no certificate"] += 1
                survivors.append(f"{p}^{e}")
            e += 1
    print(dict(stats))
    print("no certificate:", " ".join(survivors))
