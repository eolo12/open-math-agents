"""Split the case 17**4 in the exact-v2=20 family (3,5,7,19,37) by its next component.

With F = 17**4 fixed, let q be the smallest further full component other
than F. If no further component exists, the prefix plus F must already be
unitary perfect. Otherwise q <= 2nk/(2n-s), where n, s include F and k is
the number of unspent factors of two. Each q is searched exactly with all
later ordinary components above q.
"""
import argparse
from math import gcd, prod
from multiprocessing import Pool

from upn_fixed_v2 import is_prime_power
from verify_a18 import cost, search

PREFIX = (3, 5, 7, 19, 37)
F = 17**4


def leaves():
    fixed = PREFIX + (F,)
    n = 2**20 * prod(fixed)
    s = (2**20+1) * prod(x+1 for x in fixed)
    if s >= 2*n:
        raise ArithmeticError("expected a deficient prefix")
    slots = 21 - sum(map(cost, fixed))
    high = 2*n*slots // (2*n-s)
    for q in range(PREFIX[-1]+2, high+1, 2):
        if q != F and gcd(q, n) == 1 and is_prime_power(q):
            yield q


def check(q):
    if q < F:
        nodes, sol = search(20, PREFIX + (q, F), start=q+2)
    else:
        nodes, sol = search(20, PREFIX + (F, q), start=q+2)
    if sol:
        raise ArithmeticError("solution found", q, sol)
    return nodes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    work = list(leaves())
    print("children", len(work), flush=True)
    total = 0
    with Pool(args.workers) as pool:
        for i, nodes in enumerate(pool.imap_unordered(check, work, chunksize=1)):
            total += nodes
            if i % 50 == 0:
                print(i, total, flush=True)
    print("complete", len(work), "families;", total, "prefixes")
