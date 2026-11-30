"""Exact necessary ordered prefixes for selected exponents above 21."""
import argparse
from math import gcd, prod
from multiprocessing import Pool

from upn_fixed_v2 import is_prime_power
from verify_a18 import cost, search

FRONTIER = {
    22: {(3,5,7), (3,7,11)},
    23: {(5,7,11,13,17,19), (5,7,11,13,17,23)},
    24: {(3,), (5,)},
    25: {(3,), (5,)},
    26: {(3,)},
    27: {(5,7,11,13,17,19), (5,7,11,13,17,23), (5,7,11,13,17,29)},
    29: {(3,), (5,)},
    30: {(3,7,11), (3,7,13)},
    33: {(5,7,11), (5,7,13)},
}


def children(a, prefix):
    n = 2**a * prod(prefix)
    s = (2**a+1) * prod(q+1 for q in prefix)
    gap = 2*n-s
    if gap <= 0:
        raise ArithmeticError("nondeficient split", a, prefix)
    k = a+1-sum(map(cost,prefix))
    low = prefix[-1]+2 if prefix else 3
    for q in range(low,2*n*k//gap+1,2):
        if gcd(q,n)!=1 or not is_prime_power(q):
            continue
        numerator = s*(q+1)
        unpaid = numerator//gcd(numerator,2*n*q)
        if gcd(unpaid,n*q)==1:
            yield prefix+(q,)


def partition(a):
    frontier = FRONTIER[a]
    seen = set()
    leaves = []

    def walk(prefix):
        if prefix in frontier:
            seen.add(prefix)
        elif any(p[:len(prefix)]==prefix for p in frontier):
            for child in children(a,prefix):
                walk(child)
        else:
            leaves.append((a,prefix))

    walk(())
    if seen!=frontier:
        raise ArithmeticError("frontier mismatch", a, frontier-seen)
    return leaves


def check(job):
    a,prefix = job
    nodes,solutions = search(a,prefix,start=prefix[-1]+2)
    if solutions:
        raise ArithmeticError("solution found", a,prefix,solutions)
    return nodes


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=1)
    parser.add_argument("exponents",type=int,nargs="*",default=sorted(FRONTIER))
    args=parser.parse_args()
    with Pool(args.workers) as pool:
        for a in args.exponents:
            work=partition(a)
            nodes=sum(pool.imap_unordered(check,work,chunksize=1))
            print(a,len(work),nodes,sorted(FRONTIER[a]),flush=True)
