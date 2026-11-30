"""Exclude every fixed even exponent 2..16 of 17 in four exact-v2=20 families.

Each family below has v3(N) = 1, so the exponent e of 17 is even
(17 = -1 mod 9). For e = 2, 4, ..., 16 the full component 17**e is fixed
and the inherited exact search (no size bound) must return no solution.
The remaining case for each family is e >= 18.
"""
import argparse
from multiprocessing import Pool

from verify_a18 import search

FAMILIES = (
    (3, 5, 7, 19, 37),
    (3, 5, 7, 19, 43),
    (3, 5, 7, 19, 61, 73, 121),
    (3, 5, 7, 19, 61, 67, 181, 577),
)


def check(job):
    prefix, e = job
    nodes, solutions = search(20, prefix + (17**e,), start=prefix[-1]+2)
    if solutions:
        raise ArithmeticError("solution found", prefix, e, solutions)
    return prefix, e, nodes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    work = [(p, e) for p in FAMILIES for e in range(2, 18, 2)]
    total = 0
    with Pool(args.workers) as pool:
        for prefix, e, nodes in pool.imap_unordered(check, work, chunksize=1):
            print(prefix[-1], e, nodes, flush=True)
            total += nodes
    print("complete", len(work), "fixed exponents;", total, "prefixes")


if __name__ == "__main__":
    main()
