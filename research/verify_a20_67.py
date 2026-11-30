"""Exclude the entire exact-v2=20 prefix (3, 5, 7, 19, 67)."""
import argparse
from multiprocessing import Pool

from verify_a18 import search
from verify_a20_prefixes import OPEN, children

ROOT = (3, 5, 7, 19, 67)
SPLIT = {ROOT + suffix for suffix in (
    (), (73,), (121,), (73,121), (73,157), (121,157)
)}


def leaves(prefix):
    if prefix in SPLIT:
        for child in children(prefix):
            yield from leaves(child)
    else:
        yield prefix


def check(prefix):
    nodes, solutions = search(20, prefix, start=prefix[-1]+2)
    if solutions:
        raise ArithmeticError("solution found", prefix, solutions)
    return nodes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if ROOT not in OPEN:
        raise ArithmeticError("unexpected frontier")
    work = list(leaves(ROOT))
    with Pool(args.workers) as pool:
        visited = sum(pool.imap_unordered(check, work))
    print("complete", len(work), "families;", visited, "prefixes")


if __name__ == "__main__":
    main()
