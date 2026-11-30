"""Reduce the exact-v2=20 prefix (3, 5, 7, 19, 61) to two families."""
import argparse
from multiprocessing import Pool

from verify_a20_67 import check
from verify_a20_prefixes import OPEN, children

ROOT = (3, 5, 7, 19, 61)
SPLIT = {ROOT, ROOT + (67,), ROOT + (73,)}
UNRESOLVED = {ROOT + (67,181), ROOT + (73,121)}


def leaves(prefix):
    if prefix in SPLIT:
        for child in children(prefix):
            yield from leaves(child)
    else:
        yield prefix


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    if ROOT not in OPEN:
        raise ArithmeticError("unexpected frontier")
    work = list(leaves(ROOT))
    if not UNRESOLVED <= set(work):
        raise ArithmeticError("unexpected unresolved frontier")
    work = [prefix for prefix in work if prefix not in UNRESOLVED]
    with Pool(args.workers) as pool:
        visited = sum(pool.imap_unordered(check, work))
    print("excluded", len(work), "families;", visited, "prefixes")
    print("unresolved", sorted(UNRESOLVED))
