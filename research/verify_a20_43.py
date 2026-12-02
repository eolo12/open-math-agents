"""Exhaustive ordered-prefix reduction of the exact-v2=20 family ending in 43."""
import argparse
from multiprocessing import Pool

from verify_a20_67 import check
from verify_a20_prefixes import children

ROOT = (3, 5, 7, 19, 43)
OPEN = {ROOT+(67,), ROOT+(73,), ROOT+(121,157)}


def partition(prefix, frontier, seen):
    if prefix in frontier:
        seen.add(prefix)
        return []
    if any(p[:len(prefix)]==prefix for p in frontier):
        work=[]
        for child in children(prefix):
            work.extend(partition(child,frontier,seen))
        return work
    return [prefix]


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=1)
    args=parser.parse_args()
    root37=(3,5,7,19,37)
    frontier37={root37+(q,) for q in (103,121,157,163,181,193,211,241)}
    with Pool(args.workers) as pool:
        for root,frontier in ((root37,frontier37),(ROOT,OPEN)):
            seen=set()
            work=partition(root,frontier,seen)
            if seen!=frontier:
                raise ArithmeticError("frontier mismatch",frontier-seen)
            nodes=sum(pool.imap_unordered(check,work,chunksize=1))
            print(root,"excluded",len(work),"families;",nodes,"visited prefixes",flush=True)
            print("unresolved",sorted(frontier),flush=True)
