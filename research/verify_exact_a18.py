"""Close all the second components left open by dyadic18 at exact v2=18."""
from multiprocessing import Pool
from dyadic18 import OPEN_73, verify
from upn_support import possible


def check(y):
    nodes, unresolved = verify((73,y), use_refinement=True, check_support=True)
    if unresolved:
        raise ArithmeticError("unresolved leaves", y, unresolved)
    return y,nodes


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=1)
    args = parser.parse_args()
    if not possible(2,3,3,3,2,2,3,1,10000,2,8192):
        raise ArithmeticError("lost completion 6 with one outside base")
    if not possible(4,5,3,5,4,2,5,2,10000,3,8192):
        raise ArithmeticError("lost completion 60 with two outside bases")
    with Pool(args.workers) as pool:
        rows = sorted(pool.imap_unordered(check,sorted(OPEN_73)))
    for y,nodes in rows:
        print(y,nodes)
    print("complete",len(rows),"families",sum(nodes for _,nodes in rows),"dyadic nodes")
