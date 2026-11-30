"""Reduce the exact-v2=20 prefix ending in 61,67,181 to one child."""
import argparse
from multiprocessing import Pool
from verify_a20_prefixes import children
from verify_a20_67 import check
from verify_a20_tail import verify
from v2_ceiling import exclude

ROOT=(3,5,7,19,61,67,181)
OPEN=ROOT+(577,)
SPECIAL=ROOT+(877,1741)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=1)
    args=parser.parse_args()
    print("component ceiling",exclude(20,65536),flush=True)
    first=list(children(ROOT))
    second=list(children(ROOT+(877,)))
    if OPEN not in first or ROOT+(877,) not in first or SPECIAL not in second:
        raise ArithmeticError("partition mismatch")
    work=[p for p in first if p not in (OPEN,ROOT+(877,))]
    work.extend(p for p in second if p!=SPECIAL)
    with Pool(args.workers) as pool:
        total=sum(pool.imap_unordered(check,work,chunksize=1))
    print("exact searches",len(work),total,flush=True)
    nodes,holes,_=verify(SPECIAL,32)
    if holes:
        raise ArithmeticError("unresolved dyadic leaves",holes)
    print("dyadic",nodes,"unresolved",OPEN,flush=True)
