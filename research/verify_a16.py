"""Verify the exclusion of 2**16 exactly dividing a unitary perfect number.

Run from research/ with Python 3 and SymPy 1.14 (without -O).
"""
from multiprocessing import Pool
import sys

from v2_ceiling import exclude
from v2_reserved import P, SEEDS, search

BITS = 2048
DIRECT = {**SEEDS, 64: 73692889346, 96: 2642059773442}
LARGE = 542584411746660593
MEDIUM = 58689313
SPECIAL = 194843724289

# For a fixed P**e, these seeds divide the numerator from the reserved
# prime r raised to d times any odd positive integer.
RESERVED = {
    LARGE: {1: 4698, 2: 850, 4: 4226, 8: 514, 16: 10562, 32: 898},
    MEDIUM: {1: 58689314, 2: 3444435460411970, 4: 9134882, 8: 2,
             16: 175892119744097844556154498, 32: 2566402, 64: 2},
    SPECIAL: {1: 194843724290, 2: 58, 4: 15140179818912818, 8: 15266,
              16: 376332312962, 32: 31874},
}

def cases():
    for d, source in DIRECT.items():
        yield (None, P, d, source, None)
    e = 1
    while P**e < 1 << BITS:
        if all(e % (2*d) != d for d in DIRECT):
            if e % 8 == 4:
                r = LARGE
                extra = {12: 73, 20: 41, 36: 73, 52: 1873, 68: 137,
                         76: 457, 108: 73, 124: 6449}.get(e, 1)
                known = P*(P**4+1)*extra
            elif e == 32:
                r = SPECIAL
                known = P*2818*r
            else:
                r = MEDIUM
                known = P*2*4365089*r*{80: 555041, 112: 51250081}.get(e, 1)
            assert (P**e+1) % r == 0
            d = 1
            while r**d < 1 << BITS:
                yield (e, r, d, RESERVED[r][d], known)
                d *= 2
        e += 1

def check(case):
    e, r, d, source, known = case
    fixed = () if e is None else (P**e,)
    nodes, solutions = search(16, r, d, d, source, fixed, known)
    if solutions:
        raise ArithmeticError(case, solutions)
    return (e, d, nodes)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so parameter assertions remain active")
    assert search(2, 5, 1, 1)[1] == [60]
    assert search(6, 13, 1, 1)[1] == [87360]
    # Keep 3 fixed in 60 = 4*3*5 and reserve 5. Keep only a partial numerator.
    assert search(2, 5, 1, 1, 2, (3,), 5)[1] == [60]
    fixed = (3, 625, 7, 11, 13, 19, 37, 79, 157, 313)
    wall = 146361946186458562560000
    assert search(18, 109, 1, 1, 2, fixed, 109)[1] == [wall]
    print("ceiling prefixes", exclude(16, BITS), flush=True)
    work = list(cases())
    workers = int(sys.argv[1]) if len(sys.argv)>1 else 1
    total = 0
    with Pool(workers) as pool:
        for e, d, nodes in pool.imap_unordered(check, work):
            print("e",e,"d",d,"prefixes",nodes,flush=True)
            total += nodes
    print("complete",len(work),"cases",total,"reserved-search prefixes")
