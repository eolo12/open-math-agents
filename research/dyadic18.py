"""Necessary-condition tree for exact-v2=18 unitary perfect numbers."""
from functools import cache
from math import gcd, prod
from sympy import factorint, isprime, perfect_power, primerange
from v2_ceiling import exclude
from upn_support import possible
from upn_fixed_v2 import is_prime_power

TRIAL = 10000
PRIMORIAL = prod(primerange(2, TRIAL+1))
BITS = 8192


@cache
def split(value):
    """Return certified prime divisors and a cofactor with no prime <= TRIAL."""
    remainder = value
    while (g := gcd(remainder, PRIMORIAL)) > 1:
        remainder //= g
    known = set(factorint(value // remainder))
    if 1 < remainder < 2**75:
        for r, e in factorint(remainder, limit=3000).items():
            if r < 2**64 and isprime(r):
                known.add(r)
                remainder //= r**e
    for p in known:
        if p >= 2**64 or not isprime(p) or value%p:
            raise ArithmeticError("unverified divisor", p)
    return known-{2}, remainder


@cache
def minimum_bases(value):
    # A false primality test certifies compositeness. A probable prime or
    # any perfect power contributes the conservative lower bound of one.
    return 1 if isprime(value) or perfect_power(value) else 2


def disjoint_count(residues, represented):
    blocks = []
    for x in residues:
        while (g := gcd(x,represented)) > 1:
            x //= g
        if x > 1:
            blocks.append(x)
    used, count = 1, 0
    for x in sorted(blocks, key=lambda x: (-minimum_bases(x),x.bit_length())):
        if gcd(used,x) == 1:
            count += minimum_bases(x)
            used *= x
    return count


def prime_product(primes):
    if len(primes)<64:
        return prod(primes)
    mid=len(primes)//2
    return prime_product(primes[:mid])*prime_product(primes[mid:])


SECOND_TRIAL = 500000
SUPPORT_TRIAL = 2500000


@cache
def trial_product(bound):
    return prime_product(list(primerange(TRIAL+1,bound+1)))


@cache
def refine(x, bound):
    remainder=x
    while (g:=gcd(remainder,trial_product(bound)))>1:
        remainder//=g
    known=set(factorint(x//remainder))
    if bound == SUPPORT_TRIAL:
        # Verified divisors encountered in 109^64+1 and 37^16+1.
        for p in (4375937,5566657,1108161677126609953):
            while remainder%p == 0:
                known.add(p)
                remainder //= p
    if any(p>=2**64 or not isprime(p) or x%p for p in known):
        raise ArithmeticError("invalid refinement")
    return known,remainder


def verify(extra, use_refinement=False, check_support=False):
    refinement_bound = SUPPORT_TRIAL if check_support else SECOND_TRIAL
    fixed = (2**18,3,5,7,13)+tuple(extra)
    n, s = prod(fixed), prod(x+1 for x in fixed)
    if s >= 2*n:
        raise ValueError("expected a deficient proper prefix")
    fixed_bases = set(factorint(n))
    gap = 2*n-s
    low = max(extra[-1]+2,(s+gap-1)//gap)
    allowance = 2*n//gcd(2*n,s)
    missing = s//gcd(2*n,s)
    if gcd(missing,n)>1:
        return 0,0
    target_parity = int(allowance%3 != missing%3)
    if not allowance%3 or not missing%3:
        raise ValueError("the valuation at 3 must be exhausted")
    visited = 0
    holes = 0

    def compatible(f):
        return gcd(f//gcd(f,allowance),n)==1

    def walk(todo, selected, rough, numerator, slots, refined=False):
        nonlocal visited, holes
        visited += 1
        debt = numerator//gcd(numerator,2*n)
        if gcd(debt,n)>1 or len(todo)>slots:
            return
        bases = set(selected)|todo
        anonymous = disjoint_count(rough,n*prod(bases))
        free = slots-len(todo)-anonymous
        if (len(bases)+anonymous+free)%2 != target_parity:
            free -= 1
        if free<0:
            return
        top, bottom = s, n
        for p in bases:
            v, e = debt, 0
            while v%p==0:
                v//=p
                e+=1
            e=max(1,e)
            step=selected.get(p)
            if step:
                e+=(step-e)%(2*step)
            q=p**e
            stride=p**(2*step) if step else p
            while q<low or not compatible(q+1):
                q*=stride
            if q.bit_length()>BITS:
                return
            top*=q+1
            bottom*=q
        floor=max((refinement_bound if refined else TRIAL)+1,low)
        if top*(floor+1)**anonymous*(low+1)**free < 2*bottom*floor**anonymous*low**free:
            return
        if use_refinement and not todo and not refined:
            fresh=set()
            residues=[]
            for x in rough:
                kn,r=refine(x, refinement_bound)
                fresh.update(kn)
                if r>1:residues.append(r)
            walk(fresh-set(selected)-fixed_bases,selected,tuple(residues),numerator,slots,True)
            return
        if not todo:
            if check_support and refined and free in (1,2):
                support = n*prod(bases)*prod(rough)
                feasible = possible(n,s,low,top*(floor+1)**anonymous,bottom*floor**anonymous,
                                    support,numerator,free,floor,slots-anonymous,BITS)
                if not feasible:
                    return
            holes+=1
            return
        p=max(todo)
        d,q=1,p
        while q.bit_length()<=BITS:
            f=q+1
            if compatible(f):
                known,r=split(f)
                need=(todo|known)-set(selected)-fixed_bases-{p}
                cost=(f & -f).bit_length()-1
                walk(need,selected|{p:d},rough+((r,) if r>1 else ()),numerator*f,slots-cost)
            q*=q
            d*=2

    slots=19-((s & -s).bit_length()-1)
    walk(set(factorint(missing)),{},(),s,slots)
    return visited,holes


def next_values(extra):
    fixed=(2**18,3,5,7,13)+extra
    n=prod(fixed)
    s=prod(q+1 for q in fixed)
    gap=2*n-s
    if gap<=0:
        raise ValueError("expected a deficient prefix")
    k=19-((s & -s).bit_length()-1)
    low=max(extra[-1]+2,(s+gap-1)//gap)
    high=2*n*k//gap
    available=2*n//gcd(2*n,s)
    return [q for q in range(low|1,high+1,2) if gcd(n,q)==1 and
            gcd((q+1)//gcd(available,q+1),n)==1 and is_prime_power(q)]


OPEN_73 = {541,577,613,661,673,691,733,757,841,877,997,1093,1153,1201,
           1213,1237,1303,1321,1381,1453,1681}


def cases():
    yield (67,)
    for y in next_values((121,)):
        if y!=241:
            yield (121,y)
        else:
            for z in next_values((121,241)):
                yield (121,241,z)
    for y in next_values((73,)):
        if y not in OPEN_73:
            yield (73,y)


def check(extra):
    nodes,holes=verify(extra, use_refinement=(extra==(121,241,361)))
    if holes:
        raise ArithmeticError("unresolved leaf",extra)
    return nodes


if __name__=="__main__":
    import argparse
    from multiprocessing import Pool
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers",type=int,default=1)
    args=parser.parse_args()
    print("ceiling prefixes",exclude(18,BITS),flush=True)
    work=list(cases())
    with Pool(args.workers) as pool:
        total=sum(pool.imap_unordered(check,work,chunksize=1))
    print("complete",len(work),"prefixes of fixed components;",total,"dyadic nodes")
