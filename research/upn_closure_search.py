"""Exact bounded-component search for unitary perfect numbers (Erdos 1052).

An exponent-one odd prime component must be reachable through q+1 prime
factors from 2 or from an exponent >= 2 prime power. The reverse argument
uses the largest unreachable selected prime: a predecessor which is an
odd prime must be strictly larger, since p | q+1 implies q >= 2p-1 > p.
Thus the closure is complete, without enumerating all primes up to B.
"""
import argparse
from collections import Counter, defaultdict, deque
from functools import lru_cache
from math import gcd, isqrt, prod
import json
import random
import time

KNOWN = {
    (2, 3), (3, 4, 5), (2, 5, 9), (3, 5, 7, 13, 64),
    (3, 7, 11, 13, 19, 37, 79, 109, 157, 313, 625, 262144),
}


@lru_cache(maxsize=None)
def isprime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    assert n < 2**64
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


RNG = random.Random(1052)


def rho(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return p
    while True:
        c = RNG.randrange(1, n)
        x = y = RNG.randrange(1, n)
        d = 1
        for _ in range(100000):
            x = (x*x+c) % n
            y = (y*y+c) % n
            y = (y*y+c) % n
            d = gcd(abs(x-y), n)
            if d != 1:
                break
        if 1 < d < n:
            return d


@lru_cache(maxsize=None)
def factor(n):
    if n == 1:
        return ()
    if isprime(n):
        return ((n, 1),)
    d = rho(n)
    out = Counter(dict(factor(d))) + Counter(dict(factor(n//d)))
    return tuple(sorted(out.items()))


def primes_to(n):
    a = bytearray(b"\x01") * (n+1)
    a[:2] = b"\x00\x00"
    for p in range(2,isqrt(n)+1):
        if a[p]:
            a[p*p:n+1:p] = b"\x00" * ((n-p*p)//p+1)
    return [p for p in range(2,n+1) if a[p]]


def closure(B):
    assert 4 <= B < 2**64-1
    powers = {2: (2, 1)}
    for p in primes_to(isqrt(B)):
        q, e = p*p, 2
        while q <= B:
            powers[q] = (p, e)
            q *= p
            e += 1
    seed_count = len(powers)
    queue = deque(powers)
    terms = {}
    while queue:
        q = queue.popleft()
        fs = factor(q+1)
        assert prod(p**e for p,e in fs) == q+1
        assert all(isprime(p) for p,e in fs)
        terms[q] = fs
        for p, _ in fs:
            if p <= B and p not in powers:
                powers[p] = (p, 1)
                queue.append(p)
    print(json.dumps({"B":B,"seeds":seed_count,"components":len(powers)}),flush=True)
    return powers, terms


def check_known(powers):
    for qs in KNOWN:
        assert prod(q+1 for q in qs) == 2*prod(qs)
        assert len({factor(q)[0][0] for q in qs}) == len(qs)
        if max(qs) <= max(powers):
            assert set(qs) <= powers.keys()


def solve(B, seconds):
    from ortools.sat.python import cp_model
    powers, terms = closure(B)
    check_known(powers)
    model = cp_model.CpModel()
    xs = {q:model.new_bool_var(f"x_{q}") for q in powers}
    bases, vals = defaultdict(list), defaultdict(list)
    for q,(p,e) in powers.items():
        bases[p].append(xs[q])
        vals[p].append(-e*xs[q])
        for p2,v in terms[q]:
            vals[p2].append(v*xs[q])
    for p,lst in vals.items():
        model.add(sum(lst)==int(p==2))
    for group in bases.values():
        if len(group)>1:
            model.add_at_most_one(group)
    # Exclude exactly the independently verified known tuples. Forbidding
    # just the known subset is also valid since any strict superset has
    # unitary abundance ratio greater than 2.
    for qs in KNOWN:
        if set(qs) <= powers.keys():
            model.add(sum(xs[q] for q in qs)<=len(qs)-1)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=4
    solver.parameters.log_search_progress=True
    status=solver.solve(model)
    answer={"B":B,"components":len(powers),"status":solver.status_name(status)}
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        qs=tuple(sorted(q for q,x in xs.items() if solver.value(x)))
        assert len({powers[q][0] for q in qs})==len(qs)
        assert prod(q+1 for q in qs)==2*prod(qs)
        assert qs not in KNOWN
        answer.update(components_list=qs, integer=str(prod(qs)))
    # INFEASIBLE is an exhaustive CP-SAT result, not a Lean kernel proof.
    print(json.dumps(answer),flush=True)
    return answer


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("B",type=int)
    ap.add_argument("--seconds",type=float,default=1200)
    ap.add_argument("--closure-only",action="store_true")
    args=ap.parse_args()
    start=time.monotonic()
    if args.closure_only:
        powers, terms=closure(args.B)
        check_known(powers)
    else:
        solve(args.B,args.seconds)
    print("elapsed",time.monotonic()-start,flush=True)

