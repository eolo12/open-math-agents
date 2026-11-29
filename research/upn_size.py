"""Bounded search for unitary perfect numbers using exact component divisibility."""
from functools import lru_cache
from math import gcd, prod
from sympy import factorint, integer_nthroot, isprime, primerange
from upn_fixed_v2 import factors, is_prime_power

SMALL_PRIMES = tuple(primerange(2, 1000))


@lru_cache(maxsize=100000)
def known_factors(m):
    if m < 2**64:
        return factors(m)
    known = {}
    for p in SMALL_PRIMES:
        while m % p == 0:
            known[p] = known.get(p, 0)+1
            m //= p
    if m < 2**64:
        known.update(factors(m))
    return known


def search(a, limit, fixed=(), start=3):
    even_sum = 2**a+1
    initial_primes = [int(p) for p in factorint(even_sum, limit=20000)
                      if p < 2**64 and isprime(p) and even_sum % p == 0]
    nodes = 0
    answers = set()

    def visit(n, sigma, low, slots):
        nonlocal nodes
        nodes += 1
        if n > limit or slots < 0:
            return
        gap = 2*n-sigma
        if gap <= 0 or slots == 0:
            if gap == 0 and slots == 0 and prod(p**e+1 for p,e in factors(n).items()) == 2*n:
                answers.add(n)
            return
        low = max(low, ((sigma+gap-1)//gap) | 1)
        common = gcd(2*n, sigma)
        available, missing = 2*n//common, sigma//common
        if n*missing > limit or gcd(missing,n) != 1:
            return

        residual = missing
        required = {}
        for p in initial_primes:
            while residual % p == 0:
                required[p] = required.get(p,0)+1
                residual //= p
        required.update(known_factors(residual))
        if len(required) > slots:
            return
        floors = {}
        minimum = n*missing
        top, bottom = sigma, n
        unfactored = missing
        for p,e in required.items():
            power = p**e
            unfactored //= power
            while power < low or gcd((power+1)//gcd(available,power+1),n) != 1:
                power *= p
            floors[p] = power
            minimum *= power//p**e
            top *= power+1
            bottom *= power
        if minimum > limit:
            return
        free = slots-len(required)
        if top*(low+1)**free < 2*bottom*low**free:
            return
        if unfactored != 1:
            # All prime divisors of this cofactor exceed 1000. Its prime
            # powers occupy at most j slots and contribute at most (1+1/L)^j.
            floor = max(low,1001)
            j, power = 0, 1
            while j<free and power*1001<=unfactored:
                power *= 1001
                j += 1
            top *= (floor+1)**j
            bottom *= floor**j
            free -= 1
            if free < 0:return
        if unfactored != 1 or n == 2**a:
            # Every component based outside 'missing' divides the multiplier
            # left after the known prime-power minima have been paid.
            room = limit//minimum
            q = low
            for _ in range(free):
                while q<1000 and (gcd(q,n*missing)>1 or not is_prime_power(q)
                        or gcd((q+1)//gcd(available,q+1),n)!=1):
                    q += 2
                if q>room:break
                room //= q
                top *= q+1
                bottom *= q
                q += 2
            if top < 2*bottom:return
        if required:
            p = max(required)
            first = floors[p]
            q = first
            while minimum*(q//first) <= limit:
                if gcd((q+1)//gcd(available,q+1),n) == 1:
                    visit(n*q, sigma*(q+1), low, slots-valuation(q+1))
                q *= p
            return

        room = limit//n
        # With j remaining powers their product is >= q**j, and the
        # abundance equation gives q <= 2*n*j/gap for the smallest q.
        high = 0
        for j in range(1, slots+1):
            if low**j > room:
                break
            high = max(high, min(2*n*j//gap, int(integer_nthroot(room,j)[0])))
        if low > high:
            return
        if slots == 1:
            q, remainder = divmod(sigma,gap)
            options = [q] if remainder==0 and low<=q<=high and q%2 else []
        else:
            options = range(low,high+1,2)
        for q in options:
            cost = valuation(q+1)
            if (cost <= slots and gcd(q,n)==1 and
                    gcd((q+1)//gcd(available,q+1),n)==1 and is_prime_power(q)):
                visit(n*q,sigma*(q+1),q+2,slots-cost)

    n, sigma, slots = 2**a, 2**a+1, a+1
    for q in fixed:
        if q<=1 or gcd(q,n)!=1 or len(factors(q))!=1:
            raise ValueError("invalid fixed component",q)
        n *= q
        sigma *= q+1
        slots -= valuation(q+1)
    visit(n,sigma,start,slots)
    return nodes, sorted(answers)


def valuation(x):
    return (x & -x).bit_length()-1


def run(args):
    a, limit = args
    nodes, answers = search(a, limit)
    return a, nodes, answers


def verify_global(digits, workers=1):
    from multiprocessing import Pool
    if digits < 1 or workers < 1:
        raise ValueError("positive digits and worker count required")
    limit = 10**digits
    a = 1
    jobs = []
    while 2**a*(2**a+1) <= limit:
        jobs.append((a,limit))
        a += 1
    answers, nodes = [], 0
    with Pool(workers) as pool:
        for a, visited, found in pool.imap_unordered(run,jobs):
            nodes += visited
            answers.extend(found)
    known = [n for n in (6,60,90,87360,146361946186458562560000) if n<=limit]
    if sorted(answers) != known:
        raise ArithmeticError("unexpected solution set", sorted(answers))
    print("complete", digits, len(jobs), nodes, sorted(answers), flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digits", type=int)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    verify_global(args.digits,args.workers)
