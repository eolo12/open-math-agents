"""Complete fixed-v2 searches for unitary perfect numbers (SymPy 1.14)."""
import argparse
from functools import lru_cache
from math import gcd, prod

from sympy import factorint, integer_nthroot, isprime


@lru_cache(maxsize=200000)
def is_prime_power(q):
    # For larger values, admitting an extra candidate keeps exclusion sound.
    # Every reported solution is checked separately by exact factorization.
    if q >= 2**64 or isprime(q):
        return True
    for exponent in range(2, q.bit_length()):
        base, exact = integer_nthroot(q, exponent)
        if exact and isprime(base):
            return True
    return False


def factors(n):
    decomposition = factorint(n)
    if (prod(p**e for p, e in decomposition.items()) != n
            or any(p >= 2**64 or not isprime(p) for p in decomposition)):
        raise ArithmeticError("factorization outside deterministic verification range")
    return decomposition


def search(a):
    if a < 1:
        raise ValueError("expected a positive exponent")
    found = []
    nodes = 0

    def visit(n, sigma, low, slots):
        nonlocal nodes
        nodes += 1
        gap = 2*n - sigma
        if gap == 0:
            if prod(q**e + 1 for q, e in factors(n).items()) == 2*n:
                found.append(n)
            return
        if gap < 0 or slots == 0:
            return

        high = 2*n*slots // gap
        if low > high:
            return
        missing = sigma // gcd(sigma, 2*n)
        if gcd(missing, n) > 1:
            return
        demands = factors(missing)
        if len(demands) > slots:
            return
        if slots == 1:
            q, remainder = divmod(sigma, gap)
            options = [q] if remainder == 0 and q >= low and q % 2 else []
        elif len(demands) == slots:
            options = []
            for p, exponent in demands.items():
                q = p**exponent
                while q <= high:
                    if q >= low:
                        options.append(q)
                    q *= p
        else:
            options = range(low, high+1, 2)

        for q in options:
            cost = ((q+1) & -(q+1)).bit_length()-1
            if cost <= slots and gcd(n,q) == 1 and is_prime_power(q):
                visit(n*q, sigma*(q+1), q+2, slots-cost)

    visit(2**a, 2**a+1, 3, a+1)
    return nodes, sorted(found)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exponents", nargs="+", type=int)
    for a in parser.parse_args().exponents:
        nodes, found = search(a)
        print(f"a={a}: nodes={nodes}, solutions={found}", flush=True)
