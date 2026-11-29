"""Bound all odd components of a unitary perfect number with fixed v2."""
from math import gcd

from upn_fixed_v2 import factors, is_prime_power


def exclude(a, bits):
    """Return the prefix count on success, or raise on an unresolved prefix."""
    if a < 1 or bits < 1:
        raise ValueError("expected positive a and bits")
    cutoff = 1 << bits
    nodes = 0

    def visit(n, sigma, low, slots):
        nonlocal nodes
        nodes += 1
        gap = 2*n - sigma
        if slots == 0 or gap <= 0:
            return
        high = 2*n*slots // gap
        if high < low:
            return
        common = gcd(sigma, 2*n)
        odd_common = common // (common & -common)

        def below(size, upper, left):
            # Every later positive gap retains odd_common and the accumulated
            # power of two. Charging one unit per component gives an envelope.
            while left > 1 and upper < cutoff:
                size *= upper
                left -= 1
                upper = max(upper, (size*left // odd_common) >> (a-left))
            return upper < cutoff

        if below(n, high, slots):
            return
        missing = sigma // common
        if gcd(n, missing) > 1:
            return
        required = factors(missing)
        if len(required) > slots:
            return
        if high >= cutoff:
            raise ArithmeticError("unresolved prefix", n, sigma, low, slots)

        mandatory = []
        top, bottom = sigma, n
        for prime, exponent in required.items():
            power = prime**exponent
            while power < low:
                power *= prime
            top *= power+1
            bottom *= power
            while power <= high:
                mandatory.append(power)
                power *= prime
        free = slots - len(required)
        cap = high if top >= 2*bottom else min(high, 2*bottom*free // (2*bottom-top))

        def candidates():
            if free:
                pole = sigma // gap
                start = max(low, (pole+1) | 1)
                while start <= cap:
                    end = min(cap, start + 2*max(1, (start-pole)//2))
                    # The already checked high bounds the current component.
                    # This interval needs visiting only for larger descendants.
                    if slots > 1:
                        next_upper = 2*n*start*(slots-1) // (gap*start-sigma)
                        if not below(n*end, next_upper, slots-1):
                            yield from range(start, end+1, 2)
                    start = end+2
            yield from (q for q in mandatory if not free or q > cap)

        for q in candidates():
            cost = ((q+1) & -(q+1)).bit_length()-1
            if cost <= slots and gcd(q, n) == 1 and is_prime_power(q):
                visit(n*q, sigma*(q+1), q+2, slots-cost)

    visit(2**a, 2**a+1, 3, a+1)
    return nodes
