"""Check zero, one or two remaining prime bases outside a given support."""
from math import gcd
from functools import lru_cache
from sympy import isprime, perfect_power
from upn_fixed_v2 import is_prime_power, factors
from upn_tail_support import covers, tail_divides, tail_product


def valuation(x):
    return (x & -x).bit_length()-1


def outside_part(value, support):
    while (shared := gcd(value, support)) > 1:
        value //= shared
    return value


def bounded_powers(first, base, low, high):
    power = first
    while power < low:
        power *= base
    while power <= high:
        yield power
        power *= base


@lru_cache(maxsize=1024)
def tail_common(tails,bits):
    common=0
    for p,d in tails:
        common=gcd(common,tail_product(p,d,bits))
    return common


def possible(n, sigma, low, u, v, support, numerator, extras, floor, slack, bits, tails=(), inside=True):
    """False excludes this leaf. True includes all inconclusive outcomes.

    u/v bounds the fixed and mandatory factors' combined abundance. Any
    further base inside support has component at least floor. extras is a
    count bound, whereas slack is the full remaining valuation budget.
    """
    if extras not in (1, 2):
        raise ValueError("expected one or two extra components")
    if u>=2*v:
        return True
    if not tails and inside and u*(floor+1)**extras >= 2*v*floor**extras:
        return True

    # One outside base x. The other possible extras are inside support.
    top = u*(floor+1)**(extras-1) if inside else u
    bottom = v*floor**(extras-1) if inside else v
    if top>=2*bottom:
        return True
    available = 2*n//gcd(numerator, 2*n)
    high_one=top//(2*bottom-top)
    shared_one=tail_common(tails,bits)
    if tails and shared_one==1:
        one_options=()
    elif tails and 1<shared_one<2**64:
        one_options=(x for p in factors(shared_one) for x in bounded_powers(p,p,low,high_one))
    elif (tails or not inside) and high_one-low>1000000:
        return True
    else:
        one_options=range(low | 1,high_one+1,2)
    for x in one_options:
        if valuation(x+1) > slack or gcd(x,support) != 1 or not is_prime_power(x):
            continue
        unpaid = (x+1)//gcd(x+1, available)
        if gcd(unpaid,n) == 1 and outside_part(unpaid,support) == 1 and covers(tails,x,bits):
            return True
    if extras == 1:
        return False

    # Two outside bases, with full powers x < y. Bernoulli bounds x.
    high = 4*v//(2*v-u)
    if high > 150000:
        return True
    for x in range(low | 1, high+1, 2):
        cost = valuation(x+1)
        if cost >= slack or gcd(x,support) != 1 or not is_prime_power(x):
            continue
        gap = 2*n*x-sigma*(x+1)
        if gap <= 0:
            continue
        unpaid = (x+1)//gcd(x+1,available)
        if gcd(unpaid,n) > 1:
            continue
        need = outside_part(unpaid,support)
        remaining_tails=tuple((p,d) for p,d in tails if not tail_divides(p,d,x,bits))
        shared=tail_common(remaining_tails,bits)
        if remaining_tails and shared==1:
            continue
        lower = max(x+2,(2*n*x-1)//gap)
        deficit = 2*v*x-u*(x+1)
        upper = u*(x+1)//deficit if deficit > 0 else 1 << bits
        if upper < max(lower,need):
            continue
        if need > 1:
            # Only y can supply need. If it is a prime power, its primitive
            # base determines all possible y. A probable prime may be admitted.
            base = int((perfect_power(need) or (need,1))[0])
            if not isprime(base):
                continue
            if remaining_tails and shared%base:
                continue
            options = bounded_powers(need,base,lower,upper)
        elif remaining_tails and 1<shared<2**64:
            options=(y for p in factors(shared) for y in bounded_powers(p,p,lower,upper))
        else:
            if upper-lower > 30000:
                return True
            options = range(lower | 1,upper+1,2)
        for y in options:
            if cost+valuation(y+1) > slack or gcd(y,support*x) != 1 or not is_prime_power(y):
                continue
            required = numerator*(x+1)*(y+1)
            fixed = n*x*y
            unpaid = required//gcd(required,2*fixed)
            if gcd(unpaid,fixed) == 1 and outside_part(unpaid,support) == 1 and covers(tails,x*y,bits):
                return True
    return False
