"""Exact search with a p-adic carrying bound for a reserved odd prime.

Let N = 2^a * p^e * M with p odd and p not dividing M. Comparing the
p-adic valuations of sigma*(N) = 2N gives
    v_p(prod over all components x other than p^e of (x+1)) = e.
A component x whose successor carries p^j satisfies x+1 >= 2*p^j.
At every node the search knows a lower bound E for e, the valuation c
already carried by the chosen components and at most `count` further
ordinary components plus the pending powers. The exact rational maximum
of the abundance of these future components subject to carrying at least
E-c further units of p is computed by a small dynamic program. If even this
maximum stays below 2, the node has no completion.
"""
from fractions import Fraction
from functools import lru_cache
from math import gcd, prod

from upn_fixed_v2 import factors, is_prime_power
from verify_a18 import cost, factor


def vp(x, p):
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def best_ratio(bounds, need, p):
    """Max of prod (y_i+1)/y_i over y_i >= bounds[i], sum v_p(y_i+1) >= need.

    y_i + 1 is even, so v_p(y_i+1) >= j forces y_i >= 2*p**j - 1.
    Returns an upper bound (exact Fraction) for the attainable product.
    """
    # table[k] = best product of processed slots carrying at least k units
    table = [Fraction(1)] + [None]*need
    for low in bounds:
        new = [None]*(need+1)
        j, options = 0, []
        while True:
            y = max(low, 2*p**j - 1)
            options.append((j, Fraction(y+1, y)))
            if j >= need:
                break
            j += 1
        for k, value in enumerate(table):
            if value is None:
                continue
            for j, ratio in options:
                t = min(need, k+j)
                cand = value*ratio
                if new[t] is None or cand > new[t]:
                    new[t] = cand
        # carrying more than needed is allowed: keep monotone in k
        for k in range(need-1, -1, -1):
            if new[k+1] is not None and (new[k] is None or new[k+1] > new[k]):
                new[k] = new[k+1]
        table = new
    return table[need]


def adic_possible(adic, n, sigma, pending, count, low):
    p = adic
    if n % p == 0:
        target = vp(n, p)
    elif p in pending:
        target = vp(pending[p], p)
    else:
        return True
    carried = vp(sigma, p)
    need = target - carried
    if need <= 0:
        return True
    bounds = [q for r, q in pending.items() if r != p] + [low]*count
    if not bounds:
        return False
    best = best_ratio(bounds, need, p)
    if best is None:
        return False
    num, den = sigma, n
    if p in pending:
        num *= pending[p]+1
        den *= pending[p]
    return num*best.numerator >= 2*den*best.denominator


def search(a, components=(), reserve=None, start=3, adic=None):
    """All ordinary components still to be selected are >= start.

    A reserved pair (p,e) requires a full component p**j with j >= e.
    """
    n, sigma, slots = 2**a, 2**a+1, a+1
    for q in components:
        if q <= 1 or gcd(q, n) != 1 or len(factor(q)) != 1:
            raise ValueError("invalid full component", q)
        n *= q
        sigma *= q+1
        slots -= cost(q)
    initial = {}
    if reserve:
        p, e = reserve
        if e < 1 or factor(p) != {p: 1} or n % p == 0:
            raise ValueError("invalid reserved base", reserve)
        initial[p] = p**e
    found = set()
    nodes = 0

    def visit(n, sigma, low, free, pending):
        nonlocal nodes
        nodes += 1
        if free < 0:
            return
        gap = 2*n-sigma
        if gap <= 0:
            if gap == 0 and not pending and free == 0:
                if prod(p**e+1 for p,e in factor(n).items()) == 2*n:
                    found.add(n)
            return

        common = gcd(sigma, 2*n)
        available, missing = 2*n//common, sigma//common
        if gcd(missing, n) != 1:
            return

        def compatible(q):
            return gcd((q+1)//gcd(q+1, available), n) == 1

        pending = pending.copy()
        for p, lower in pending.items():
            power = 1
            while missing % p == 0:
                missing //= p
                power *= p
            power = max(power, lower)
            while not compatible(power):
                power *= p
            pending[p] = power
        if free == 0 and missing != 1:
            return
        demands = factor(missing)
        if len(demands) > free:
            return
        for p, e in demands.items():
            power = p**e
            while power < low:
                power *= p
            pending[p] = power
        if demands:
            visit(n, sigma, low, free-len(demands), pending)
            return

        count = free
        if n%3 == 0 and available%3 and (sigma//common)%3:
            parity = int(available%3 != (sigma//common)%3)
            if (count+len(pending))%2 != parity:
                count -= 1
            if count < 0:
                return
        if adic is not None and not adic_possible(adic, n, sigma, pending, count, low):
            return
        upper_num = sigma*prod(q+1 for q in pending.values())
        upper_den = n*prod(pending.values())
        deficit = 2*upper_den-upper_num
        if pending and (deficit <= 0 or
                        (2*upper_den*count > 3*max(100,low)*deficit
                         and min(pending.values()) < 3*low)):
            p = min(pending, key=pending.get)
            q = pending.pop(p)
            visit(n*q, sigma*(q+1), low, free+1-cost(q), pending)
            pending[p] = q*p
            visit(n, sigma, low, free, pending)
            return
        if count == 0:
            return
        high = 2*upper_den*count//deficit
        if low > high:
            return
        if count == 1 and not pending:
            q, remainder = divmod(sigma, gap)
            options = [q] if remainder == 0 and low <= q <= high else []
        elif count == 1:
            # The last ordinary q+1 divides available times the pending powers.
            odd_parts = [1]
            sources = list(factor(available).items()) + [(p,None) for p in pending]
            for p, exponent in sources:
                if p == 2 or (exponent is not None and p in pending):
                    continue
                previous = odd_parts.copy()
                power, j = p, 1
                while 2*power <= high+1 and (exponent is None or j <= exponent):
                    odd_parts.extend(x*power for x in previous if 2*x*power <= high+1)
                    power *= p
                    j += 1
            options = (2**c*x-1 for c in range(1,free+1) for x in odd_parts
                       if low <= 2**c*x-1 <= high)
        else:
            options = range(low, high+1, 2)

        for q in options:
            if (q%2 and cost(q) <= free and gcd(q,n) == 1 and compatible(q)
                    and all(q%p for p in pending) and is_prime_power(q)):
                visit(n*q, sigma*(q+1), q+2, free-cost(q), pending)

    visit(n, sigma, start, slots-len(initial), initial)
    return nodes, sorted(found)


