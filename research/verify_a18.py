"""Certify necessary conditions for a second unitary perfect number at v2=18."""
from functools import lru_cache
from math import gcd, prod

from upn_fixed_v2 import factors, is_prime_power

factor = lru_cache(maxsize=200000)(factors)
WALL = 146361946186458562560000
SMALL = (3, 5, 7, 13)


def cost(q):
    return ((q+1) & -(q+1)).bit_length()-1


def search(a, components=(), reserve=None, start=3):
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


def main():
    for a, expected in [(1,[6,90]), (2,[60]), (6,[87360])]:
        if search(a)[1] != expected:
            raise ArithmeticError("regression", a)
    work = [
        ((25,), None, 3, []), ((125,), None, 3, []),
        ((625,), None, 3, [WALL]), ((), (5,5), 3, []),
        ((5,), (3,2), 3, []), ((3,5), (13,2), 3, []),
        ((3,5,13), (7,2), 3, []),
    ]
    unresolved = {67, 73, 121}
    for q in range(65, 781, 2):
        if gcd(q*(q+1), prod(SMALL)) == 1 and is_prime_power(q) and q not in unresolved:
            work.append((SMALL+(q,), None, q+2, []))
    total = 0
    for fixed, reserve, low, expected in work:
        nodes, found = search(18, fixed, reserve, low)
        if found != expected:
            raise ArithmeticError(fixed, reserve, found)
        total += nodes
    print("complete", len(work), "searches,", total, "prefixes; unresolved", sorted(unresolved))
    from upn_size import search as bounded_search
    bounded_nodes = 0
    for q in sorted(unresolved):
        visited, found = bounded_search(18, 10**110, SMALL+(q,), q+2)
        if found:
            raise ArithmeticError("unexpected bounded solution", q, found)
        bounded_nodes += visited
    print("complete at 10^110", bounded_nodes, "prefixes across three cases")


if __name__ == "__main__":
    main()
