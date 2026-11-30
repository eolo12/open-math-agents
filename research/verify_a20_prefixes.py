"""Classify the possible initial full odd prime powers at exact v2 = 20."""
from math import gcd, prod

from upn_fixed_v2 import is_prime_power
from v2_ceiling import exclude
from verify_a18 import cost, search

OPEN = {
    (3, 5, 7, 13),
    (3, 5, 7, 19, 37), (3, 5, 7, 19, 43),
    (3, 5, 7, 19, 61), (3, 5, 7, 19, 67),
    (3, 7, 11, 13, 19, 25, 61), (3, 7, 11, 13, 19, 25, 67),
}


def children(prefix):
    n = 2**20 * prod(prefix)
    s = (2**20 + 1) * prod(q + 1 for q in prefix)
    if s >= 2*n:
        raise ArithmeticError("expected a deficient splitting prefix", prefix)
    slots = 21 - sum(map(cost, prefix))
    high = 2*n*slots // (2*n-s)
    low = prefix[-1] + 2 if prefix else 3
    for q in range(low, high + 1, 2):
        if gcd(n, q) != 1 or not is_prime_power(q):
            continue
        numerator = s * (q + 1)
        unpaid = numerator // gcd(numerator, 2*n*q)
        if gcd(unpaid, n*q) == 1:
            yield prefix + (q,)


def main():
    print("ceiling prefixes", exclude(20, 65536), flush=True)
    seen = set()
    counters = [0, 0]

    def visit(prefix):
        if prefix in OPEN:
            seen.add(prefix)
        elif any(case[:len(prefix)] == prefix for case in OPEN):
            for child in children(prefix):
                visit(child)
        else:
            nodes, solutions = search(20, prefix, start=prefix[-1]+2)
            if solutions:
                raise ArithmeticError("solution found", solutions, prefix)
            counters[0] += 1
            counters[1] += nodes

    visit(())
    if seen != OPEN:
        raise ArithmeticError("frontier mismatch", OPEN - seen)
    print("excluded sibling families, prefixes visited:", *counters)
    print("open ordered prefixes:", sorted(seen))


if __name__ == "__main__":
    main()
