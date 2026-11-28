"""Find divisibility conditions forcing two repeated odd prime bases."""
from collections import Counter
from math import prod

from upn_closure_search import factor, isprime


def forced(seed, exceptional=None):
    seen = set()
    counts = Counter()
    stack = [seed]
    while stack:
        source = stack.pop()
        factors = factor(source + 1)
        assert prod(p ** e for p, e in factors) == source + 1
        assert all(isprime(p) for p, _ in factors)
        for p, e in factors:
            if p == 2:
                continue
            counts[p] += e
            if p != exceptional and p not in seen:
                seen.add(p)
                stack.append(p)
    return counts


def obstruction(d):
    seed = 2 ** d
    counts = forced(seed)
    if max(counts.values(), default=0) < 2:
        return False
    for exceptional in counts:
        remaining = forced(seed, exceptional)
        if all(p == exceptional or e < 2 for p, e in remaining.items()):
            return False
    return True


if __name__ == "__main__":
    cases = [d for d in range(1, 64) if obstruction(d)]
    minimal = [d for d in cases if not any(d % k == 0 and (d // k) % 2 for k in cases if k < d)]
    print("Obstructions:", cases)
    print("Minimal under odd multiplication:", minimal)
