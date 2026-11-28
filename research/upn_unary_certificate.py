"""Bounded unary totalizer for the prime-valuation equations."""
from collections import defaultdict
from itertools import combinations

import upn_sat_certificate as cert
from upn_prune import prune


def thresholds(formula, terms, cap):
    """Output k (one-based) means the weighted sum is at least k."""
    level = [[x] * min(w, cap) for x, w in terms]
    while len(level) > 1:
        next_level = []
        for pos in range(0, len(level) - 1, 2):
            left, right = level[pos:pos + 2]
            out = [formula.fresh() for _ in range(min(cap, len(left) + len(right)))]
            for i in range(len(left) + 1):
                for j in range(min(len(right), len(out) - i) + 1):
                    k = i + j
                    if k:
                        formula.add(-(left[i-1] if i else formula.T),
                                    -(right[j-1] if j else formula.T), out[k-1])
                    if k < len(out):
                        formula.add(left[i] if i < len(left) else -formula.T,
                                    right[j] if j < len(right) else -formula.T, -out[k])
            next_level.append(out)
        if len(level) % 2:
            next_level.append(level[-1])
        level = next_level
    return level[0] if level else []


def encode(components, factors, exclude_known=True):
    live, _ = prune(components, factors)
    print("Valuation pruning:", len(components), "->", len(live), flush=True)
    qs = sorted(live)
    ids = {q: i for i, q in enumerate(qs, 1)}
    formula = cert.CNF(len(qs))
    incoming, bases = defaultdict(list), defaultdict(list)
    for q, x in ids.items():
        p, e = live[q]
        bases[p].append((x, e + int(p == 2)))
        for r, v in factors[q].items():
            incoming[r].append((x, v))
    formula.add(*(x for x, _ in bases[2]))
    for r in sorted(set(bases) | set(incoming)):
        options = bases[r]
        for (x, _), (y, _) in combinations(options, 2):
            formula.add(-x, -y)
        maximum = max((d for _, d in options), default=0)
        sums = thresholds(formula, incoming[r], maximum + 1)
        for k in range(1, max(maximum, len(sums)) + 1):
            demand = formula.orgate([x for x, d in options if d >= k])
            formula.equiv(sums[k-1] if k <= len(sums) else -formula.T, demand)
    if exclude_known:
        for known in cert.KNOWN:
            if set(known) <= components.keys():
                assert set(known) <= ids.keys()
                formula.add(*(-ids[q] for q in known))
    return formula, qs


if __name__ == "__main__":
    cert.encode = encode
    cert.main()
