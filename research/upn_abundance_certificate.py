"""Exact abundance bounds and factor requirements for the bounded UPN model."""
from collections import Counter, defaultdict
from math import prod

import upn_sat_certificate as certificate
import upn_unary_certificate as unary


def arithmetic_cuts(components, factors, formula, qs):
    ids = {q: i for i, q in enumerate(qs, 1)}
    bases = defaultdict(list)
    donors = defaultdict(list)
    for q in qs:
        p, _ = components[q]
        bases[p].append(q)
        for r in factors[q]:
            donors[r].append(q)

    cutoff = 500
    small = [q for q in qs if components[q][0] != 2 and q <= cutoff]
    found = set()
    nodes = 0

    def visit(selected, demand, incoming, excluded):
        nonlocal nodes
        nodes += 1
        # Every cut below is conditional on these selected and excluded values.
        prefix = [-ids[q] for q in selected] + [ids[q] for q in sorted(excluded)]

        def allowed(q):
            p, e = components[q]
            return (q not in excluded and p not in demand and e >= incoming[p]
                    and all(r not in demand or incoming[r] + v <= demand[r]
                            for r, v in factors[q].items()))

        num = prod(q + 1 for q in selected)
        den = prod(selected)
        if num > 2 * den:
            formula.add(*prefix)
            return
        if num == 2 * den:
            # Every strict extension increases the abundance ratio.
            found.add(tuple(sorted(selected)))
            return

        top = [q for q in small if allowed(q)]
        slots = demand[2] - incoming[2]
        assert slots >= 0

        def can_reach(skip):
            # Skipping the first 'skip' choices leaves at most 'slots'
            # odd components. Maximize the remaining product using the lowest
            # available power of each distinct base, then use a bound of
            # (cutoff + 1)/cutoff for each remaining slot, including unused ones.
            n, d, free = num, den, slots
            seen = set()
            for q in top[skip:]:
                p, _ = components[q]
                if free and p not in seen:
                    n *= q + 1
                    d *= q
                    free -= 1
                    seen.add(p)
            return n * (cutoff + 1) ** free >= 2 * d * cutoff ** free

        if not can_reach(0):
            formula.add(*prefix)
            return
        missing = incoming.keys() - demand.keys()
        if missing:
            r = min(missing, key=lambda r: (len(bases[r]), r))
            choices = [q for q in bases[r] if allowed(q)]
        else:
            unsupplied = [r for r in demand if incoming[r] < demand[r]]
            assert unsupplied
            r = min(unsupplied, key=lambda r: (len(donors[r]), r))
            choices = [q for q in donors[r] if allowed(q)]
            if sum(factors[q][r] for q in choices) < demand[r] - incoming[r]:
                choices = []

        size = min(len(choices) - 1, len(top), 8)
        if size > 0 and not can_reach(size):
            choices = top[:size]
        # A solution extending this prefix must select a listed component.
        formula.add(*prefix, *(ids[q] for q in choices))
        omitted = excluded.copy()
        for q in choices:
            p, e = components[q]
            visit(selected + [q], demand | {p: e}, incoming + Counter(factors[q]), omitted)
            omitted.add(q)

    for q in bases[2]:
        visit([q], {2: components[q][1] + 1}, Counter(factors[q]), set())
    expected = {tuple(sorted(k)) for k in certificate.KNOWN if set(k) <= ids.keys()}
    if found != expected:
        raise ValueError(f"Bounded solutions differ from the expected tuples: {found ^ expected}")
    return nodes, sorted(prod(k) for k in found)


def encode(components, factors, exclude_known=True):
    formula, qs = unary.encode(components, factors, exclude_known)
    before = len(formula.clauses)
    nodes, solutions = arithmetic_cuts(components, factors, formula, qs)
    print("Arithmetic tree:", nodes, "nodes,", len(formula.clauses) - before,
          "conditional clauses,", solutions, flush=True)
    return formula, qs


if __name__ == "__main__":
    certificate.encode = encode
    certificate.main()
