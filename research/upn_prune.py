"""Sound upper and lower valuation capacity filters for component variables."""
from collections import Counter


def prune(components, factors):
    live = dict(components)
    rounds = []
    while True:
        supply = Counter()
        capacity = Counter()
        for q, (p, e) in live.items():
            capacity[p] = max(capacity[p], e)
            for r, v in dict(factors[q]).items():
                supply[r] += v
        # At most one power per prime base can occur. The extra factor 2
        # on the right contributes exactly one unit to the 2-adic demand.
        capacity[2] += 1
        rejected = [q for q, (p, e) in live.items()
                    if supply[p] < e + int(p == 2)
                    or any(v > capacity[r] for r, v in dict(factors[q]).items())]
        if not rejected:
            return live, rounds
        rounds.append(len(rejected))
        for q in rejected:
            del live[q]


if __name__ == "__main__":
    import upn_sat_certificate as certificate
    original_encode = certificate.encode

    def encode_pruned(components, factors, exclude_known=True):
        filtered, counts = prune(components, factors)
        for known in certificate.KNOWN:
            if set(known) <= components.keys():
                assert set(known) <= filtered.keys()
        print("Valuation pruning:", len(components), "->", len(filtered),
              "removed by round:", counts, flush=True)
        return original_encode(filtered, factors, exclude_known)

    certificate.encode = encode_pruned
    certificate.main()

