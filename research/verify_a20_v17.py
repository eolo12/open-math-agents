"""Exclude ordered prefixes at v2=20 by partitioning the exponent of 17."""
from verify_a18 import search
from verify_a20_prefixes import OPEN

FRONTIER = (
    (3, 7, 11, 13, 19, 25, 61),
    (3, 7, 11, 13, 19, 25, 67),
)


def check(prefix):
    total = 0
    for exponent in range(2, 18, 2):
        nodes, solutions = search(20, prefix + (17**exponent,), start=prefix[-1]+2)
        if solutions:
            raise ArithmeticError("solution found", prefix, exponent, solutions)
        print(prefix[-1], exponent, nodes, flush=True)
        total += nodes
    nodes, solutions = search(20, prefix, reserve=(17, 18), start=prefix[-1]+2)
    if solutions:
        raise ArithmeticError("solution found in tail", prefix, solutions)
    print(prefix[-1], ">=18", nodes, flush=True)
    return total + nodes


if __name__ == "__main__":
    if not set(FRONTIER) <= OPEN:
        raise ArithmeticError("unexpected frontier")
    total = sum(map(check, FRONTIER))
    print("complete", len(FRONTIER), "families;", total, "prefixes")
