"""Ordered partition at exact v2=a with optional fixed out-of-order components.

A node is (prefix, fixed): prefix is an increasing tuple of full odd
components and fixed a tuple of further full components that are not
subject to the ordering. Its children enumerate the smallest further
ordinary component q (not in fixed): with n, s over prefix and fixed,
q <= 2nk/(2n-s) for the unspent valuation budget k. A leaf is searched
exactly with all later ordinary components above q.
"""
from math import gcd, prod

from upn_fixed_v2 import is_prime_power
from verify_a18 import cost, search


def totals(a, comps):
    n = 2**a * prod(comps)
    s = (2**a + 1) * prod(x+1 for x in comps)
    return n, s, a + 1 - sum(map(cost, comps))


def children(a, prefix, fixed):
    comps = prefix + fixed
    n, s, slots = totals(a, comps)
    if s >= 2*n:
        raise ArithmeticError("expected a deficient splitting node", prefix, fixed)
    high = 2*n*slots // (2*n - s)
    low = prefix[-1] + 2 if prefix else 3
    for q in range(low, high+1, 2):
        if gcd(q, n) != 1 or not is_prime_power(q):
            continue
        numerator = s*(q+1)
        unpaid = numerator // gcd(numerator, 2*n*q)
        if gcd(unpaid, n*q) == 1:
            yield prefix + (q,)


def leaf(a, prefix, fixed):
    nodes, solutions = search(a, prefix + fixed, start=prefix[-1]+2)
    if solutions:
        raise ArithmeticError("solution found", prefix, fixed, solutions)
    return nodes
