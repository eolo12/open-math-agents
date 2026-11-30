"""Necessary witnesses for unexpanded high dyadic exponent classes."""
from math import gcd
from functools import lru_cache
from itertools import combinations


@lru_cache(maxsize=100000)
def tail_divides(p, first, support, bits):
    """Could an odd prime in support divide p**d+1 for some dyadic d>=first?"""
    support //= support & -support
    if support == 1:
        return False
    d = first
    value = pow(p,d,support)
    while d*(p.bit_length()-1) < bits:
        if gcd(value+1,support)>1:
            return True
        d*=2
        value=value*value%support
    return False


def missing_tails(selected,support,bits):
    return tuple((p,-d) for p,d in selected.items()
                 if d<0 and not tail_divides(p,-d,support,bits))


def covers(tails,support,bits):
    return all(tail_divides(p,d,support,bits) for p,d in tails)


@lru_cache(maxsize=1024)
def tail_product(p,first,bits):
    """Odd part of the product of all possible high dyadic factors."""
    d=first
    while d*(p.bit_length()-1)<bits:
        d*=2
    if d==first:
        return 1
    value=(p**d-1)//(p**first-1)
    return value//(value & -value)


def enough_bases(tails,free,bits):
    """Disjoint tail supports force distinct extra prime bases."""
    if len(tails)<=free:
        return True
    blocks=[tail_product(p,d,bits) for p,d in tails]
    for subset in combinations(blocks,free+1):
        if all(gcd(x,y)==1 for x,y in combinations(subset,2)):
            return False
    # Assign every required block to a witness group. One prime can
    # witness a group only if the gcd of all its blocks exceeds one.
    # A completion with at most free outside bases induces such a
    # partition, even when a base witnesses several blocks.
    def assign(index,groups):
        if index==len(blocks):
            return True
        block=blocks[index]
        for i,group in enumerate(groups):
            common=gcd(block,group)
            if common>1 and assign(index+1,groups[:i]+(common,)+groups[i+1:]):
                return True
        return len(groups)<free and assign(index+1,groups+(block,))
    return assign(0,())
