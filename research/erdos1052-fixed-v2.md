# An exhaustive fixed-exponent search for unitary perfect numbers

Write n=2^a m with m odd. For 1 ≤ a ≤ 15 the complete search returns exactly 6, 60, 90 and 87360. It also returns the empty set for each of a=17,19,21. Thus any unitary perfect number besides the five known ones is divisible by 65536. The odd part is unrestricted in all these searches. The computation is independent of the earlier component-box certificate.

## Why the enumeration is finite and exhaustive

At a prefix of the increasing list of odd prime-power components write N for the current product (including the full even component), and S for the product of q+1 over its components. A solution satisfies S=2N at completion. Each additional component increases S/N strictly. The remaining valuation budget is s=a+1−v₂(S). Each additional odd component costs v₂(q+1) ≥ 1, so there are at most s remaining components.

If S<2N and q is the smallest remaining component, S/(2N) is the product of x/(x+1) over the remaining components x. Since all x ≥ q, Bernoulli's inequality gives S/(2N) ≥ (1−1/(q+1))^s ≥ 1−s/(q+1). In particular q ≤ floor(2Ns/(2N−S)). This upper bound is recomputed at every prefix. With only one budget unit left, the only possible final component is exactly S/(2N−S).

Write M=S/gcd(S,2N). Every prime power dividing M must divide the remaining product with at least that multiplicity. A common prime between M and N precludes a completion because the selected components already use that base. If M has more distinct primes than remaining slots, discard the prefix. If the counts coincide, each remaining component must be a power of one of those primes with exponent at least its exponent in M. Otherwise enumerate odd prime powers in the allowed interval. The next lower bound is q+2 and its base must be coprime to N. This covers every possible completion. Above the deterministic primality range the component filter admits a superset; a direct independent factorization check guards every reported solution. The program stops if it cannot verify a required factorization within its proof range.

## Reproduction

Use Python with SymPy 1.14.0. From the research directory run:

```sh
python upn_fixed_v2.py 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 17 19 21
```

| Exact a | Visited prefixes | Returned integers |
|---:|---:|---|
|1|4|6, 90|
|2|5|60|
|3|7|none|
|4|12|none|
|5|15|none|
|6|28|87360|
|7|34|none|
|8|112|none|
|9|44|none|
|10|86|none|
|11|189|none|
|12|7137|none|
|13|429|none|
|14|782732|none|
|15|715|none|
|17|2844|none|
|19|12455|none|
|21|203644|none|

A direct sum of proper unitary divisors through 100,000 independently returned the four integers in the table. A separate test restricted to the known fifth number's odd components recovered it at a=18; that targeted test makes no completeness claim for a=18.

[Source](upn_fixed_v2.py). For historical context [Wall (1988), p. 312](https://www.fq.math.ca/Scanned/26-4/wall.pdf) records the earlier necessary condition a>10 and uses a related abundance bound on the smallest unknown component. These computations do not establish historical priority or a bound on all possible exponents.