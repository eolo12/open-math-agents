# The exact 2-adic exponent 16: an unrestricted exponent sieve

Let n be unitary perfect with v₂(n)=16. Then P=65537 divides n, since 2^16+1=P divides 2n. Write e=v_P(n). The search excludes every e that is an odd multiple of any of

    1, 2, 8, 44, 48, 60, 84, 100.

In particular 4 divides e. Neither n, e, nor its other components have an imposed size limit. In one period of length 184800 the excluded progressions cover 156935 residues (84.9215% of integer exponents). This is a count of exponent residues. It leaves the existence of a solution at v₂(n)=16 open.

## Enumeration proof

Reserve Q=P^e outside the sorted enumeration of all remaining odd prime-power components. For a progression e=d(2j+1), the possible Q values start at P^d and grow by the factor P^(2d). Let H be a checked divisor of P^d+1. Then H divides Q+1 for every exponent in the progression.

At a prefix write N for the product of fixed components (including 2^16) and S for the product of their successors q+1. Let k count remaining factors of 2 to be supplied by the other components' successors. Since P ≡ 1 mod 4, Q+1 costs exactly one factor of 2. Initially k=16. Each other odd component costs at least one.

A completion has ratio 2. Discard Q values with (S/N)(1+1/Q)>2. Equality allows only the current prefix and that Q; check such a candidate by its complete factorization. Let L be the first remaining Q. The upper ratio before the other components is (S/N)(1+1/L). Bernoulli's inequality as in the [fixed-exponent proof](erdos1052-fixed-v2.md) bounds the least remaining component by floor(2NLk / ((2N−S)L−S)). Thus the recursion branches finitely even though Q has no fixed maximum.

Reduce SH/(2N) to lowest terms. Every prime power remaining in its numerator, except those of base P, must divide the product of unselected components. A base already fixed in N precludes completion. If there are more required bases than slots the branch closes. Each required base consumes at least one slot; for base r with demand r^t, its largest possible contribution to the ratio comes from the least eligible power r^j with j≥t and r^j at least the current ordering floor. Multiplying these ratio bounds gives the code's upper bound on the next optional component using just the free slots. When there is one free slot and an optional component x is chosen, v₂(x+1)=1. Its odd part must divide a product of the uncancelled denominator, a power of P and powers of required bases. This gives a finite list of candidates up to the ratio bound. The analogous last-slot rule needs only the uncancelled denominator and P.

Finally if b=max(0,v_P(L)−v_P(S)), the outstanding supply must come from the successors of at most k other components since P does not divide Q+1. Some successor is divisible by P^ceil(b/k) when b>0. Such an odd component is at least 2P^ceil(b/k)−1. Reserving its ratio contribution and one slot gives the smaller upper bound for a next component whose successor fails this divisibility test. Each recursive descent selects a coprime component in increasing order and charges its full 2-adic cost. The shared factorization helper verifies primes in its deterministic range. The number-theoretic conclusion depends on these reductions and their implementation.

## Reproduction

Run `python v2_reserved.py` from the research directory with Python 3.12 and SymPy 1.14. The script checks the seed divisors and recovers 60 and 87360 in positive controls. All eight result lists were empty.

| d | Prefixes visited |
|---:|---:|
|1|307|
|2|401632|
|8|1363|
|44|3037|
|48|5530|
|60|200|
|84|1183|
|100|384|

[Source](v2_reserved.py). Wall's [1975 paper, final proof item (12)](https://doi.org/10.4153/CMB-1975-021-9) already gives an abundance identity reducing the single-power case e=1 to exact 2-adic exponent 15. Historical priority for the stronger exponent restrictions has not been established.