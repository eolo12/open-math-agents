# Forcing two distinct odd prime squares in a unitary perfect number

Write n = 2^a m with m odd. If a is an odd multiple of 12, at least one of 17² and 3² divides m, and at least one of 241² and 11² divides m. The two pairs are disjoint.

**Proof.** For the exact prime-power components q of n, unitary perfection gives ∏(q+1)=2n. Since 2^12+1=17·241 divides 2^a+1, both odd primes divide n. If 17 occurs to exponent one, 17+1=18 divides 2n, so 3² divides n. Otherwise 17² divides n. Similarly, if 241 occurs just once then 241+1=242 forces 11² to divide n. Otherwise 241² divides n.

## Finite witnesses for unbounded families

For each d in the list below, every unitary perfect number with a an odd multiple of d has at least two distinct odd prime squares dividing it. There is no upper bound on a or n.

    12 14 20 24 25 26 27 28 29 30 32 33 34 35 38 39 40 41
    44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 62 63

**Verification argument.** Suppose at most one odd prime b occurs with exponent greater than one. Factor 2^d+1, a divisor of 2^a+1. Every odd prime r encountered must divide n. Unless r=b, it is a full component, so r+1 also divides the left side of the product identity as a separate factor. Process each newly forced simple prime once. Sum valuations across those distinct factors and the initial seed. A sum of at least two for any odd prime other than b contradicts the hypothesis. The iteration terminates because odd primes dividing r+1 for odd prime r are smaller than r.

First run this procedure treating every encountered prime as simple. If b is absent from that closure (including the case of no b), this gives valid inferences throughout. Otherwise rerun for each possible b in that finite closure, stopping expansion at b and allowing unlimited incoming valuation there. Retain d only if every choice gives a contradiction. [Verifier](upn_two_repeated.py) tests all d from 1 through 63 using the shared deterministic 64-bit primality test and checks the factorization products. Its full list contains 39 exponents. The displayed 36 suffice after removing odd multiples of smaller listed exponents.

This restriction complements Graham's [squarefree odd-part classification](https://www.fq.math.ca/Scanned/27-4/graham.pdf) and concerns the same general factor-dependency method studied by [Maciejewski](https://arxiv.org/abs/2605.20475). The calculation makes no priority claim and leaves candidates with two or more repeated odd primes.