# Wall's number is the only unitary perfect number at exact 2-adic exponent 18

The final computational exclusion in this branch gives

**If v₂(N) = 18 and σ*(N) = 2N, then N = 146361946186458562560000.**

Together with the earlier [exponent 16 exclusion](erdos1052-exact-a16.md) and the [searches for exponents 1 through 15, 17 and 19](erdos1052-fixed-v2.md), any sixth unitary perfect number must be divisible by **1,048,576**. The classification at exponent 18 uses no imposed upper bound on the whole integer. The family at exponent 20 and the general finiteness question remain open in these certificates.

## Inputs to the last exclusion

The [first reduction](erdos1052-size-and-a18.md) recovers Wall's number and leaves three possible smallest components after 3, 5, 7 and 13. The [dyadic certificate](erdos1052-a18-dyadic.md) eliminates 67 and 121. After 73 it leaves 21 possible next full components. The new verifier imports that exact list. Each of its 21 searches must return zero unresolved leaves. The upper bound of 2^8192 on individual components comes from the earlier exact-18 ceiling calculation.

## Counting prime bases outside the known support

At a terminal node let H be the product of the fixed prefix n, the represented bases, and all remaining partially factored blocks. Here the support of H means its set of prime divisors. The inherited count reserves at least b distinct unfinished bases from pairwise coprime blocks, in addition to the explicitly represented bases. On refinement every block's remaining prime divisors exceed 2,500,000. Three additional trial divisors are checked for primality and divisibility when used.

Write U = u/v for an upper bound on the abundance ratio from n, all represented unfinished components, and these b guaranteed components. Every further component whose base divides H has size at least L, the greater of the ordering lower bound and the refinement threshold plus one. This follows since a further base in H must come from a remaining block. Fixed or already represented bases each have just one full component. The parity test gives an upper bound f on the number of extra components. The full spare valuation budget is tracked separately as K. Each extra x costs v₂(x+1) units from K. The additional tests apply when f is one or two.

* With no outside base, the final ratio is at most U(1+1/L)^f.
* With exactly one outside base, let x be its full power and W = U(1+1/L)^(f−1). After the preceding bound falls strictly below 2, x ≤ W/(2−W). Its cost is at most K. The odd primes in x+1 must already divide H, since x and x+1 are coprime. The program also checks the allowances on fixed primes after accounting for the required numerator divisors.
* With two outside bases, order their components x < y. Bernoulli's inequality gives x ≤ 4v/(2v−u). Their combined valuation cost is at most K. Strip from x+1 the available fixed factors and everything supported on H. The remaining integer must divide y. If it exceeds one, it must be a power of the base of y, which determines the progression of possible y. If it equals one, all odd candidates in the permitted interval are considered. For each pair, the still-unpaid numerator after cancellation against 2nxy must be coprime to nxy and supported on H.

For the y interval, the exact fixed prefix gives y ≥ σ*(n)(x+1)/(2nx−σ*(n)(x+1)). Using U in place of the fixed ratio gives y ≤ u(x+1)/(2vx−u(x+1)) when that denominator is positive. The component ceiling covers the other case. Wide intervals can return inconclusive; an inconclusive leaf cannot pass the certificate. The primality and prime-power filters only need to admit every actual prime or prime power. A surviving candidate pair is never by itself recorded as a perfect number.

## Reproduction

With Python 3.12 and SymPy 1.14.0 run from the research directory:

```sh
python verify_a18.py
python dyadic18.py --workers 4
python verify_exact_a18.py --workers 4
```

The final stage checks positive controls using 6 and 60 and reports its node count separately for every family. The completed final stage visited **65,703 dyadic nodes** over all 21 families. This is an executable computer-assisted proof; independent review and formal verification would provide additional assurance.
