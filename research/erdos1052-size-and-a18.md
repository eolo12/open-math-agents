# A bounded classification and necessary conditions at exact 2-adic exponent 18

The global search returns precisely 6, 60, 90, 87360 and 146361946186458562560000 through 10^70 inclusive. Separately, with the odd part unrestricted, the exact-18 search returns Wall's number as the unique solution divisible by 25. Any other solution with exact 2-adic exponent 18 must have full components 3, 5, 7 and 13, and its smallest remaining odd component must be 67, 73 or 121. In those three remaining cases a separate size-bounded verification finds no solution through 10^110 inclusive. A component means the entire power of one prime in the factorization.

## Why a bounded search covers the integers

Write the unitary divisor sum as σ*(n) = ∏(q+1) over full prime powers q. An odd solution greater than 1 would have exactly one odd prime factor because the 2-adic valuation of 2n is 1. For a single component the equation is n+1 = 2n, which gives no such solution. The integer 1 also fails. For an even solution with even component 2^a, its odd part must be a multiple of 2^a+1. Thus the outer loop only needs a with 2^a(2^a+1) ≤ B.

At a prefix N of the factorization, let S be its exact unitary divisor sum, k = a+1−v₂(S), and Δ = 2N−S. Any proper completion increases S/N. If Δ is positive, every further component x must satisfy x ≥ S/Δ. If x is the smallest of j remaining components, then S/(2N) ≥ (1−1/(x+1))^j ≥ 1−j/(x+1), so x ≤ 2Nj/Δ. Also x^j ≤ B/N and j ≤ k. These give rigorous bounds using only integer arithmetic.

Let M = S/gcd(S,2N). Then M divides the unfinished part and must be coprime to N. If p^e divides M, the final component of base p is at least p^e. Increase its lower bound to satisfy the current ordering and to avoid spending more of an already fixed prime in x+1 than 2N/gcd(S,2N) can supply. Calling the resulting prime power Lp, every final answer must be a multiple of N M ∏(Lp/p^e), with one factor in the product for each recognized base. The search chooses a required base and tries every allowable power within B. These powers can be chosen out of order. The ordinary lower bound increases past x only when x is selected as the smallest remaining component.

Partial factoring is sufficient. The unprocessed divisor is retained in M for size checks. After trial division through 1000, each of its distinct prime factors exceeds 1000. The code bounds their count by the remaining slots and by repeated multiplication by 1001. For each such component the abundance factor is at most 1+1/max(1001,low). Every component based outside M divides the remaining size allowance after the mandatory divisor has been paid. Replacing these optional components by successively smaller admissible odd candidates gives an upper bound for their abundance. A branch is rejected by this bound only when it falls strictly short of 2. With no recognized demands the solver enumerates the smallest component directly. Every positive answer is checked against the original equation.

## The unrestricted exact-18 calculation

Since 2^18+1 = 5·13·37·109, all four primes divide the odd part. The verifier splits the exponent of 5 into 1, 2, 3, 4 and at least 5. Its only answer for the last four cases has exponent 4 and is Wall's number. If 5 occurs just once, 3 divides 5+1. The successive exclusions show that 3, 13 and then 7 (forced by 13+1) must each occur exactly once.

For the resulting fixed part N = 2^18·3·5·7·13, the remaining abundance ratio is exactly 2N/S = 4096/4033. All four odd primes in N have exhausted their numerator allowance. Consequently each remaining odd component q is coprime to 1365 and q+1 is also coprime to 1365. The smallest q is at least 65 by the lower bound above and at most 780 since 12 valuation units remain. The verifier generates the whole interval of admissible odd prime powers. It explicitly leaves 67, 73 and 121 open and obtains an empty solution set for each other admissible value.

The exact-18 search can reserve a required base before choosing its exponent. Its minimum is a prime power L, so its abundance factor is at most 1+1/L. Each reservation costs one valuation unit until its actual cost v₂(q+1) is known. The search either fixes L and charges the actual cost or keeps the same base with strictly higher exponent. Raising a minimum uses only forced divisibility and compatibility with already fixed components. When the reserved upper factors leave a deficit, the same Bernoulli bound limits the smallest ordinary component, with the remaining unreserved count in place of j. When 3 is fixed and its valuation is exhausted, each remaining x is 1 modulo 3, so (x+1)/x is −1 modulo 3. The reduced equation fixes the parity of the remaining component count. If only one ordinary component can remain, its numerator divides the available fixed numerator budget times powers of reserved bases; the verifier enumerates this superset of admissible numerators. Known examples are checked at smaller even exponents as positive controls.

Two further restrictions follow directly. The exponent of 37 is at least 3 because 37 is below 65 and 37²+1 is divisible by 5. The exponent of 109 is a multiple of 4: odd exponents would introduce a factor of 5 in 109^h+1; exponents congruent to 2 modulo 4 would introduce a factor of 13 since 109² ≡ −1 (mod 13).

## Reproduction

Use Python 3.12 and SymPy 1.14.0 in the research directory. Both scripts use the checked factorization and one-sided prime-power filter in upn_fixed_v2.py. These are computer-assisted results. The global finiteness problem and historical priority are separate questions.


```sh
python upn_size.py 70 --workers 3
python verify_a18.py
```

The global run covered all 116 possible positive even-component exponents and visited 3,370,505 prefixes. The unrestricted exact-18 run completed 40 searches in 625,379 prefixes. The additional three bounded searches visited 15,631 prefixes in total. A separate direct divisor-sum sieve through 100,000 recovered the first four examples. Running the size search at Wall’s number and one below it also checked the inclusive endpoint.

[Definition and known examples](https://mathworld.wolfram.com/UnitaryPerfectNumber.html) · [Wall’s identification of the fifth example](https://doi.org/10.4153/CMB-1975-021-9) · [Erdős problem 1052](https://www.erdosproblems.com/1052)
