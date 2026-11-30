# Excluding the 67 and 121 families at exact 2-adic exponent 18

For a unitary perfect number with exact even component 2^18 other than Wall’s number, the smallest odd component after 3, 5, 7 and 13 must be **73**. This strengthens the [previous three-way restriction](erdos1052-size-and-a18.md). There is no imposed bound on the size of the integer.

## Finite coverage

Run the already published component-ceiling verifier at (18,8192). It finishes in 3,250 prefixes, proving that every odd component is strictly smaller than 2^8192 in this branch. For a required odd prime p, write the exponent as d times an odd positive integer, with d a power of two. Then p^d+1 divides the actual component numerator and has exactly the same 2-adic valuation. Checking every d with p^d < 2^8192 covers every exponent.

Let n be the fixed prefix and s its unitary divisor sum. If j components remain, their smallest value x satisfies s/(2n−s) ≤ x ≤ 2nj/(2n−s). The lower bound follows from the contribution of x alone, and the upper bound from Bernoulli’s inequality on the reciprocal factors. Each remaining component costs at least one unit of 19−v₂(s). The function next_values also enforces increasing order, prime-power status, disjoint bases, and numerator compatibility with the already fixed prime powers. Every enumerated prefix has a further required base, since it omits at least one of 37 and 109.

For the initial value 67, one dyadic tree suffices. For 121, the next-component bounds generate 60 values. The verifier treats 241 by one more subdivision into 102 possible third values. Each of these fixed prefixes returns zero unresolved leaves. For 73 the same bounds generate 193 possible second values, of which the verifier excludes 172. The remaining list is an upper bound on the possibilities.

## Why the dyadic tree covers all completions

At each node, T is the fixed numerator s times the product of p^d+1 from the selected classes. T divides twice the final number. Thus T/gcd(T,2n) divides the product of unfinished components. An excess power of any fixed prime is impossible. Every newly recognized odd prime outside the fixed prefix supplies a required base. For each such base the verifier rounds its minimum exponent up to meet this debt, the component ordering, the selected exponent class and numerator compatibility. Increasing a full prime power decreases its abundance factor (x+1)/x.

Trial division removes all prime factors through 10,000 from each residual block. Some further verified primes are extracted. At the designated difficult prefix the same test can refine remaining blocks through 500,000. After stripping all represented bases, choose pairwise coprime residual blocks. Each requires at least one additional base, or at least two when the block is composite and is not a perfect power. The lower bound of two uses a negative primality test and an exact perfect-power test. A positive probable-prime test alone gives only the conservative lower bound of one.

The free slots are the remaining 2-adic budget after charging one for each required unselected base and each guaranteed additional base. All future components are 1 modulo 3, since 3 is fixed and its numerator allowance is exhausted. Consequently each has abundance factor −1 modulo 3. The reduced target 2n/s determines the parity of their number, which can lower its upper bound by one. The maximal abundance is bounded by using the minimum admissible size for each represented base, the trial threshold and ordering bound for the guaranteed additional bases, and the ordering bound for all remaining slots. If this upper bound falls strictly below 2, the entire node is excluded. A surviving leaf with no further required base is explicitly counted as unresolved; the published verification fails if any such leaf occurs in a claimed exclusion.

## An arithmetic consequence of the surviving case

Write the number as 2^18·3·5·7·13·73·M with all these fixed components exact. Then σ*(M)/M = 149504/149221 = (2^11·73)/(37²·109). Since 73 does not divide M, exactly one component x of M satisfies 73 | x+1, with v₇₃(x+1)=1. Its base differs from 37 and 109. Indeed 37 is the inverse of 2 modulo 73 and 2 has odd order 9. Also 109 ≡ −37 modulo 73 and its exponent is a multiple of four by the earlier certificate.

## Reproduction

With Python 3.12 and SymPy 1.14.0 in the research directory:

```sh
python dyadic18.py --workers 4
```

The verified run completed 334 fixed prefixes and 40,434 dyadic nodes, in addition to the component-ceiling calculation. This is a computer-assisted exclusion. The 73 family and the general finiteness question remain open in this certificate.
