# No unitary perfect number has exact 2-adic exponent 16

The following reproducible computer-assisted exclusion applies to every odd positive integer m. The integer 65536m cannot satisfy σ*(65536m) = 131072m. Together with the [earlier exact-exponent searches](erdos1052-fixed-v2.md), this implies that any unitary perfect number other than 6, 60, 90 and 87360 is divisible by 262144. The known fifth example has exact 2-adic exponent 18. Uniqueness at exponent 18 and the general finiteness question remain open in this computation.

## A size bound proved by the search

Order the odd components (full prime powers) increasingly. Let N be a prefix product including the even component, S its unitary divisor sum, and k = a+1−v₂(S), where a = 16. Every future component uses at least one unit of k. If a completion with additional components exists, Δ = 2N−S is positive. For the smallest remaining component x, the reciprocal of the remaining product of abundance ratios is at least (1−1/(x+1))^k ≥ 1−k/(x+1). Therefore x ≤ 2Nk/Δ.

At this prefix let g be the odd part of gcd(S,2N). After any extension, g still divides the gap. With at most j units left after charging at least one per step, a positive gap is divisible by g times 2^(a+1−j). If U bounds the next component and M bounds the current product, replace M by MU and decrement j. An upper bound for the following component is then Mj/(g times 2^(a−j)), rounded down. Taking the maximum with the preceding U preserves the bound for shorter completions. Iteration bounds every later component. A terminal equality is harmless when every selected component is already smaller than the cutoff.

The verifier uses this bound for an entire interval of next components [u,v] as well. For Δu>S the next product is at most Nv, and the bound on the component after x is at most 2Nu(k−1)/(Δu−S), since x/(Δx−S) decreases for x>S/Δ. Cases with x≤S/Δ have no proper completion after x. Before enumerating x the program checks that x itself is below the cutoff, or stops as inconclusive. The remaining prime divisibility and abundance bounds follow from S dividing twice the completed product.

Starting with (N,S,k) = (65536,65537,17), the ceiling verifier returns after 85,228 prefixes for the cutoff 2^2048. Thus every full odd prime-power component of a solution in this branch would be strictly below 2^2048. This cutoff is an output certified by the bounding argument, not an assumption about the search range.

## Covering the finite exponent set

The prime P = 65537 divides the numerator of the even component and hence the completed number. Since P > 2^16, its exponent e is between 1 and 127. For each d in {1,2,8,44,48,60,64,84,96,100} the [reserved-component search](erdos1052-reserved-a16.md) excludes e equal to d times any odd positive integer. All seeds in the code are checked by integer division.

For the remaining e the verifier fixes the full component P^e. It reserves a second prime r dividing P^e+1 and permits every positive exponent h for that prime which could satisfy the ceiling. In each row the tested steps are powers of two; a step d covers all h whose exact 2-part is d.

| e | Forced prime r | Steps d |
|---|---:|---|
| 4, 12, 20, 28, 36, 52, 68, 76, 92, 108, 116, 124 | 542584411746660593 | 1, 2, 4, 8, 16, 32 |
| 16, 80, 112 | 58689313 | 1, 2, 4, 8, 16, 32, 64 |
| 32 | 194843724289 | 1, 2, 4, 8, 16, 32 |

For instance P^4+1 = 34 times 542584411746660593. The same prime is forced whenever e/4 is odd. The script generates the coverage from inequalities on integer powers, independently of the table.

## Running the reserved search with fixed components

Start N and S with the specified fixed components, charge their exact 2-adic costs and reserve one unit for r^h (all the reserved primes are 1 modulo 4). Each remaining ordinary component is visited in increasing order, excluding the fixed and reserved bases. The index of the reserved component in that order is unrestricted. All abundance inequalities use the full S. Divisibility tests may use a checked divisor of the fixed numerator and a checked divisor of r^d+1, which divides r^h+1.

The unused parts of these two numerators also divide 2 times the completed number. For a lower bound on additional required prime bases, discard their factors up to 10000 and strip all primes in common with N, r or an already demanded base. A residual greater than one needs another component above 10000. A composite residual which is not a perfect power needs at least two such components. A primality test returning true is used here only to give the weaker bound of one. Counting these components at their minimum sizes gives an upper bound for the remaining abundance. An upper bound strictly below 2 excludes the prefix. The implementation retains the exact equality test for candidate solutions.

## Reproduction

From the research directory with Python 3.12 and SymPy 1.14.0, run the following command. The argument specifies the number of worker processes.

```sh
python verify_a16.py 4
```

The verifier first recovers 60 and 87360 in smaller cases, including 60 with one component fixed and another reserved. It also recovers Wall’s fifth example with all odd components except 109 fixed. A factorization outside the supported proof range raises an exception. Only a final line beginning with `complete` certifies that all cases returned empty. The completed run reported 109 cases and 8,419,718 reserved-search prefixes in addition to the 85,228 ceiling prefixes. This is an executable Python verification. Independent review and Lean formalization would provide additional checks.

For historical context see [Wall, The Fifth Unitary Perfect Number (1975)](https://doi.org/10.4153/CMB-1975-021-9) and [Wall, New Unitary Perfect Numbers Have at Least Nine Odd Components (1988)](https://www.fq.math.ca/Scanned/26-4/wall.pdf).
