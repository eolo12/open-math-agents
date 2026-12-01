# Core c = 25: why the open leaf R1.H2.R1.H1.R1.H2.R1.H1.R1.H2 resists Graham weights

The open step R1.H2.R1.H1.R1.H2.R1.H1.R1.H2 asks for a bound on a = v2(n) for the unitary perfect
numbers n whose only repeated odd prime is 5, with 5^2 ∥ n, a ≡ 2 (mod 4), a ≥ 43, and every odd
prime factor of a at least 971. Its sibling H1 (a odd) is proved with `master_gen` and the weights
4/3 at 3, 16/13 on 7 ← 13, the chain 19 ← 37 ← 73, the chain 31 ← 61, and 127. That bound is
1.9205 against the threshold 2 · 25/26 = 1.9231.

Notation: P is the set of simple odd primes, and (E) is (2^a+1) · 26 · ∏(p+1) = 2^(a+1) · 25 · ∏ p.

## Facts specific to a ≡ 2 (mod 4)

* Write a = 2t with t odd. Every prime of 2^a + 1 other than 5 has multiplicative order 4d for
  some d | t with d > 1. So it is ≡ 1 (mod 4·971) and at least 3885. No prime below 3885 other
  than 5 divides 2^a + 1. In particular 3 ∤ 2^a + 1.
* v5(2^a + 1) = 1, because 5 ∤ t. Exactly one p ∈ P has 5 ∥ p + 1, so there is at most one
  leaf with q + 1 = 2^k · 5.
* (2^a + 1)/5 ≡ 5 (mod 8). So some prime Q ≡ 5 (mod 8), Q ≥ 3885, divides 2^a + 1.
* At most one p ∈ P is ≡ 2 (mod 3), and it is the source of 3. Every p ∈ P with p ≡ 1 (mod 3)
  and v2(p + 1) even has that prime or 5 in the odd part of p + 1.

## Weights (research/upn_c25_weights.py)

The script computes upper weights β by maximising over kept parents below a cutoff. The leaf
weights are 3: 1.4905, 7 ← 13: 1.2309, best 5-leaf (19): 1.0971, 31: 1.0516, 127: 1.0086.

* **3 ∉ P.** The product of the other leaves is 1.4325 < 1.9231, so `master_gen` gives a
  contradiction. The case closes.
* **3 ∈ P with source x.** Here x is the unique prime of P that is ≡ 2 (mod 3). The case closes
  whenever (4/3)·β(x)·(other leaves) < 1.9231. That holds when x + 1 uses the 5 slot, as for
  x = 29 or 59, and whenever β(x) < 1.0069.
* **The obstruction is the chain 3 ← 11 ← 43.** No prime of P other than 11 can be the source
  of 11, because 11 ∤ 2^a + 1 in this class. 43 ∤ 2^a + 1 either, so 43 needs a parent of its
  own. Even when that parent is arbitrarily large, β(3) ≥ (4/3)(12/11)(44/43) = 1.4884. Together
  with 7 ← 13 (16/13) this already gives 1.8319, so 31, 127 and the 5-leaf together must stay
  below 1.0498. Their weights allow up to 1.16.

Closing this leaf with weights therefore needs extra structure that excludes 31 ∈ P, or the
19-leaf, in the presence of 3 ← 11 ← 43. Examples are a second ledger (mod 7, mod 31) or the
prime Q ≡ 5 (mod 8) of 2^a + 1 and its forced chain. I found no such argument. The numbers above
show how far each case is from the threshold.

## Forced closure

For any core c, S is exactly the closure of the odd primes of (2^a + 1) · σ*(c) under
x ↦ odd primes of x + 1, without expanding primes of c. Each prime of S divides exactly one
factor of the left side, and every chain of sources rises to 2^a + 1 or σ*(c). For c = 25 and
5 ≤ a < 70, computing this closure shows that every a fails, mostly through v3 ≥ 2.

## Two-sided branch and bound (research/upn_c25_branch_bound.py)

The script decides membership in P for the odd primes below T in increasing order. A prime
enters P only if every odd prime of p + 1 is already in P and still lacks a source, or is the
single free 5. It keeps two bounds:

* lower: ∏ (1 + 1/p) over the primes decided in P;
* upper: lower × B(max(T, 2y − 1)) for each y in P that still lacks a source, × B(T) if the 5
  slot is free, × the Mersenne primes from T on.

A branch is closed when lower > 25/13 or upper < 25/13 (1 − 10^-12). The script uses floats and
is exploratory, not a proof. Results for one free factor 5:

| T | nodes | open configurations |
|---:|---:|---:|
| 1000 | 5941 | 43 |
| 10000 | 34739 | 25 |
| 100000 | 384913 | 38 |

Every open configuration at T = 10^5 contains 3, 7, 13, 31 and 61. Its part below 400 is one of:

* 3, 7, 13, 19, 31, 37, 47, 61, 127 (source of 3: 47)
* 3, 7, 11, 13, 31, 43, 61 (3 ← 11 ← 43)
* 3, 7, 13, 19, 23, 31, 61, 127, 151 (3 ← 23, 19 ← 151)
* 3, 7, 13, 19, 23, 31, 61, 127, 367 (3 ← 23 ← 367)

In each, the small part already reaches 1.9219 to 1.9229 against 25/13 = 1.92308. The large
primes can fine-tune the product, so the count of open cases does not go to zero as T grows.
To close them, a sound version of the bounds is not enough: the search also needs an
exactness argument, such as the 2-adic sum Σ v2(p + 1) = a, ledgers modulo 7 or 31, or the
forced chain of a prime Q ≡ 5 (mod 8) of 2^a + 1.
A parity check modulo 3 gives only r_x · (−1)^(v2(x+1) + |P|) = 1, where x is the source of 3 and
r_x is the residue of (x + 1)/(3 · 2^v2(x+1)). That fixes the parity of |P| and is no contradiction.

## The three exactness candidates (checked by hand)

1. **The 2-adic sum adds nothing.** Every prime of P has exactly one source: 2^a + 1 for the
   roots R (the primes of (2^a + 1)/5), 26 for 13, and q + 1 for every other prime, with q in P.
   Each q in P satisfies q + 1 = 2^(w_q) ∏(children), times 5 for the single 5-holder. Taking
   log2 and summing over P gives
   Σ log2(1 + 1/q) + log2((2^a + 1)/5) + log2 13 = Σ w_q + log2 5.
   With Σ w_q = a, this is exactly the abundance equation ∏(1 + 1/q) = (25/13) 2^a/(2^a + 1).
   The 2-adic sum is therefore equivalent to the size equation, and it cannot close the four
   structures.
2. **The ledgers for 3, 7, 13, 31 and 61 constrain only the large primes.** No large p in P is
   ≡ 2 (mod 3), ≡ −1 (mod 7, 13 or 31), or has 61 | p + 1 (unless it is the source of 61). At
   most one or two large p have v2(p + 1) even, each using the 5 slot or the unique p ≡ 2 (mod 3).
   These conditions remove large primes but never force a contradiction, because the large primes
   are not enumerated: only their total weight, about 1 + 6·10^-4, is fixed.
3. **The prime Q ≡ 5 (mod 8) of 2^a + 1.** Q + 1 = 2m with m ≡ 3 (mod 4), so Q has a child
   r ≡ 3 (mod 4) in P. In every structure some small prime ≡ 3 (mod 4) still waits for a source:
   127 or 47 in the first, 43 in the second, 127 in the third and fourth. Q can be that source,
   so no contradiction follows.

Conclusion: closing the leaf needs a global argument on the primes of 2^a + 1, for example a
lower bound on ∏(1 + 1/r) over their forced descendants that is incompatible with the remaining
weight 1 + 6·10^-4. None of the local tools tried here gives one.

## New: the Aurifeuillian kill (reduction R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1)

For t odd and s = (t + 1)/2:

  2^(2t) + 1 = (2^t + 2^s + 1)(2^t + 1 − 2^s).

Modulo 15, the factor prime to 5 is ≡ 2 (mod 3) exactly when t ≡ 5 or 7 (mod 8). In that case
2^(2t) + 1 has a prime factor r ≡ 2 (mod 3), r ≠ 5. Its multiplicative order is 4t' for some
t' | t with t' > 1, so r ≥ 3885 in the leaf. Apply this to any prime d | a/2 with d ≡ 5 or 7
(mod 8), using 2^(2d) + 1 | 2^a + 1. Then 3 ∈ P, and its only source is r ≥ 3885. With the
weight (4/3)(3886/3884) at 3, the Graham bound of the odd case becomes

  (1 + 2^-43)(26/25)(800/729)·β3·(16/13)(256/243)(1280/1269)(2048/2047) ≈ 1.9922 < 2.

So no solution exists when a/2 has a prime factor ≡ 5 or 7 (mod 8). Only the classes where every
prime of a/2 is ≡ 1 or 3 (mod 8) remain. In those classes, the same bound shows that 3 ∈ P (without
3 the product is 1.4934) and that the source of 3 is a prime x < 451 with x ≡ 2 (mod 3).

## Limits of the Aurifeuillian argument and the next lever (1 Dec 2026)

* **Mod 3 is exhausted.** `research/upn_aurifeuille_primitive_mod3.py` computes the primitive parts
  of both Aurifeuillian halves of Φ_{4e}(2), for every e built from two or three primes ≡ 1 or 3
  (mod 8) below 60. With the 5 removed, every one is ≡ 1 (mod 3). Once every odd prime of a is
  ≡ 1 or 3 (mod 8), no cyclotomic or Aurifeuillian factor of 2^a + 1 forces a prime ≡ 2 (mod 3).
  The other ledgers forbid only the class −1 (mod ℓ) for ℓ = 5, 7, 13, ... Together with r ≡ 1
  (mod 4) these classes generate the whole group of allowed residues, so no character argument
  remains.
* **Graham's m ≡ 2 (mod 4) proof as a template for the cores z^e.** For a core z^e with
  z ∉ {3, 5} and a ≡ 2 (mod 4), the ledgers are those of Graham's case 3: 5 ∈ P, 3 ∈ P with source
  5, no p ≡ 2 (mod 3) other than 5, and no p ≡ 4 (mod 5). The equation differs from Graham's only
  by the factor (1 + z^e)/z^e ≈ 1 and by the extra leaves q = 2^k z^j − 1. Graham's three weight
  bounds for this case (`case3_ii`, `case3_iii`, `case3_iv` in `reductions/...R2.H2.R1.lean`) are
  1.9866, 1.9900 and 1.9961 against 2, leaving margins of 0.67 %, 0.50 % and 0.19 %. Porting them
  with `master_gen` (N = {z}) would close every a ≡ 2 (mod 4) for the cores whose z-leaves weigh
  less than the margin, roughly z beyond 10^3. The sub-arguments that exclude 31 and 127 in cases
  iii and iv must be checked again, because z can also be a source. For z = 11 the z-leaf
  43 = 4·11 − 1 already weighs about 1.025, so this route does not close the 11^e leaves.

## The global property (★) is false (test in research/upn_star_mod3_test.py)

(★): for odd t, (4^t + 1)/5 has a prime factor ≡ 2 (mod 3).

(★) for t = a/2 large would close the residual classes of the cores 25, 11^e and z^e by the
argument already proved in Lean. The Aurifeuillian argument proves (★) when t has a prime
≡ 5 or 7 (mod 8). The test covers odd t < 140 whose primes are all ≡ 1 or 3 (mod 8).
(★) fails, with every prime factor ≡ 1 (mod 3), for t = 3, 9, 11, 19, 27, 33, 57, 81, 89, 99.
Example: t = 11, (4^11 + 1)/5 = 397 · 2113. Factoring timed out for t = 113 and 137.

So no argument modulo 3, local or global, can close those classes. Heuristically (★) fails
infinitely often, whenever the two primitive Aurifeuillian halves have few prime factors. A proof
for these classes must use the full balance of the forced closure (abundance together with
exactness), which is the core of the conjecture itself.
