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
