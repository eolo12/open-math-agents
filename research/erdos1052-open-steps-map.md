# Map of the open steps of erdos_1052 (30 Nov 2026)

`erdos_1052` asks whether there are only finitely many unitary perfect
numbers. This is Subbarao's conjecture, open since the 1970s. The merged
reductions form a tree of 110 steps H. A step is closed when
`proofs/<step>.lean` exists, or when one of its reductions has every
step closed. The status is computed from `reductions/` and `proofs/`:

| Status | Steps |
|---|---:|
| proved | 17 |
| reduced (status follows the children) | 36 |
| **open leaves** | **61** |

The two root reductions are:

* **R1**: H1 (squarefree odd part means n is 6, 60 or 87360) is proved.
  H2 is open: v2(n) is bounded when the odd part is not squarefree.
* **R2**: H1 (the square-full part c is bounded when there are at least
  four primes of exponent one) and H2 (for each fixed c, only finitely
  many exponents a) are both open.

## Open leaves by type

| Group | Leaves | Form | Assessment |
|---|---:|---|---|
| R1, several squares p^2 \| n with p >= 128 | 21 | ∃A, v2(n) <= A on the subclass | Each is an unconditional bound on v2 for a large class. As hard as the conjecture restricted to that class. |
| R1, only 3^2 \| n, with v3 fixed (5, 7, 11, 13, 19, 764) or large | 20 | ∃A, v2(n) <= A with residue conditions on v2 | Same nature. The conditions exclude finitely many residue classes of v2 but not all large v2. |
| R1, only 5^2 \| n | 8 | as above, v5 ∈ {2, 4} or large | as above |
| R1, only 11^2 or one z^2 with z < 2100 | 4 | as above | as above |
| R2.H1.R1, gcd bounds | 2 | ∃A, gcd(c, 2^a+1) <= A or gcd(c, ∏(p+1)) <= A | Uniform bounds. No elementary route is known. |
| R2.H2, fixed square-full c | 7 | for each c, finitely many a, or a bound on S | Mixed: one is elementary (below). The others ask for bounds that depend on c. |

## An elementary leaf

**R2.H2.R2.H1.R1.H2** (∀ c a S p r, ..., p*r | 2^a+1, ¬(p ∈ S ∧ r ∈ S ∧ p ≠ r) → min p r <= c)
is true by valuations alone. Since a >= 5, the factor 1+2^a divides u.
The identity u * ∏_{q∈S}(1+q) = 2b * ∏_{q∈S} q then gives three cases:

* A prime p | 2^a+1 with p ∉ S divides 2b * ∏ S. It is odd and coprime
  to 2^a, so p | c and min p r <= p <= c.
* If p ∈ S and r ∉ S with p ≠ r, the same argument gives r | c.
* If p = r ∈ S, then p^2 | 2^a+1 | u, so v_p of the left side is at
  least 2. But v_p(2b * ∏ S) = 1, because p ∤ b and S consists of
  distinct primes. The hypotheses are inconsistent.

**Proved in Lean** (`proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H2.lean`,
kernel-checked, axioms propext, Classical.choice, Quot.sound). It does not
close its parent, because the sibling R2.H2.R2.H1.R1.H1 is still open.

## What the computations in `research/` cover

The certificates here classify unitary perfect numbers with a fixed
exact exponent of 2 (v2 = 16, 18, partly 20, and constraints at 22-33).
No open leaf asks for a fixed value of v2. Every R1 leaf asks for a
uniform bound on v2 over an infinite class. A complete classification
of v2 = 20, or of any finite set of v2 values, therefore does not
close any step by itself. These computations stay useful as evidence and
as test cases for methods (the ordered prefix search, dyadic witnesses,
the p-adic balance), but they are not progress along the tree.

## Where effort can count

1. Done: R2.H2.R2.H1.R1.H2 is proved in Lean (above).
2. Look for new reductions whose steps are true and checkable. For
   example, steps that fix the square-full part c, as for c = 9 in the
   proved R2.H2.R1.H1, can turn into finite computations for each
   explicit c.
3. The R1 leaves need a uniform argument on v2. Finite searches at
   fixed v2 cannot provide one.

## Update (1 Dec 2026): forced-prime obstruction for fixed cores

New in this branch, all checked with `tools/check.sh` (axioms propext,
Classical.choice, Quot.sound):

* `R2.H2.R2.H2.R1`: splits the shift-pair bound like `R2.H2.R2.H1.R1`.
  Its elementary half H2 is proved.
* `R2.H2.R1.H2.R1` and `R2.H2.R1.H3.R1`: split the fixed-core finiteness
  (single-prime cores c ≠ 9, and cores with at least two primes) by the
  existence of a *forced-prime certificate*. Every odd prime outside c
  dividing σ*(c) is forced into S. So is every odd prime outside c dividing
  1 + f for an f already forced. Let X = σ*(c) ∏_{forced}(1 + f). If an
  odd prime q outside c divides X at least twice (q occurs once on the
  right side), or a prime q of c divides X more than v_q(c) times, there
  is no completion at all. H1 of both reductions is proved in Lean by one
  general theorem.

`research/upn_forced_cert.py` finds and checks the certificates. Among
prime powers p^e with 3 ≤ p < 300 and p^e < 300^3, 152 of 172 cores are
certified. The survivors are 3^2 (proved separately), 3^3, 3^4, 3^5,
3^7, 3^11, 3^13, 5^2, 5^4 (Wall's number), 7^3, 7^4, 11^2, 11^4, 13^3,
31^2, 139^2, 179^2, 181^2, 199^2 and 271^2. Among all odd powerful
cores c < 10^6, 639 of 766 are certified. The open steps H2 now ask
only about cores without a certificate.

## Update (1 Dec 2026): Aurifeuillian kill for the core 5^2

`R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1` splits the open leaf (only repeated odd prime 5, 5^2 ∥ n,
a ≡ 2 (mod 4), odd primes of a at least 971) by the residues mod 8 of the odd primes of a. Its
H1 is proved in Lean (`tools/check.sh`: kernel accepted, axioms propext, Classical.choice,
Quot.sound): if some odd prime d | a is ≡ 5 or 7 (mod 8), there is no solution. The proof uses
the Aurifeuillian factorisation 2^(2d) + 1 = (2^d + 2^s + 1)(2^d + 1 − 2^s), s = (d + 1)/2. A
factor is ≡ 2 (mod 3) and prime to 5, so 3 gets a source r ≥ 4d + 1. Graham's weights from the
proved odd case then give a bound below 2. The remaining H2 asks only about a whose odd primes are
all ≡ 1 or 3 (mod 8). See `research/erdos1052-c25-frontier.md`.

## Update (1 Dec 2026): Aurifeuillian kill for the core 11^e

`R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1` and `...H2.R1.H2.R1` split the two open 11^e leaves
(a ≡ 2 (mod 4)) by the residues mod 8 of the odd primes of a. Both H1 are proved in Lean: when
some odd prime d | a is ≡ 5 or 7 (mod 8), there is no solution. The argument is short and needs
no weights. Since a ≡ 2 (mod 4), 5 ∈ P and 3 | 5 + 1. The Aurifeuillian factor of 2^(2d) + 1 that
is prime to 5 is ≡ 2 (mod 3), so it gives a second simple prime r ≥ 4d + 1 with 3 | r + 1. Then
9 divides ∏(p + 1) but not 2^(a+1) 11^e ∏ p. The same argument applies to any core prime to 3 and
5, as long as the Aurifeuillian prime is not a prime of the core.

## Update (1 Dec 2026): Aurifeuillian kill for the general cores z^e

`R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1` and `...H4.R1.H2.R1` carve the Aurifeuillian class C
out of the two open z^e leaves. C is: a ≡ 2 (mod 4) and some prime d | a with d ≡ 5 or 7 (mod 8)
and z ∤ 2^(2d) + 1. Both H1 are proved in Lean with the same argument as for 11^e: 5 and the
Aurifeuillian prime r ≠ z are both simple primes with 3 | p + 1. The excluded d are few: z | 2^(2d) + 1
forces 4d | z − 1.
