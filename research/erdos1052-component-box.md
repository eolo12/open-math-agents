# Erdős problem 1052: a 10^13 component-box computation

Date: 2026-11-28. Research for @eolo12.

## Result

The only unitary perfect numbers found with every prime-power component q <= 10^13 are the five known ones: 6, 60, 90, 87360, and 146361946186458562560000. The complete reduced integer system with these five solutions excluded returned **INFEASIBLE** in OR-Tools CP-SAT for B = 10^8, 10^10, and 10^12.

This is a bounded computational result, not a solution of the global finiteness conjecture. DRAT-trim independently checked SAT certificates at 10^8, 10^10, 10^12 and 10^13. At 10^12 CP-SAT, an exact arithmetic search and the certified SAT formula all exclude a sixth solution in the component box.

The [July 2026 working report](https://www.erdosproblemaday.com/report/1052) reported a component-box result up to 10^7 using all prime powers up to B. The present limit is 1,000,000 times that documented prior limit. No claim is made that a broader search could not already exist elsewhere.

## Certificate at B = 10^13

The candidate generators agreed on the closure and the factorization of every q+1. Starting from 230,568 seeds, the closure contained 525,537 prime powers. Valuation bounds left 1,782. The exact arithmetic search visited 38,863 nodes, recovered all five known solutions and generated 38,858 conditional clauses. After excluding those five solutions, CaDiCaL returned UNSAT on the augmented formula with 33,474 variables and 443,746 clauses. DRAT-trim checked the 510,891-line proof in 4.630 seconds and returned `s VERIFIED`. This verifies the SAT refutation. The arithmetic reduction and the derivation of the conditional clauses are justified below. As 10^13 is not a power of two, the exponent refinement below applies at the new bound as well.

[Permanent certificate ZIP](certificates/erdos1052-10pow13.zip) · [Verification log](https://github.com/eolo12/open-math-agents/actions/runs/46191227738/job/141122221445) · [Workflow and source revision](https://github.com/eolo12/open-math-agents/tree/8c9237cb66bd11c6bb255b0fa0daab7923da29e0). The ZIP includes the formula, proof, result and checker log. SHA-256: `2eef3a8f3ec63f2f2c08d802662bae4f3fe6d2130b58d09691ec8a09728de4aa`.

## Complete candidate compression lemma

For a unitary perfect number n, write Q for its distinct-base prime-power components. Multiplicativity gives

    product(q+1 for q in Q) = 2 product(q for q in Q).

Fix B and let C start with 2 and every p^e <= B, e >= 2. Repeatedly insert into C every prime p <= B dividing q+1 for some q in C.

Claim: if every component of n is <= B, every component lies in C.

Proof: otherwise choose the largest odd exponent-one prime p in Q outside C. By the product identity, p divides q+1 for at least one q in Q. If q is in C, closure forces p into C. Otherwise q is an odd exponent-one prime exceeding p: since q+1 is even and divisible by odd p, q+1 >= 2p, so q >= 2p-1 > p. This contradicts maximality. Every exponent >=2 component and the component 2 were already included as seeds. QED.

Thus enumeration of exponent-one primes up to B is dispensable: sieve only to sqrt(B), enumerate powers, and factor q+1 along the closure.

## Exact 0-1 model

For every q in C let x_q select that component. For each prime r appearing either as a base or as a factor of some q+1, impose

    sum_q (v_r(q+1)-v_r(q))*x_q = 1 if r=2 else 0.

At most one power per base may be chosen. Unique factorization gives equivalence with the product identity. The five known component tuples are excluded after checking their identities and distinct bases. Excluding a strict superset of a known tuple is valid too, since it would have abundance ratio > 2.

## Recorded reproducibility

[GitHub Actions run 46186133988](https://github.com/eolo12/open-math-agents/actions/runs/46186133988):

| B | Initial seed powers | Closure components | CP-SAT status | Total search seconds |
|---:|---:|---:|---|---:|
| 10^8 | 1,405 | 3,227 | INFEASIBLE | 0.51 |
| 10^10 | 10,085 | 23,262 | INFEASIBLE | 1.89 |
| 10^12 | 80,071 | 183,284 | INFEASIBLE | 21.89 |

[Source](upn_closure_search.py). Run: `python -m pip install ortools`, then `python upn_closure_search.py 1000000000000`. The code checks factorization products and deterministic 64-bit primality, and verifies the five known identities. The largest box's closure size was independently repeated locally, matching exactly.

## Consequence

The bounded classification implies that any sixth unitary perfect number has some full prime-power component greater than 10^13. At 10^12 the original CP-SAT result is corroborated by exhaustive arithmetic branching and a checked SAT certificate. The number-theoretic conclusion also relies on the candidate-generation, pruning and encoding arguments.

## Independent certificate at B = 100,000,000

The independent factorization and binary-adder encoding generated 20,929 Boolean variables and 127,229 clauses. CaDiCaL returned UNSAT and wrote a 455,790-line proof. DRAT-trim returned `s VERIFIED` in 3.874 seconds. This certifies infeasibility of the encoded formula. The candidate compression argument above connects the formula to the number-theoretic question.

[Certificate job and log](https://github.com/eolo12/open-math-agents/actions/runs/46186433056/job/141107273718)

## Refinement to components of exponent at least two

At each tested bound B (10^8, 10^10, 10^12, 10^13), any further unitary perfect number must have a full prime-power component p^e > B with e >= 2. The same conclusion holds at any integer bound B >= 4 that is not a power of two, provided the component-box classification is established there.

Indeed, suppose all components of exponent at least two are <= B and that some component exceeds B. The largest component P is then an odd prime. From the product identity P divides q+1 for another component q. Since q < P, necessarily q=P-1. The even component q is a power of two, so P=q+1 <= B+1 (including q=2). If P>B, the integers force q=B, contrary to the assumption that B is not a power of two. Hence all components are <= B, and the finite classification applies.

## Independent certificates at the two larger bounds

At B = 10^10, DRAT-trim returned `s VERIFIED` in 204.009 seconds on the unpruned formula. Both the unpruned and valuation-pruned binary-adder trillion-bound attempts timed out. [Ten-billion job](https://github.com/eolo12/open-math-agents/actions/runs/46186433056/job/141107274010) · [Original trillion-bound attempt](https://github.com/eolo12/open-math-agents/actions/runs/46186433056/job/141107273977)

To reduce the trillion-bound formula, let S initially be the full candidate closure. For a prime r let U(r) be the sum of v_r(q+1) over all q in S and let M(r) be the largest exponent of a component of base r in S (zero if absent). Write d(r)=1 for r=2 and zero otherwise.

* If q=p^e belongs to a solution contained in S, the left side of the product identity must supply e+d(p) factors of p. Thus U(p) >= e+d(p).
* For every prime r dividing q+1, the selected components can absorb at most M(r)+d(r) factors of r on the right. Thus v_r(q+1) <= M(r)+d(r).

Removing candidates that fail either test preserves every solution contained in S, including when several candidates are removed simultaneously. Induction justifies repeating the two tests to a fixed point. At B = 10^12, 28 rounds reduced 183,284 candidates to 1,346. All five known tuples survived. The program compared the two candidate generators and all factorizations before pruning.

[Filter implementation](upn_prune.py) · [Pruned binary-adder job](https://github.com/eolo12/open-math-agents/actions/runs/46188355123/job/141113249983)

The standalone unary run completed the solver step, but its DRAT checker step failed. The successful verification below uses the additional exact arithmetic cuts.

The [unary-threshold encoding](upn_unary_certificate.py) represents each sum by its successive threshold bits up to one above the largest possible demand. The final bit detects overflow. For each prime and each threshold k, the sum reaches k exactly when a selected base option demands at least k. Each of the five known tuples was checked locally against all 281,467 clauses before inserting the five exclusions. [Unary certificate job](https://github.com/eolo12/open-math-agents/actions/runs/46189542471/job/141116960029)

## Exact arithmetic search at B = 10^12

Every solution has one even component, 2^a. The search starts once for each surviving choice of a (1 through 39). At a node with selected components Q, let R be the exact product of (q+1)/q over Q. If R exceeds 2, the branch is impossible. If R equals 2, Q is a solution and each strict extension has ratio greater than 2.

Each additional odd component contributes at least one factor of 2 on the left of the product identity. At most L = a+1 − sum of v_2(q+1) over Q can therefore be added. Discard options with an already selected base, insufficient exponent for the existing incoming valuation, or an incoming contribution that already overfills a selected base. These are necessary tests for extensions of Q. Among available odd powers at most 500, take the smallest power of each distinct base in increasing order, up to L terms. Multiply R by their abundance ratios. For every remaining slot multiply by 501/500, an upper bound both for unused slots and for the ratio of any power above 500. If this upper bound is below 2, the branch is impossible. All comparisons are integer cross-products.

When an incoming prime has no selected base, every continuation must select one of its eligible powers. When a selected base still needs incoming valuation, every continuation must select a donor. If the sum of all eligible donors is already too small, the branch is impossible. The search can instead branch on a short prefix of small eligible powers when skipping that prefix would put the upper abundance bound below 2. Within each list, branching on the first selected option makes the cases disjoint. Each descent adds a component, so the tree terminates.

The complete tree visited 14,289 nodes and recovered the five listed integers. The implementation also emits each necessary branch condition as a clause, giving 14,284 conditional clauses. As a separate check, direct enumeration of all subsets of prime powers at bounds 4, 8, 12, 16 and 24 reproduced the tree results. At the trillion bound all five known assignments satisfied the augmented formula before their exclusion.

[Arithmetic search and clause generator](upn_abundance_certificate.py) · [Trillion-bound GitHub run](https://github.com/eolo12/open-math-agents/actions/runs/46190419301/job/141119689958)

After excluding the five solutions, CaDiCaL returned UNSAT for 24,416 Boolean variables and 295,756 clauses. DRAT-trim returned `s VERIFIED` in 2.021 seconds on the 240,017-line proof. This certificate checks the augmented formula. Interpreting it as a number-theoretic result relies on the validity of the arithmetic cuts, valuation filters, closure and encoding described above.

[Permanent certificate archive in this repository](certificates/erdos1052-trillion.zip) (includes the CNF, DRAT proof, solver result and checker log), SHA-256 `f9154c0c602f5ee8e92d1ff8e66e671afaacddffd587ca87ab4c36b290f382b5`. To regenerate, check out commit `10f385aa944b1af87408d921c7c7ab28df77e8e5` and follow the pinned run's workflow commands.
