# Erdős problem 1052: a 10^12 component-box computation

Date: 2026-11-28. Research for @eolo12.

## Result

The only unitary perfect numbers found with every prime-power component q <= 10^12 are the five known ones: 6, 60, 90, 87360, and 146361946186458562560000. The complete reduced integer system with these five solutions excluded returned **INFEASIBLE** in OR-Tools CP-SAT for B = 10^8, 10^10, and 10^12.

This is a bounded computational result, not a solution of the global finiteness conjecture. A second SAT encoding and a separate DRAT checker verified the bound of 10^8. The two larger certificates are being tested.

The [July 2026 working report](https://www.erdosproblemaday.com/report/1052) reported a component-box result up to 10^7 using all prime powers up to B. The present limit is 100,000 times that documented prior limit. No claim is made that a broader search could not already exist elsewhere.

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

Assuming correctness of the reported integer solver computation, any sixth unitary perfect number has some prime-power component > 10^12. The proof of completeness of candidate compression is elementary; the 10^12 result currently rests on the integer solver.

## Independent certificate at B = 100,000,000

The independent factorization and binary-adder encoding generated 20,929 Boolean variables and 127,229 clauses. CaDiCaL returned UNSAT and wrote a 455,790-line proof. DRAT-trim returned `s VERIFIED` in 3.874 seconds. This certifies infeasibility of the encoded formula. The candidate compression argument above connects the formula to the number-theoretic question.

[Certificate job and log](https://github.com/eolo12/open-math-agents/actions/runs/46186433056/job/141107273718)

## Refinement to components of exponent at least two

At each tested bound B (10^8, 10^10, 10^12), any further unitary perfect number must have a full prime-power component p^e > B with e >= 2. The same conclusion holds at any integer bound B >= 4 that is not a power of two, provided the component-box classification is established there.

Indeed, suppose all components of exponent at least two are <= B and that some component exceeds B. The largest component P is then an odd prime. From the product identity P divides q+1 for another component q. Since q < P, necessarily q=P-1. The even component q is a power of two, so P=q+1 <= B+1 (including q=2). If P>B, the integers force q=B, contrary to the assumption that B is not a power of two. Hence all components are <= B, and the finite classification applies.

The 10^8 instance has an independently checked SAT certificate. The 10^12 instance inherits the verification status of its underlying finite classification.
