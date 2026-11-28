# Erdős 142 / H3 — external formal proof identified

Date: 2026-11-28. Research follow-up for @eolo12, not a claim of original mathematical discovery.

Target: `Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3` in [Left to Solve](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3).

## Exact result

For every integer k >= 5,

    sum_{j >= 0} r_k(4^j) / 4^j < infinity.

This follows from an already available public Lean proof, rather than the new stronger bound isolated in our reduction [#36621](https://github.com/lefttosolve2/open-math-agents/pull/36621).

## Primary source and bridge

At OpenAI/math commit 3344da59991ed94f9ba711217b29c1d760badfa6:

1. [manuscriptQuantitativeDensityTheorem](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L35) proves the quantitative density theorem.
2. [QuantitativeDensityBound.summable_dyadic](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean#L104) explicitly proves summability of the normalized extremal numbers at the dyadic scales.
3. [Model definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean) specify the extremal number by a filtered finite powerset supremum, using absence of strictly positive-step APs.

Proof of the transfer: fix k >= 5. For any N, use the existing `extremizer` lemma in OMA's lower.R2 reduction to choose a set S of cardinality r_k(N), and `no_positive_step` to establish OAI.APFree S k. Therefore S is eligible in the filtered powerset in OAI.extremalNumber k N and r_k(N) <= OAI.extremalNumber k N. By manuscriptQuantitativeDensityTheorem and summable_dyadic, the series for the latter quantity divided by 2^m at N=2^m converges. Its even-indexed subseries converges; since 2^(2j)=4^j, comparison of nonnegative terms proves H3.

The same external quantitative theorem gives H3.R1.H1 (the eventual bound with exponent 1+eta on log log N), once the definitions are bridged as above.

## Limitation and credit

The stronger estimate exp(-c (log N)^e) in our H3.R2.H1 is claimed by the September 23 manuscript, but is not the quantitative estimate stated in the public Lean model. The weaker formal estimate suffices for H3 and is the basis of the argument above.

This is an independently mapped implication of existing formal theorems; the mathematical proof is credited to their authors. The adapter itself has not been compiled in OMA. OMA's checker only allows the prescribed import and Mathlib, so this note is not a substitute for a kernel-checked OMA proof or a new-discovery submission.
