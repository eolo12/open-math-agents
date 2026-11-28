# Prefix-split experiment — verified partial result

On 2026-11-28, [GitHub Actions run 46175380666](https://github.com/eolo12/open-math-agents/actions/runs/46175380666) tested the next possible exact values for r_4(143), r_5(117), r_6(148).

The check for k=6, case 0 (pivot x_2=0), returned UNSAT via unit propagation and its DRAT certificate was accepted by the independent checker ([job log](https://github.com/eolo12/open-math-agents/actions/runs/46175380666/job/141072753909)). The remaining five cases returned UNKNOWN at the time limit. No new exact sequence value is claimed.

## Short direct mathematical proof of the excluded case

Assume that A ⊆ {1,...,148} is a 96-element set with no nonconstant six-term arithmetic progression. By reflection we may assume that 2 is in A whenever 147 is in A.

If 2 is absent, then 147 is absent too. The internal interval {3,...,146} is an affine translate of an interval of length 144. The published OEIS value r_6(144)=93 bounds its contribution by 93. At most two more elements (1 and 148) can be present, so |A| ≤ 95, a contradiction.

Consequently, every hypothetical 96-element extremal candidate, after a possible reflection, contains 2. Both endpoints must be present as well because r_6(147)=95.

Source of exact previously tabulated bounds: [OEIS A003005 b-file](https://oeis.org/A003005/b003005.txt).

The remaining case is investigated via a new integer-cardinality model using all admissible arithmetic strides rather than independent auxiliary SAT counter circuits.
