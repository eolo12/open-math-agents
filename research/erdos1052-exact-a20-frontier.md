# Seven ordered prefixes at exact 2-adic exponent 20

If a unitary perfect number has exact 2-adic exponent 20, its full odd prime powers, in increasing numerical order, must start with one of these seven prefixes.

| Initial components | Next full component |
| --- | --- |
| 3, 5, 7 | 13 |
| 3, 5, 7, 19 | 37, 43, 61 or 67 |
| 3, 7, 11, 13, 19, 25 | 61 or 67 |

In particular the exact valuations at 3 and 7 are both one, and the valuation at 5 is one or two. Also 17 and 61681 both divide the odd part because their product is 2^20+1 and they are distinct odd primes. The exponent of 17 must be even: for an odd exponent j, 17^j+1 would contribute a factor 9 to the numerator, whereas 2N has only one factor 3. These are necessary conditions. Existence in each of the seven prefixes is unresolved by this certificate.

## Coverage

For a prefix let n be the product including 2^20 and let s be the product of one plus each full component, including the even one. The full identity is σ*(N)=2N. A deficient prefix has gap 2n−s>0. The number of further odd components is at most k=21−v₂(s) since each contributes at least one factor of two to the numerator. If q is the smallest further component, the reciprocal of the remaining abundance ratio is at least (q/(q+1))^k ≥ 1−k/(q+1). Since that reciprocal must equal s/(2n), the program may safely use q ≤ floor(2nk/(2n−s)). A complete prefix itself would have zero gap, and the verifier checks strict deficiency at every splitting node.

Every child is a full prime power, coprime to n and larger than the preceding odd component. On appending q, the unpaid part of s(q+1) after cancellation against 2nq must be coprime to nq, because all future components are coprime to nq. These conditions generate all necessary children. The verifier recursively splits every ancestor of the seven displayed prefixes. For every other child it runs the inherited exact ordered search in [verify_a18.py](verify_a18.py) from the next odd integer. A returned solution or failure of arithmetic certification prevents successful completion. No upper limit on N is supplied.

## Reproduce

From the research directory with Python 3.12 and SymPy 1.14.0:

```sh
python verify_a20_prefixes.py
```

The exhaustive sibling searches excluded 145 families in 1,716,314 visited prefixes. A separate invocation of the inherited component-ceiling verifier in the same script visited 3,088 prefixes and certified that every odd component at exact exponent 20 is smaller than 2^65536. The sibling exclusions do not rely on this ceiling. The [exact-18 certificate](erdos1052-exact-a18.md) describes the earlier classification. The present result concerns exact exponent 20 only.
