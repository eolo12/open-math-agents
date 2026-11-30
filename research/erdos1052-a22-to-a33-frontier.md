# Ordered prime-power restrictions at nine additional exact 2-adic exponents

For a unitary perfect number N with a = v2(N), let the full odd
prime-power components be ordered by increasing numerical value.
The following computation gives necessary prefixes at nine additional
values of a. None of the listed surviving prefixes is claimed to have
a completion.

| a | Remaining ordered prefixes | Excluded leaf families | Visited prefixes |
|---:|---|---:|---:|
|22|3,5,7 or 3,7,11|51|21,977|
|23|5,7,11,13,17 followed by 19 or 23|91|23,022|
|24|3 or 5|16|1,910|
|25|3 or 5|16|2,120|
|26|3|18|167,660|
|27|5,7,11,13,17 followed by 19, 23 or 29|100|67,013|
|29|3 or 5|18|10,961|
|30|3,7 followed by 11 or 13|55|9,179|
|33|5,7 followed by 11 or 13|60|92,567|

In particular, a hypothetical unitary perfect number with exact
a = 23 must satisfy v3(N) >= 5. For a = 27 it must satisfy v3(N) >= 8.
Indeed, v3(2^a+1) is respectively 1 and 4, and the forced full
components 5, 11 and 17 contribute respectively 1, 1 and 2 additional
units to the numerator's valuation at 3.

## Coverage and reproduction

The verifier generalizes the [exact-20 frontier partition](erdos1052-exact-a20-frontier.md).
At a deficient prefix let n be the product of its full components
including 2^a, s the product of their successors, and k the number
of unspent factors of two in the numerator. A smallest remaining
component q obeys q <= floor(2nk/(2n-s)). Each child uses a new
prime base and passes the necessary divisibility check that the
uncanceled numerator is coprime to the current product.

The partition recursively generates every such child at every
proper ancestor of the proposed frontier. Strict deficiency at
each splitting node is checked. Every leaf outside the displayed
frontiers is passed to the inherited exact search, which must
return an empty answer set. The search has no imposed upper limit
on N and no timeout. The final run checked 425 excluded leaf
families and visited 396,409 prefixes.

```sh
python verify_a22_to_a33_frontier.py --workers 4
```

The exact a=20 family remains partially unresolved as described in
[the preceding certificate](erdos1052-a20-67.md). These additional
restrictions do not settle any of the nine whole exponents and do
not prove the global classification.
