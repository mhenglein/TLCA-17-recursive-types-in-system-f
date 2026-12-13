# Review of the open case assumption and its consequence

13 December 2026 · [issue 27](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/27) · [formal revision 4f8129a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4f8129a56189b786654955d115129e0ec6110f2f)

## Mathematical reader

A fresh reader first read the [original problem](https://tlca.di.unito.it/opltlca/problem17.pdf) and then only the [manuscript](../paper/one-test.tex), including Sections 1, 4, 8, 21 and 22. The reader recovered the open test, the conditional embedding between two types, the example with different positions, the injection and separation conditions and the failure of the usual successor. No mathematical counterexample reported.

The reader requested an explicit distinction between term and type parameters in Theorem 2, the truth of the premise at n=0 in Section 8 and an explicit qualification that H and v in Section 22 are semantic values. The revision addresses all three. The paper starts with the open problem and identifies the construction as conditional. The difference between M and N is essential to the example.

## Definitions and source reader

A separate reviewer checked Problem 17, [the Scott sources](../sources/stream.md), the Mendler rule, the [proof outline](../notes/stream.md), the six [Lean modules](../formal/FrontierResearch/Stream) and the [five exports](../formal/FrontierResearch.lean). The reviewer found no shift, arity or η error and confirmed the specialization to one result type. Falsity of the carrier is compatible with a retraction. It does not prove one.

The reader initially objected that the case equations were separate from the source recursor. The [additional derivation](../sources/stream.md) uses the 1987 rule at the natural-number operator G. It uses the map back to the carrier and ignores the recursive call. The reviewer checked the derivation and accepted this conditional link. At the reader's request it now binds a and f explicitly, requires open computation and specifies D(C b) = b in the alternative retraction route. The paper marks the specialization as an ordinary argument. The Lean proof starts with [Case](../formal/FrontierResearch/Stream/Case.lean) and derives the open embedding for P. It supplies no full translation.

## Scope

The mathematical reader reviewed manuscript SHA-256 `767d726a0e99b1330a1d116786f37cda593efaade0c3895ad69ddbfe7e414b52`. The integrator checked the revisions and rendered pages at `f8f34e955bfcabee7bc045d1d5a4670dc34ae94422c2000216c33631d3a509d4`. The formal revision did not change. See [verification](../results/stream.md). The two reviews are local. Neither verifies the precise clauses of the 1999 interpretation, establishes existence at M=N or certifies priority.
