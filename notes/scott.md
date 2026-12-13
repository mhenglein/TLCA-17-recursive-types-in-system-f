# Testing the full Scott argument

13 December 2026 · 17-AE · [issue 31](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/31) · A031 · main dcd16bb37f12fad360ec468574bec9f0baaec5c7 · codex/tlca-17-scott

## Exact question and quantifiers

Use the [positive constructor](../sources/stream.md) G(X) = ∀A.A→(X→A)→A. Consider any closed N, any closed c:G(N)→N and r:∀Y.(∀X.(X→N)→(X→Y)→G(X)→Y)→N→Y. Require the [1987 open computation](../sources/mendler.md) only at Y=G(N) and the following closed step, with x:G(N) a variable. This is a different specialization from the direct E calculation. Applications to types remain unrestricted.

```text
g = ΛX.λj:X→N.λu:X→G(N).λp:G(X).ΛA.λa:A.λf:N→A.p[A] a (λw:X.f(j w))
d = r[G(N)] g
d (c x) =βη g[N] id_N d x
```

## Route before coding

1. Check the de Bruijn shifts in both binders of g. In the last term context w is at 0, f at 1, a at 2, p at 3, u at 4, j at 5. Open computation first gives the right side, then β applies id, then η for the branch and both term arguments and for A returns x. This gives an embedding G(N) into N for every such rule. Preserve the open input.
2. Let b be the ordinary Scott zero argument of type G(N) and l:N→G(N) the successor argument. They return a and f n at A,a,f. For z = c b and s = λn.c(l n) get d z = b and d (s n) = l n by substitution. At E = P(O)→O take h a f t = d t [E] a f. Prove the two conversions on variables using [Case](../formal/FrontierResearch/Stream/Case.lean), now carrying the original rule into C021-C024. A contradiction for arbitrary N here would be sufficient. No converse is needed.
3. Use N itself as result. Put p = λt.d t [N] z id. Then p(s n) = n and p z = z. The composite s(p t) cannot return t. Otherwise s z = z, violating separation at zero. Check that s reflects every binary typing test on raw inputs by applying p and using the open equation. This extra conclusion would not follow just by using E as the result in that proof.
4. Check the inhabited argument N = I, using the actual zero and successor between distinct position types of C021. Also test the map q x = x[G(N)] b l. It fixes b and l n even when n is a variable. An open x can return bottom at the default tag used by G(N) but be nonempty elsewhere. Thus q x is not βη x on a variable. This checks why the stronger interface matters.
5. Seek a general obstruction using the full G input and typed predecessor. Compare independent attacks using the model and reduction. Preserve the distinction between necessary conditions and impossibility for arbitrary closed N. For any viable result require independent reconstruction, source review, exact Lean audits, fresh checkout, kernel replay, paper inspection, link checks and remote verification.

## Scope

No new constant, equation, equality of all closed numerals with a chosen representation, or rule from parametricity is available. The operator has its one occurrence of X under two arrow domains. The program need not preserve a reverse equation. This is a necessary consequence under the working interpretation and does not replace the original question.

## Formal outcome

All four proposed implications and controls check in Lean. The exported [theorems](../formal/FrontierResearch.lean) separate the computation at G(N), the retraction it yields, the resulting case rule and proper self-retraction, and the combined carrier exclusions. The semantic [reflection statement](../formal/FrontierResearch/Scott/Predecessor.lean) compares inputs in every binary policy of the specified model. Their membership in N is not assumed. Raw conversion is used to apply p after s, and the typing theorem for p carries a passing comparison into another passing comparison. Forward preservation uses the typing of s.

The [control](../formal/FrontierResearch/Scott/Control.lean) takes the raw identity as x. Applying it to the tag of G(N) gives bottom. Both further applications stay bottom. The raw identity itself returns the greatest value on that value, so it differs. This is a test of an open conversion. It does not require a typed term at G(N) realizing that counterexample.

There is still no proof that every possible N fails the test. The existing exclusions use the two case equations at E and additional conditions on N. The new predecessor respects all binary tests, but that fact alone does not bound their number.

## Reverse retraction

The TLCA 21 route also applies directly. Since z:N is available, the map l:N→G(N) has a left inverse x ↦ x[N] z id. This gives mutual retractions even though we never assume c(d t) = t. The two embeddings can have completely different maps. The implication from mutual retractions to the existence of some isomorphism is a separate conjecture. The conditional implication from an open split at G to a proper self-retraction needs no such conjecture.
