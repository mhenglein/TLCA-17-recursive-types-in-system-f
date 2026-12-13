# Testing the map and the recursive call together

13 December 2026 · [issue 24](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/24) · 17-X · main c0672d7

## Route and exact target

Use the explicit syntax, types, substitution and equations in [the problem](../research/problem.md). Fix a closed finite T. A general exclusion at all such T also addresses term-closed programs with free type parameters by first substituting closed types for those parameters. Use one auxiliary constant and one additional computation

```text
d : ∀X. (X → T) → T → X
d[T] id_T w → w .
```

Here id_T is λt:T. t. The contraction requires the actual identity. We can use ordinary βη conversion to expose it. There is no mismatch rule. Treat d as a fresh free variable for typing. The contraction preserves the result type and adds an equation to the congruence. This is only an auxiliary test. No such constant is added to the proposed definition or to System F.

A sufficient answer would separate u and h u for a particular family of typed u:Y in this larger congruence. Take fresh Y, h:Y→Y and x:P(T). With [C016's hypothesis](../research/claims/C016.md) put

```text
w          = C x
g[X] j r p = h (r (d[X] j w))
u          = R[Y] g w .
```

The right side of the middle line has type Y since j:X→T, r:X→Y and d[X] j w:X. Thus abstraction gives g:G(Y). The open computation is preserved on substituting this g. It gives

```text
u = g[T] id_T (R[Y] g) x = h (R[Y] g (d[T] id_T w)) = h u .
```

This is a conditional implication. The two sides before the extra contraction are terms of ordinary System F with d free. The last equality uses the new rule. We need to show that **this equality is impossible** in some sound interpretation of the extended rules. Normalization plus unique normal forms in that extension would also suffice. Pure System F normalization alone says nothing about the extra contraction.

## First falsification tests

1. A different constant p:P(T) with the rule p[T] t → t is already unsafe. Take T = ∀A.(P(A)→A)→A and the ordinary [iterator constructor](../formal/FrontierResearch/Height/Iterator.lean) C₀. Let w = C₀ p and k = λq:P(Y). h(q[T] w). Then w[Y] k reduces to h(p[T] w [Y] k) and then to h(w[Y] k). This needs no recursor.
2. Dropping the identity argument from d also fails. Allow e:∀X.T→X and e[T] w → w. Take T = ∀A.(∀X.(X→A)→A)→A. Put w[A] k = k[T](λt:T. t[A] k) and k[X] r = h(r(e[X] w)). Then w[Y] k reduces to h(w[Y] k). Even retaining an ignored argument does not help if the contraction ignores its value. In the open context use λx:X. w for that argument. For the actual test this expression at X = T is constant, not the identity.
3. An alternative proposal assigns full function sets to arrows, two points to Y with h swapping them, and the product of all pointed instances to ∀. It breaks down before examining d. The interpretation U of ∀A.A would project onto every type by filling all other coordinates with their default points. In particular it would surject onto U → Y. Diagonalizing against any such map f gives the function x ↦ h (f x x) outside its range.
4. An ordinary unary logical relation requires id to pass X → T whenever X is a subcandidate of T. Take X = {⊥}. If C ⊥ is a different value, one cannot infer that C ⊥ passes X. In fact [C019](../research/claims/C019.md) forces this difference. Identity of the term supplied to the step does not reverse the inclusion in this test.

## Strengthen the loop before trying to prove its absence

The inhabited carrier in test 2 would already fail [C011](../research/claims/C011.md). Use the same test at

```text
M       = ∀A. (∀X.(X→A)→P(X)→A)→A
w[A] k  = k[M] (λt:M. t[A] k) x
k₀[X] r p = h(r(d[X] (λa:X. w) w)) .
```

Here x:P(M) is free, and M is false in the propositional interpretation by taking A false. With the rule d[M] j w → w for arbitrary j, the term w[Y] k₀ reduces first to h((d[M] (λa:M. w) w)[Y] k₀), then to h(w[Y] k₀). The exact recursive call and the correct predecessor alone do not protect this test.

Could a pure helper supply the missing witness? Suppose Y is fresh for a closed T, and

```text
J : ∀X.(X→Y)→P(X)→X→T .
```

Even with other free term variables, **ordinary βη** cannot give J[T] r p = id_T for particular System F expressions r:T→Y and p:P(T). For this calculation an auxiliary d may occur freely but has no reduction. Use [the unary typing lemma](../formal/FrontierResearch/Tags/Typing.lean) with tag 0 alone. Give the other free term variables bottom, give Y the total candidate, and assign all type variables tag 0. The argument T has tag 0 as well. In testing J at that tag choose total for X, regardless of the candidate of T. Every closed value passes both X→Y and P(X). Hence J[T] r p maps every closed value into the test on T.

Yet H = [o] fails T. Supply bottom at every arrow and choose the bottom-only candidate at every universal. Application to these arguments leaves H unchanged, while the final variable of a closed type has the bottom-only candidate. An identity function would return H on H. [Soundness of raw conversion](../formal/FrontierResearch/Tags/Conversion.lean) gives the contradiction.

This excludes the simplest repair, also with the recursive call and predecessor available to the helper. It does not exclude a larger context supplying an additional map with an X-dependent type, or a witness that needs contractions of d to become the identity. No normalization theorem for the guarded extension follows.

## Relevant comparisons

Checked on 13 December 2026. [Harper and Mitchell, Parametricity and variants of Girard's J operator](https://people.mpi-sws.org/~dreyer/tor/papers/harper-mitchell.pdf#page=3), preprint dated 24 March 1999, §2 pp. 3-5 and §3 pp. 6-8, review Girard's equal-type computation and exhibit loops even with the restricted operator J′ acting on endofunctions. Their equal-type contraction does not inspect a reverse map. [Abel and Coquand](https://lmcs.episciences.org/6606/pdf#page=2), LMCS 16(2), 30 June 2020, pp. 14:1-14:2, use an impredicative cast with a proof argument that is ignored once the endpoints agree. Their loop also needs no identity witness. These examples motivate the controls. Neither is a separation proof or an immediate counterexample for d.
