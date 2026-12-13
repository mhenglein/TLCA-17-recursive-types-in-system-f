# Descent on the image of the constructor

13 December 2026 · session 17-W · [issue 23](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/23) · proof outline · main 919cc27

## Question

The row bound of [C017](../research/claims/C017.md) cannot be imposed at all types with unrestricted instantiation by [C018](../research/claims/C018.md). What can one say about just the proposed constructor's output? Use the open law of [C016](../research/claims/C016.md) with no restrictions on instantiation. This time use the recursive call and ignore the map to the carrier.

## Setting

Use the unary interpretation of [the tag proof](tag-test.md). Let z list arbitrary closed tag values, with z(0) = bottom. Choose any set W of their indices containing 0. At every i in W allow all candidates, namely predicates containing bottom. Free parameters receive tag 0 and arbitrary candidates. For raw values use inclusion of sets of tokens. A closed value means closed under token entailment.

Say v is one step below t when there exist a closed p, an allowed i and a closed b such that

```text
C p ⊆ t                 v ⊆ p[z(i)] b .
```

There is no condition that p or v pass their type. A value is accessible if all its immediate predecessors are accessible, inductively. Prove accessibility of all closed t passing T. This rules out infinite chains starting at any such t even if later steps use non-typed values. It would exclude a cycle at bottom in particular.

## Proof route

1. Use two fixed private tokens inside the model, independently of z, to mark a node and store its branch function. A node always has the marker. Projecting its branch field returns exactly the supplied function. All operations preserve closedness and use only finitely many observations per output token.
2. For a tree y allow a step to any subvalue of a branch at an allowed tag and arbitrary closed input if the marker is present. Smaller trees have fewer such steps, so accessibility passes to subvalues. Bottom has no marker. Accessible trees are an allowed result candidate Y at tag 0.
3. Interpret g by ignoring the tag X and the supplied map j. Given the recursive call r and p, return a node whose branch at i,b is r(p[z(i)] b). This passes the step type. In fact the total candidate for B admits every closed b, so p returns an X input and the recursive call returns an accessible tree.
4. Let F(t) = R[0] g t denote the raw application at tag 0. R typing gives accessibility of F(t) when t passes T. Soundness of the open equation applies to every closed p, yielding the exact tree F(C p). For a step from t to v, monotonicity puts the marked node below F(t) and F(v) below one of its branches. Pull accessibility back by induction. No equality of observationally equivalent terms is used.
5. Test include-only comparisons, arbitrary parameters, cycles, bottom, and the consequences for constructor iterates. Check whether a typed upper bound can actually be obtained for arbitrary T. Without that step, this is a necessary condition.

## Head test to falsify

One proposed shortcut argues that R[Y] g t cannot start with t because C does not mention g and R[Y] g (C x) must start with g. This omits the arguments supplied to t. Test a false carrier T = ∀A. (P(A) → A) → A. Write C x [A] k = k (ΛB. λb:B. x[B] b [A] k). Take R[Y] g t = t[Y] (λq:P(Y). g[T] id (λu:T. u[Y] (λa:P(Y). a[I] id)) (K t)). Both types are right. Substitution exposes g even though C contains no g. This example tests the head inference only. Its last argument K(C x) ignores the fresh type and term inputs and cannot return x on an open variable.
