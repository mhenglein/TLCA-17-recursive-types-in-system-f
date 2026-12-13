# Recover P from one open case instance

13 December 2026 · 17-AA · [issue 27](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/27) · base 9d73e5e · proof outline

## Exact target

Let O = ∀X.X, P(X) = ∀B.B→X and E = P(O)→O. E holds one type and one value by their action on a supplied p:P(O). Take closed finite System F types N,M. Write T(N) = (N→E)→O. This type is false under all assignments because E follows from evaluation at I and O is false.

Suppose three closed System F terms

```text
z : M       s : N→M       h : E→(N→E)→M→E
```

satisfy exactly these open equations by term and type βη conversion:

```text
h a f z     = a
h a f (s n) = f n .
```

Here a:E, f:N→E, n:N are distinct variables. For each such choice obtain an embedding of P(T(N)) into T(M). At M = N this is the [one-operator test](../research/problem.md). It uses only a case rule specialized to E. There is no reverse law for h and no induction premise.

## Route

For a fresh B, b:B write pack(B,b) = λp:P(O). p[B] b. Put

```text
C x t     = t z (ΛB. λb:B. x[B] b (λm:N. t (s m)))
D y[B] b f = y (h (pack(B,b)) f) .
```

Here x:P(T(N)), t:M→E, y:T(M), f:N→E. The first line receives a sequence whose initial position is z. The input x runs on the tail. The second line puts B,b in front of the sequence f. On substituting C x for y, use both equations on variables, with pack substituted for a. The head supplies B and b. The tail is λm:N. f m. Term η contracts the tail and then the argument f, followed by term η at b and type η at B. This gives the required open identity. Term and type closure must justify all shifts past the binders.

## Discriminating tests

- Give an inhabited two-position M and a single-position N that realize the assumptions. The conclusion then has two distinct types. Check a closed term at the sequence type and the false interpretation of T(N).
- At the ordinary Church type, test the standard successor λn.ΛX.λg.λx.g(n[X] g x) on two raw values. Return H constantly from one. Return H from the other exactly when g is nonempty, ignoring X,x. The two differ at empty g. The successors agree, since an empty g returns bottom anyway. Verify closedness under entailment, finite dependence, equality of the two successor functions and the contradiction with the successor equation by raw substitution.
- Compare a polymorphic case rule with the specialized h. Do not infer existence from evaluation on all numerals, or treat the conversion of a representation with its unfolding as definitional. See the [source check](../sources/stream.md).

## Limits

The conditional theorem does not construct N with the required laws at M=N. It does not construct a Mendler recursor at T(N) or any translation of the full language. It gives a different necessary obstruction for a proof by exclusion of P, and a concrete way to test a proposed solution by case analysis.
