# The reader with j[T] at the head

13 December 2026, #67. Starting point 7b28aaf747f764570081636b1ef4eb8c744f8676.

## Route

Test the last hole of #65 against the reader and the full law.
Use two semantic probes active at disjoint tags. The continuation
uses its argument at only one type X. Choose a probe silent at X
when typing the call of j on bottom. Guard T by accepting predicates
containing the constructor at bottom or either probe. Check that
the Boolean component keeps its interpretation, then use the two
observations of the identity to test the recursive call.

## Result

The [candidate from #65](boolean-pairing-unsafe.md) recovers the
whole open reader and fails the full rule for every typed recursor.
The same failure holds for every well-typed replacement of the handler
K below. The argument does not require the replacement to preserve
reader recovery.

Use the closed types from #65.

```text
B   = ∀Z.Z→Z→Z
J X = ∀Z.(Z→X)→Z→X
Q A = ∀X.(X→A)→(A→X)→J X→B→A
H A = Q A→A
T   = ∀A.H A→A

c_K m = ΛA.λh:H A. h (ΛX.λf:X→A.λg:A→X.λj:J X.λb:B.
          f (j[T] (λu:T.u[X] K) (m b)))
```

K has type Q X→X under all the displayed binders, including u. In
the requested instance K = λq:Q X.g (h (U q)), with transport

```text
U q = ΛY.λp:Y→A.λv:A→Y.λi:J Y.λd:B.
        f (q[Y] (λy:Y.g (p y)) (λx:X.v (f x)) i d).
```

[Reader.lean](../formal/FrontierResearch/BooleanPairing/Head/Reader.lean)
inserts a term lift under u. It checks c_K : (B→T)→T and D : T→B→T
with the decoder from #65. When D supplies ΛZ.λk:Z→X.λz:Z.k z for j,
the new expression reduces to (m b)[X] K. The checked conversion
recovers m itself, using term and type β and η. Thus D (c_K m) =βη m
for fresh m. For P x y = c_K (λb:B.b[T] x y), openHead gives
D (P x y) b =βη b[T] x y and pairingHead checks both projections.
The previous closed map T→∀A.A is unchanged.

[Law.lean](../formal/FrontierResearch/BooleanPairing/Head/Law.lean)
excludes the following equation at fresh Y, s and m for any closed r
of the displayed type.

```text
r : ∀Y.(∀Z.(Z→T)→(Z→Y)→(B→Z)→Y)→T→Y
r[Y] s (c_K m) =βη s[T] id_T (r[Y] s) m
```

## Why two tests work

The earlier proof used an application headed by m. Here j is the
head, so setting m to bottom only makes the last argument of j bottom.
The new argument uses the head u inside the continuation.

1. [Probe.lean](../formal/FrontierResearch/BooleanPairing/Head/Probe.lean)
   defines two semantic values. Each responds only to the code of
   its own closed type, either ∀Z.Z or ∀Z.Z→Z. At the other type it
   returns bottom. At its own type, applying the result to bottom
   gives the ground observation. The probes are elements of the
   filter model. They need no System F inhabitants.
2. For a fixed value w, admit a predicate at T only if it contains w
   or one of the probes. Keep the exact selector predicate at B.
   Every admissible T-value fails the ground observation at both
   probe types, by testing the result at the bottom-only predicate
   and using a bottom handler. The identity preserves both signals.
   Hence a map into T preserving both signals can only have an
   admitted domain predicate at tag T if that predicate contains w.
3. [Pass.lean](../formal/FrontierResearch/BooleanPairing/Head/Pass.lean)
   verifies c_K applied to bottom under this policy for **any** w.
   For every closed choice of X there is a probe silent at X.
   The continuation maps bottom and that probe to bottom, since
   u[X] already gives bottom before K is applied. Even K containing
   additional uses of u cannot affect this step. Use the predicate
   consisting of bottom and this probe at the literal T in j[T].
   This verifies the continuation and the final argument m b.
   The remainder follows from the given interpretations of f and h.
4. Set w to the interpretation of c_K applied to bottom.
   [Policy.lean](../formal/FrontierResearch/BooleanPairing/Head/Policy.lean)
   proves that the policy accepts arbitrary type instances. Selector
   tests lost at T are recovered by enlarging their predicate by
   each of the two distinct probes separately and using Diagonal.meet.
   The finite selector repair therefore works for B, the only closed
   proper subtree of T. For a compound pattern yielding T, the
   proper subtree comparison transfers membership of w. Variable
   patterns use the assigned predicate. This permits unrestricted
   recursor typing, including impredicative applications.
5. Apply [Joins.Observation.criterion](../formal/FrontierResearch/Joins/Criterion.lean)
   with the two observations. The semantic step checks the T tag
   and both signals of the map into T. On success it calls the
   recursive argument at w and adds a tree node. The predicate
   argument above makes that call legal. At the actual identity
   the step succeeds. The open equation forces an accessible tree
   equal to its own one-node extension, contradicting noFix.

## Boundary

noRule even allows raw K in the explicitly weakened Algebra.Law and
an independent step body. noFull specializes to the typed Boolean
equation. The obstruction has no bound on K or r. It fixes the
surrounding expression, including the use of u[X] at the head of
the continuation body. It does not exclude all constructors on T or
resolve #17. The next question is whether a reader-preserving
continuation with a different head can defeat both tests.
