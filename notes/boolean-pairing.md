# Boolean pairing and TLCA 5

13 December 2026. Issue #60. Base a3704a0b69d6427080c7dc19da27f867f9526294.

## Route

Specialize the open recursion equation at the Boolean reader. Check the
decoder, then substitute an open selector and test both branches. Try to
realize the two projections by Church trees. Look for a collision if they
fail. Check what the shared declaration still forces with explicit maps.
Only an exclusion for all finite carriers would settle the negative route.

## Result and scope

The open rule forces a reader retraction. Two evaluations lose information.
Even the weaker two projections force a proper self-retraction with two
different left inverses. The usual binary Church node fails for every leaf
argument type. Existence for arbitrary constructors and carriers is **open**.

Use [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf),
[Figure 3.1](../sources/mendler.md) and [the 1999 audit](../sources/icfp99.md).
As in [rows](../sources/rows.md) and [finite](../sources/finite.md), assume
a compositional interpretation preserving System F, contexts, substitution,
typing and open equations. These assumptions give a finite System F type T
as the translation of μX.Bool→X. This uses strict positivity since X is
only in the codomain. A closed source in empty context normally gives
closed T. The Lean implication allows n ambient type variables. The maps
have no free term variables. We do not formalize an entire compiler.

## From the open law

Write B = Bool = ∀A.A→A→A, F X = B→X, and

    Alg Y = ∀X.(X→T)→(X→Y)→F X→Y
    C : F T→T
    R : ∀Y.Alg Y→T→Y
    R[Y] g (C f) = g[T] id_T (R[Y] g) f

Here Y is fresh, g : Alg Y and f : F T are variables, and id_T is
(ΛA.λx:A.x)[T]. Under Y lift all ambient type indices. Under X lift T
and Y again. The context for the equation is newest first [f,g].
Substitute F T for Y, then the following term for g, keeping f free.

    step = ΛX.λup:X→T.λrec:X→F T.λh:B→X.λb:B.up (h b)
    D = R[F T] step : T→F T
    D (C f) = step[T] id_T D f = λb:B.f b = f

The result type does not depend on X. The step is term closed, so its
type abstraction satisfies freshness. The middle equality uses type and
term β, the last term η with b fresh for f. Both η rules are available.
Unlike [C002](../research/claims/C002.md), this calculation has no outer
ΛB to contract. It never assumes an η rule for Church Booleans.
[Open.fromOpen](../formal/FrontierResearch/BooleanPairing/Open.lean)
derives the specialization by congruence and β under binders.
[Reader.reader](../formal/FrontierResearch/BooleanPairing/Reader.lean)
checks the step, decoder and cancellation in the repository's raw Conv
with separate map typing. As in SystemF.lean, no typing of arbitrary
intermediate conversions is required. All theorem names here live in
F17.BooleanPairing, with file names given for navigation.

The full type also gives T→0 where 0 = ∀A.A. Use
R[0] (ΛX.λup.λrec.λh.rec (h true)), with domains X→T, X→0, B→X.
[Empty.toEmpty](../formal/FrontierResearch/BooleanPairing/Empty.lean)
uses no equation. A closed inhabitant of closed T would therefore give
one of 0, impossible by System F normalization and canonical forms.
This last metatheoretic observation is ordinary reasoning. The reader
test alone does not use it.

## Three levels of information

1. Substitution for f gives D(C m) = m for any m : B→T. In particular
   put pack x y = C (λb:B.b[T] x y). In context x,y:T and b:B,
   D(pack x y) b = b[T] x y by β. Reader.select uses indices x=1,y=0
   and any raw b, so take index 2 and append B to the context. For
   true = ΛA.λu:A.λv:A.u and false = ΛA.λu:A.λv:A.v this returns x
   and y respectively. Reader.packTyped checks the open pack.
2. Even perfect recovery of both samples cannot justify reconstructing f
   by branching. In context x:T compare u = λb:B.x and v = λb:B.b[T] x x.
   Both return x at both bits. But C u and C v must differ since applying
   D would give u = v. To separate them in raw conversion apply both to
   ΛA.λp:A.λq:A.y with y a second free variable. This probe need not type
   check. Raw congruence would equate x and y, contradicting erasure
   soundness and Pure.Model.distinct. The original inputs are typed.
   [Samples](../formal/FrontierResearch/BooleanPairing/Samples.lean)
   thus excludes any constructor whose result depends up to conversion
   only on those two values, even with a perfect pair store.
3. Suppose only a term p(x,y):T and closed projections L,H recover x,y.
   Put S z = p(z,z). Both L S and H S are identities. If S L were also
   identity then H = H S L = L, contradicting x ≠ y on p(x,y).
   [Proper](../formal/FrontierResearch/BooleanPairing/Proper.lean)
   checks this for arbitrary p, including the one supplied by toPair.
   Neither existence of a closed z nor surjectivity is assumed.

[C001](../research/claims/C001.md) gets a proper self-retraction from
P(T) = ∀B.B→T by constant introduction and evaluation. That operator
passes a fresh type argument. Our fixed domain instead gives two separate
observations. No transfer of a P-specific exclusion is assumed.
[C028](../research/claims/C028.md) allows arbitrary finite layers to
retract into one fixed iterator. Indeed B→- maps a function by postcomposition
and satisfies its functor laws by βη. Take base identity type I with
constant introduction and evaluation at true. The resulting tower has
each finite B-reader depth as a retract of one U. It supplies no map
embedding B→U into U. Each additional argument can use a different decoder.
A simple bound on arrow depth along all retractions cannot settle this.

## Attempt to build just a pair

Try T = ∀A.L(A)→(A→A→A)→A with any finite L well formed under A.
For x,y:T use

    node x y = ΛA.λl:L(A).λa:A→A→A.a (x[A] l a) (y[A] l a).

L(A)=A gives ordinary trees. L(A)=0→A also tests the empty case
(instantiate A at 0 and supply identity and first projection).
[Tree.nodeTyped and noFirst](../formal/FrontierResearch/BooleanPairing/Tree.lean)
exclude every closed first projection for this node. In that file x is
index 0. Use the tag model's bottom for y and compare bottom and
[Tower.Option.marker](../formal/FrontierResearch/Tower/Branch.lean) for x.
The marker can respond only when its third input a contains the ground
token. Then a is greatest and its application ignores the difference.
Otherwise both child values are bottom. Thus the two node values coincide
at every type tag, leaf and operation. A closed projection has the same
interpretation in both environments, whereas x differs. Tags.sound applies
to raw conversion and arbitrary model-closed values, so these need not be
definable inhabitants. The proof fixes the node, not just the carrier.

## What survives from Problem 5

[Problem 5](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/904ad2b7b4ce407d5bcdfa45cdab23a69335ced6/sources/originals/TLCA5.pdf),
[C144](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/904ad2b7b4ce407d5bcdfa45cdab23a69335ced6/research/claims/C144.md)
and [its four cases](https://github.com/mhenglein/TLCA-5-positive-recursive-types/blob/904ad2b7b4ce407d5bcdfa45cdab23a69335ced6/research/work/Q110/compact/identity.md)
keep the 24-node subject unchanged. With G=T→T the inserted program is

    F' = λg:G.λy:T.g (C (λz:B.g (g y)))
    M' = λa:G→B.(λf:G→G.f (λr:T.D r (a (f I)))) F'
    I  = λv:T.v

The shared f and identity remain. Both right-spine lengths of its
input and output are equal. The extra lambda now supplies C and the peel
applies D r, so neither forces t+1≤s on the shared declaration. The
zero-arrow case is irrelevant at G→G. There is no adjacent D(C m)
at those sites. For a concrete typing control choose T=B, C h=h true,
D x=λb:B.x. These maps even cancel on constant functions, including
the displayed constructor argument, yet fail on the identity B→B.
This control types the modified term and fails the open rule.

## Next question

Can a different p at a finite T with T→0 admit both open projections?
A positive example would still have to preserve the unsampled distinction
above to give a reader retraction. Even that would leave the arbitrary
step law and other source operators. A universal negative for these
pairs with T→0 would suffice under the stated interpretation.

[Verification commands and review](../reviews/boolean-pairing/checks.md)

## Follow-up route from 3854e58

Test all three programs together. In the raw model, iterate pairing to
generate a sequence of values distinguishable by finite projection paths.
Compare a baseline policy, under which the sequence is mutually related,
with a stronger policy, under which only equal indices are related. Try
to force a finite set of distinct rows on that baseline set. Independently
test the actual instantiations in all three programs by finite tables.
