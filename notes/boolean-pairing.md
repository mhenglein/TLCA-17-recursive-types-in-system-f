# Open pairing exists even with a map to the empty type

13 December 2026. [Issue #60](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/60).
The earlier open existence question below is now **answered positively**.
The construction uses the live specialization in [#62](finite-specialisation.md)
at 202f630ccd23d90bad70c5cc34a4f724388ec625. It changes the package so
the carrier maps to the empty type. No general answer to TLCA 17 follows.

## The witness

Use 0 = ∀A.A and B = ∀A.A→A→A. All types are finite. All programs
are closed after abstracting their displayed parameters.

    Q A = ∀X.(X→A)→(A→X)→B→A
    T   = ∀A.(Q A→A)→A
    E t = t[0] (λq:Q 0. q[0] id₀ id₀ true) : 0

Here id₀ is the identity function on 0. It needs no inhabitant of 0.
In [the original construction](../formal/FrontierResearch/FiniteSpecialisation/Reader.lean)
Q A also receives x:X before the Boolean. That extra input makes the old
carrier inhabited. Supply ΛX.λf g x b.f x to the handler. Thus the old
carrier cannot have the required E, even though its reader and both
projections work. [Compare](../formal/FrontierResearch/BooleanPairing/Compare.lean)
checks all four statements for that exact original type. Removing x makes
the call defining E possible. Only the decoder's discarded dummy call
and the corresponding binders and forwarding arguments disappear.

For f:X→A, g:A→X and q:Q X transport the package by

    M(f,g) q = ΛL.λu:L→A.λv:A→L.λb:B.
                  f (q[L] (g ∘ u) (v ∘ f) b).

The encoder and decoder have types (B→T)→T and T→B→T. Define

    C m = ΛA.λh:Q A→A.
      h (ΛX.λf:X→A.λg:A→X.λb:B.
          f ((m b)[X] (λq:Q X. g (h (M(f,g) q)))))

For a fresh r write W r = (r→r→r)→r. Put ⟨s,t⟩ = λd:r→r→r.d s t,
δ s = ⟨s,s⟩, π w = w (λs t.s), ρ w = w (λs t.t). Then

    D y b = Λr.λk:Q r→r. π (y[W r] h)
    h p   = ⟨π (p[r] δ ρ b), k (M(π,δ) p)⟩       (p : Q (W r))

There is no recursive definition of h. Its first component exposes
the stored call. Its second component supplies k to that call.
For an open m : B→T, reduce with fresh b,r,k.

    D (C m) b [r] k
      →* π (δ ((m b)[r] (λq.ρ (h (M(δ,ρ) q)))))
      →* (m b)[r] (λq.k (M(π,δ) (M(δ,ρ) q))).

At [L] u v z the double transport gives

    π (δ (q[L] (ρ ∘ δ ∘ u) (v ∘ π ∘ δ) z)).

Both π δ and ρ δ reduce to identity. Contract term η on the
compositions and z,v,u, then type η on L. This gives q. Contract
the remaining wrappers on q,k,r,b to recover m. All eliminated
binders are fresh for the head being contracted.

[Witness](../formal/FrontierResearch/BooleanPairing/Witness.lean)
checks the System F typings and the open βη equation. Its proof uses
the proof-producing normalizer from #62. A successful kernel check
certifies the displayed conversion irrespective of the evaluation fuel.
There is no extra conversion rule for Booleans.

    pack x y = C (λb:B.b[T] x y)
    L t = D t true                       R t = D t false
    D (pack x y) b =βη b[T] x y
    L (pack x y) =βη x                   R (pack x y) =βη y

The equalities hold for open variables. In the code pack has context
[y:T,x:T]. The fresh Boolean has index 2 in the extended context.
Witness.existsPair includes E, typing of the shared pair term and both
closed projections. The inserted #5 term at this very T typechecks in
Witness.inserted. The unchanged #5 subject has not been retyped.

## Exactly what full recursion adds

Write A(Y) = ∀X.(X→T)→(X→Y)→(B→X)→Y. For g:A(Y) define

    R₀[Y] g t     = g[T] id_T (λx:T.(E x)[Y]) (D t)
    Rₙ₊₁[Y] g t   = g[T] id_T (Rₙ[Y] g) (D t).

Every Rₙ has the required recursor type. R₀ even passes the particular
step used to derive the reader. For arbitrary open g,f the next
approximation satisfies

    Rₙ₊₁[Y] g (C f) =βη g[T] id_T (Rₙ[Y] g) f.

The required law has the **same program on both sides**. If the two
successive open calls were convertible, congruence would give that law.
[Full](../formal/FrontierResearch/BooleanPairing/Full.lean) applies
[C045](../research/claims/C045.md) to the modified T. The selector Bool
is the only closed proper component and its negative binder is safe.
Lean checks the structural predicates and the bridge from our equation
to Algebra.Law. This excludes every constructor and recursor at T.
[Unroll](../formal/FrontierResearch/BooleanPairing/Unroll.lean) therefore
proves adjacent open calls differ at every depth. More generally,
adding a layer to any closed program of that type changes its open call.
No claim about equality at arbitrary nonadjacent depths is needed.

The next question for #17 is whether a carrier outside C045 can
retain the recursive call at an arbitrary step. Neither proper
self-retraction nor pairing with T→0 alone can exclude all carriers.

## Earlier derivation and controls

Initial base a3704a0b69d6427080c7dc19da27f867f9526294.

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
argument type. The construction above uses a different carrier and constructor.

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

## Follow-up route from 3854e58

Test all three programs together. In the raw model, iterate pairing to
generate a sequence of values distinguishable by finite projection paths.
Compare a baseline policy, under which the sequence is mutually related,
with a stronger policy, under which only equal indices are related. Try
to force a finite set of distinct rows on that baseline set. Independently
test the actual instantiations in all three programs by finite tables.

### Finite rows

[Orbit](../formal/FrontierResearch/BooleanPairing/Orbit.lean) gives a
relative version of the test. Use equal-depth lists with a single marked
position. A first attempt used different depths. It would have required
a baseline comparison between bottom and a packed pair of bottoms, which
the equations do not give. With equal depths the two projections reflect
each coordinate. If the extra test on baseline-related values has only
m distinct rows, m+1 marked positions contradict this bound. This
excludes ∀A.U ending at A when U is built from variables, arrows and P.

[Wide](../formal/FrontierResearch/BooleanPairing/Wide.lean) and
[Sites](../formal/FrontierResearch/BooleanPairing/Sites.lean) give a
different, absolute version. Here a relation may have infinitely many
rows. It must depend only on the first two slots and contain both
constant pairs (bottom,bottom) and (high,high). These conditions survive
arrows and universal types. Thus every type application is admitted.
For a carrier satisfying Rectangles.stable m at some finite m, the
small tests in [the receiver proof](../formal/FrontierResearch/Rectangles/Spine.lean)
already suffice. Only dependence on two slots is needed to retain a
chosen pair when shrinking a test. Compare at every binder, then use
the finite row theorem for the reduced tests. This argument also
excludes an embedding of P(T) at those carriers.

Concretely, each binder must use its variable only negatively or meet
the spine rule. That rule permits a positive remainder, crossing more
binders, skipping domains negative in the variable and taking up to m
direct inputs of the variable. The bound is common to the finite carrier.
For example Church Bool passes with m=2. The Church numeral binder fails
at every m. Q in the positive example has both X→A and A→X as domains.
The second contains X positively and is not the variable X.

For arbitrary carriers, if all three programs have supported type
applications, choose a common finite table by Rectangles.typing. In both
arguments start the sequence at pack high bottom and continue with
pack bottom previous. Every entry relates to itself. Two different
indices separate after stripping common right projections and taking
the left. Hence there must be infinitely many rows. The successful
witness necessarily has an unsupported site in the precise sense of
Rectangles.bad. This is a limit of those tests, not a typing error.

### Why the Church numeral reader fails

Put N = ∀A.(A→A)→A→A. The type N→0 maps to 0 by evaluation at zero.
[Signal.noNatural](../formal/FrontierResearch/BooleanPairing/Natural.lean)
rules out **all** open pairs at this closed carrier in empty type context.
Here is the argument for this case beyond the finite row proof.

Use four coordinates in the existing filter model, interpreting every
type tag by bottom. Write 0 and 1 in a row for the absorbing least
and greatest values. At a universal allow every candidate containing
a specified set of constant rows, always including 0000. Every type
contains these rows by absorption, so arbitrary instantiation is sound.
At the empty type the observation after applying the tag lies in exactly
the specified set. [Signal](../formal/FrontierResearch/BooleanPairing/Signal.lean)
checks these statements. Model arguments need only be closed under token
entailment. They need not be definable by System F programs.

For either branch write M x = pack x 0 or pack 0 x. The corresponding
projection recovers x in the raw model. Let probe n return 1 if n at
the bottom tag, bottom step and bottom seed has the ground token, and
0 otherwise. Thus probe distinguishes the first coordinate of 1100
from bottom. Use the baseline {0000,1100}. The input (probe,0,0,0)
fails at N→0, so its image under M must fail too. Yet the enlarged
test adding 1000 accepts the input and its image. Any baseline N row
still passes at N with this enlargement because N only tests preservation
of candidates containing the required rows. Consequently some baseline
N row makes the image return 1000. See [Channels](../formal/FrontierResearch/BooleanPairing/Channels.lean)
and [Transfer.needed](../formal/FrontierResearch/BooleanPairing/Transfer.lean).

For any tuple of steps and seeds, the least relation containing 0000,
1100 and the seed and closed under the steps consists of their finite
iterates. Use the fourth component for a [clock](../formal/FrontierResearch/BooleanPairing/Clock.lean)
with seed 1 and tick x = λu.u x. Applying to identity inverts a tick.
No tick is 0 or 1. This pins down a common depth k and distinguishes
the seed from the two constant rows for every choice of the first two
components. [Path](../formal/FrontierResearch/BooleanPairing/Path.lean)
then gives two cases.

* If the seed was used, the first component behaves exactly like numeral
  k. Repeat that component in all slots. With only 0000 required, the
  probe input passes and its image must return 0000, contradicting 1000.
* Otherwise retain the first two components and use the partial numeral
  qₖ f z = fᵏ 0 in slots three and four. This passes at N with required
  rows {0000,1100,1010,0010}. Indeed the result is a k-fold iterate of
  0000 or 1100. Now (probe,0,1,0) passes at N→0. The first two outputs
  of its image are 10, forcing 1010. Thus M 1 responds on qₖ.

The partial numerals increase with k. Both branches therefore respond
at the larger of their two depths. But with required rows {0000,1000,0100}
the two input rows 1000 and 0100 pass, and qₖ repeated passes at N.
Their packed result cannot respond in both first positions. This is the
contradiction. The single chain of partial numerals is essential here.

[Verification and independent review](../reviews/boolean-pairing/checks.md)
