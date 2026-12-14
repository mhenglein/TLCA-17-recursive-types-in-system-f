# Testing the boxed constructor

[Source](CloudPilot17.lean) · [Project](../README.md)

From the repository root run `python3 -I supplements/replay.py` with Python 3.11 or newer and the project’s pinned Lean toolchain on PATH. This independent check compiles the imported sources in a temporary directory, runs a fresh kernel replay and checks the dependencies of every declaration in the supplement. It leaves the main import list unchanged.

## Original research note

The original checks below describe the development layout. Use the command above for this edition.

Base b8739ebe0adbfd378c63726c5ce5ef104b20ec79, cloud-01-17.
See CloudPilot17.lean.
Use T = Joint.N, P X = ∀Z.Z→X. In fresh Y, j:P T→Y→Y take
any h:T→Y, then add independent p:P T. Write U = T→Y. The test is

    h (C p) =βη j p (h (p[U] h)).                              (*)

The plan was to vary p alone at one tag, then challenge the argument
with C064's decoder and extend the C090 syntax proof there.

## Checked exclusion by changing the input

    Box Z = ∀W.(Z→W)→W
    C□ p = Joint.make (ΛZ.λz:Z.p[Box Z] (ΛW.λk:Z→W.k z))

The argument still stores z (apply at Z to identity). The neutral call
to p has a different type argument even after both η rules. Applying Joint.decode
to C□ p returns the wrapped input by substitution in Joint.split,
whereas decoding Joint.make p returns p. Testing both at fresh Z,z
exposes those distinct neutral spines.
boxed_exclusion types this closed constructor and both endpoints and
refutes (*) for all h. In the context [p,j] the same shifted h occurs
three times. Neither h nor j is specialized to a program from a search.

More generally compound excludes d (ΛZ.λz:Z.p[V] u) for every
p-independent d, every u (even using p), and every V whose Tags.tag is
bottom in all environments, including any arrow or universal. For
typed instances use d:P T→T and u:V in the extended context. The
conversion argument even works on raw terms.

In Tags set all free type tags to bottom. Compare p = bottom with
Boundary.probe. Fix j so j x = x applied to codes.get 1. Then j p
applied to *any* closed model value gives respectively bottom and
point ground. This uses raw conversion soundness on valid environments,
with no demand that these probes be definable. Both payloads applied
to the tag of V already give bottom. Hence the wrapped inputs agree
under both binders, d and h are unchanged, and the left sides agree.
exclude needs only equality of constructor values. Thus even
the first argument demanded by j is fatal here. The proof does not
require the child calculation. visible_second checks exactly where
this method fails for C064, since decoding separates the two inputs.

## Ordinary extension retaining decoding and iteration

I also obtain failure of (*) for Joint.Probes.second (C064), conditional
on the ordinary C090 metatheory in notes/open-payload.md. Here are the
changes to that proof, using its numbering and names. This conclusion
is outside Lean. In the iterator replace the map n ↦ g (n[A] l) by

    n ↦ d (ΛZ.λz:Z.n[B] (λq:Q B.g (n[A] l)))
          (λk':K B.g (n[A] l)).

The reader is unchanged. See typed2, split2 and iterate2 in
SharedIteration/Quantified.lean. The new normal body uses the free d
again and observes n at B. No η contraction removes this use.

Giving R two unrestricted indices fails. Expanding the fresh constructor
introduces a locally quantified second index that can become the very D
one needs to exclude. Instead retain R(A), obs and b_A. Add a fully
applied primitive flat_E(x,v):E for x:R(A), v:E with translation

    (θx)[θE] (λq:Q(θE).θv)       (q fresh).

In t use the displayed new map with n:R(A), n[A] replaced by obs_A(n)
and the entire B observation replaced by flat_B(n,g (obs_A(n) l)).
Substitute in both arguments and the indices. Translation commutes by
induction with fresh q, and adds no free names. In the main calculus
flat is inert. It belongs to every candidate for SN arguments by neutral
expansion and induction on the sum of their reduction heights. Thus the
restricted typing proof of (5) adds no instantiation obligation. The new
t is normal, (3) is unchanged apart from t, and (2),(4) use the same types.
A normal opaque argument is neutral and translates to a neutral, so
flat preserves β-normality in the original syntax without e constants.

In the separate fresh test translate z by the new constructor at p′.
Use the new map also in (7), with outer index B, inner E and b*.
Add only flat_E(z,v) → v. Translation simulates it by nonempty β
steps because the constant handler discards the package (flat_beta).
Both arguments occur in the translation before contraction, so contextual
simulation still works. For a normal flat the opaque argument cannot
be z. Append [θE] and the constant handler to its neutral list.
No prefix headed by j in the atomic comparison has opaque type.
For the four eliminations headed by p′, read already supplies all four
and still fails by (6). After b*[Z] u the next operation is either
obs_B (wrong index) or flat (wrong handler). Even if v uses k,
λq.v cannot equal k, as flat_miss checks with k at index zero.
Any further extension is too long. This proves the same fresh exclusion.

Inverting θ in the final descent, flat's inserted application cannot
be p[U] a since θx cannot be bare p at opaque type. Occurrences inside
v merely gain an unused binder. The backwards η argument is unchanged.
Thus the surviving argument has literal domain T by (2) and the fresh
exclusion, and (3) again exposes a strictly smaller reduction height
for a term translating to h (C p).

## Limits and replay

C097 excludes the full law. Specializing the full step implies (*)
(OpenPayload.stepTest), with no reverse implication established.
Neither argument covers every constructor. Next test a second handler
depending on q, where flat's contraction would need a replacement.

Lean 4.33.1 in formal, lake build FrontierResearch.CloudPilot17,
lake env leanchecker --fresh FrontierResearch.CloudPilot17, #check
and #print axioms on all eight theorems. All passed. Build
from clean base plus module 56.839 s, fresh kernel replay on the first
build 80.550 s. Only propext, Quot.sound and Classical.choice in the
union. Read-only review covered the two-view proof changes, including
the failed two-index route. No bounded search or integration claim.
