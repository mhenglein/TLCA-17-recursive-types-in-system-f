# What can a map with a fixed domain carry?

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7729634514) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9f65fdc7e88803626d6010afe9094312b61d6b93)

Write U ≤ T for closed maps whose composite returns a free u:U by
[open System F βη](../research/problem.md). All packages below use
one Church eliminator. For example, ∃A C. A, A→C means
∀R.(∀A C.A→(A→C)→R)→R. Commas list fields. Use Church sums and put

    G(U) = ∃X. X→U
    Hₖ   = ∃A₁…Aₖ C. z₁:A₁,…,zₖ:Aₖ, g:A₁→…→Aₖ→C
    Bₖ(D) has the same fields with g:D→A₁→…→Aₖ→C.

**Informal separation.** For each k ≥ 0 and **any** closed finite D
there is a closed N with the following properties, writing m=k+1.

* One fixed pair e:G(N)→N, d:N→G(N) works at **all** depths over
  Bₖ(D), including the free variable at the last layer.
* Hₘ ≤ N. Yet even recovery on constructed G(Hₘ) inputs fails at N
  for **all** programs. In particular N cannot solve the
  [one-map equation](global-one-map.md).
* In the other direction, a different single finite type takes every
  Bₖ(D) at once for fixed D. Arity alone gives no global bound.

For example B₀(Nat) packages a stream at a hidden type. It receives
any positive finite number of points at that type. Use a Church
numeral to advance cyclically among the points and read the first
positions on decoding. H₁ instead packages a point and a map from
its hidden type to another hidden type. The difference persists even
for D=H₁. The new step is keeping the input of type D independent of
the two hidden types **during normalization**.

## Try to break a bound on depth

Put B=Bₖ(D), F(C)=B+G(C). Take N to be Hₘ with the extra field
f:C→F(C). Thus Hₘ ≤ N by adding a constant right branch with the
G(C) package at O=∀Z.Z and map λo.o[C], then forgetting the field.
Open the incoming package at the requested answer in both maps.
The composite returns a free package by both η rules.

For z:C define pack_C(z,f) at N by taking all m inputs at I=∀Z.Z→Z
with the identity point, using g constant z and the given f. Write
P_f z = pack_C(z,f). G maps a function by postcomposing the field.
F also leaves the left branch alone. Both preserve identity and
composition on open terms by η. Define

    d₀ n = open n at F(N), returning F(P_f) (f (g z₁ … zₘ))
    e₀ w = pack_{F(N)}(w,F(d₀))                 j = e₀ ∘ d₀.

Then d₀(e₀ w) = F(j) w. Let i=e₀ ∘ left, e=e₀ ∘ right. Let r and d
apply d₀ and select the left and right branches respectively, using
closed defaults on the other branch. B has a point by taking all
private types I and ignoring D. Thus

    r i = id       j i = i       d e = G(j)       j e = e G(j).

For Uₙ=Gⁿ(B) put E₀=i, D₀=r, Eₙ₊₁=e G(Eₙ), Dₙ₊₁=G(Dₙ) d.
Induction gives j Eₙ=Eₙ, then Dₙ Eₙ=id on Uₙ. The same argument
works with any inhabited base in place of B. On the package at N
with field id_N, d e replaces identity by j. This fails since j t
introduces a new package around d₀ t for neutral t. Does any other
pair work at this N?

## The test on an arbitrary carrier

Use the [single head call](global-routing.md) and the
[field test](global-signature.md#a-necessary-condition-for-an-arbitrary-closed-t).
Fix m≥1. Take distinct type variables a₁,…,aₘ,b,R,Y. Work in the
context Δ below, with exactly these declarations. Each term uses only
finitely many variables.

    xᵢₙ:aᵢ    for each i and n≥0        p:a₁→…→aₘ→b
    u:∀A₁…Aₘ C.A₁→…→Aₘ→(A₁→…→Aₘ→C)→R
    s:∀Z.(Z→Hₘ)→Y.

At an atomic type a normal term has a variable head. Term and type
eliminations keep its final free result atom. In particular u and s
can only end in R and Y, even at compound instantiations. This also
excludes a neutral at O, which could otherwise return any type.
At aᵢ a normal term must be some xᵢₙ. At b it must be
p x₁ₙ₁ … xₘₙₘ. Admit all types over Δ. A choice at a type is a set
of Δ-terms modulo βη. Allow all choices with these exceptions.

* At literal aᵢ allow only the full set.
* At literal b require **one** coordinate i and a finite bound on
  nᵢ throughout the set. Different sets can use different coordinates.

Arrows test every passing input. Universals test every admitted
type and choice. Typing under passing substitutions holds as
[before](global-signature.md#a-missing-value-at-an-admitted-type).
A type variable keeps its assigned set and compounds stay compound.
Call a type full if every Δ-term of the specialized type passes.

**Hₘ fails.** At R take precisely the classes u[types] points g
with some permitted choices at the displayed types making all fields
pass together. Then u passes. Use v:Hₘ with types a₁,…,aₘ,b, points
xᵢ₀ and map p. If v passed, v[R] u would force a single choice at b
containing every p x₁ₙ … xₘₙ, impossible. The head u is neutral, so
the displayed arguments are determined modulo βη. A set omitting
one fixed point would not suffice since u must pass for every choice.

**Bₖ(D) is full for k<m.** Expand a Δ-term at a fresh answer and
handler. Only this handler can end in the fresh answer, so the term
calls it with some private types, points and map. Substitute the actual
answer and passing handler first. At every input type Aⱼ that is
literally aᵢ use full. At every other input type choose the singleton
of the supplied point, allowed even at b. Use full at C unless C=b.

A tempting counterexample takes one Aⱼ to be the Church tuple of
**all** m atoms and applies p to its projections. Indeed using all
tuples would lose the bound. The private binder admits a singleton
at that raw compound type regardless of the tuple's own interpretation.
The witness v above uses only literal atoms in the input slots.

For C=b choose an i missing among the literal aᵢ inputs.
Use as candidate at b the range of g t q₁ … qₖ over the chosen
inputs qⱼ and **all** Δ-terms t:D. To see the bound, rename just
t into a disjoint copy Δ′ of Δ. The application remains typed because
D is closed. Its normal form at b still has head p, and the ith
argument must be an original xᵢₙ. The primed heads end in different
atoms. The possible indices n therefore come only from the fixed g
and singleton points. Varying qⱼ at other literal a's contributes none.
Identifying the two contexts again preserves conversion and the
displayed answer. This gives the bound even for impredicative D.
It fails if D itself is the missing aᵢ, since p can then use that input.

**Consequence for every closed T.** If the one-map equation with
payload Hₘ and carrier T holds, the necessary field test of
[the earlier note](global-signature.md#a-necessary-condition-for-an-arbitrary-closed-t)
holds with the following enlarged rules for fullness.

* Full variables, closed prenex types, arrows with full result,
  G of a full type, sums of full types, and Bₖ(D) for all k<m.
* A package with just one hidden type Z, a point of Z and a field
  Z→V for full V independent of Z. Choose the singleton of the point
  except at aᵢ where full works.

Indeed the prenex proof is unchanged. For sums and G the fresh
answer forces a branch or handler call. After substitution the field
passes by fullness. To apply the test, take at Y all classes s[J] q
for J≠a₁, plus those at a₁ whose q takes every input into Hₘ's
interpretation. Then s passes but s[a₁] (λ_.v) fails by x₁₀.
In the single head call at T the actual private type operands use
at most a₁,Y, so none is literal b. The full choices and the
[private terminal exception](global-signature.md#a-necessary-condition-for-an-arbitrary-closed-t)
therefore still apply. Thus some eligible head must have a field
outside the rules. At N the sole head has only full fields, including
C→B+G(C) with C assigned full. This proves the separation. A solution
at N would give the prohibited equation by composing with Hₘ ≤ N.

## Break a universal bound on arity

For fixed D use a single table with entries at a private state M.

    J(M) = ∃Z. Z, Z→M→M
    V(D) = ∃K M C. K, K→K, M, K→J(M), D→M→C.

Every Bₖ(D) with k≥1 retracts into V(D). On opening the input use
the [cyclic selectors](global-signature.md#a-finite-grammar) on k
positions for K. Use the Church tuple of the k input types for M,
initially filled by the points. Entry i gives the ith type, its point
and the operation overwriting just that slot. The last field sends
d,t to t[C] (g d). The decoder opens all k entries in order using
the initial selector and successor. It forwards the hidden types,
points and C. Its new map takes d and k inputs, performs all k writes
on the initial state and calls the last field with d and that state.
On the encoding this returns g applied to those inputs. η returns g
and then the free package. No tuple η is needed. For k=0 pad with
one ignored I input and use its supplied point on return.
The programs vary with k. The public type does not.

Even this table fails the G(H₁) test since J(M) is full with M
assigned full. But using V(D) as the inhabited base of the depth
construction gives a fixed pair at every depth over V(D), hence all
these arities after lifting their individual splits. Neither test
alone supplies a bound on arbitrary T. The unresolved step is to
control a private state that both accepts updates and returns data
through a field which itself fails the fullness test.

## Evidence and limits

Run `python3.12 -B experiments/global-feedback/transfer.py`. The
[probe](../experiments/global-feedback/transfer.py) checks free terms
for k=0..3 at D=Nat through depth five, and D=O or Hₖ₊₁ through depth
two. It tests the failing identity, input padding, 701 finite domain
assignments, a compound tuple and a missing input used as a free domain. At D=Nat,O
it checks the same table type through six inputs and a wrong selector.

Exploratory `lake env lean --stdin` in `formal/` checked the two
inductions on ordinary functions under the four displayed equations
and functor laws (Quot.sound). It also checked the missing coordinate
given the bounds at unused indices (propext, Classical.choice,
Quot.sound), and the diagonal contradiction (no axioms).
A second [stdin test](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7730818140) using
[SystemF](../formal/FrontierResearch/SystemF.lean) checked preservation
of a fixed free result atom through any typed variable-headed sequence
of eliminations (propext, Quot.sound) and that an atomic head takes no
arguments (propext). This assumes a head and typing. The normalization,
renaming and candidate proofs remain informal. TLCA-17 remains open.
