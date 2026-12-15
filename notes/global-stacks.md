# Can a given constructor have a recursor?

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7737016728) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/fe58fdf74b9badf4a428223c80786d872b96bf65)

**Informal dichotomy for the [working problem](../research/problem.md).**
Fix G(S) = ∃X. X→S. Consider the set of closed c:G(S)→S that admit
a closed [Mendler recursor](../sources/mendler.md#what-is-computed)
with the full open βη equation

    R[Y] g (c w) = g[S] id (R[Y] g) w

for free Y, w:G(S) and g:∀Z.(Z→S)→(Z→Y)→G(Z)→Y.

* If the answer is NO, this set is empty at every finite closed S.
* If YES, this set is computably enumerable complete at **one fixed S**.

Both alternatives apply also to having a closed left inverse on a free
package, and even to recovery only on constructed packages.

Thus a decision procedure at every S, even a different procedure for
each S, would prove NO. The test below first gives an **unconditional**
undecidability result between two fixed types. No decision procedure
or self-split is established here.

## Can the change of a test locate the recovered map?

Try to follow the [intersection test](global-markers.md) from the
hidden input to the field giving back the whole map. A private state
breaks that inference. Even holding its type fixed, one can require
any number of transitions. The exact obstruction is stronger. A
decoder determines **one number** before seeing the transition test.

Use Church Bool B, true and false, Church numerals N, and one eliminator
per existential. Fix a closed S whose first ∀ along the result spine is
immediately followed by a B argument. Write it as

    S = U₁→…→Uᵢ→∀A.B→V(A)             i≥0
    F(S) = ∀R.(∀X P.(X→P)→(P→P)→(P→S)→R)→R.

Let p:N→B be any closed term. For a fresh a and free j:a→S take
P=Q(a), the Church pair of a and N, with first projection fst.
Use the three fields

    h x = ⟨x,0⟩
    t q[R] g = q[R] (λx m.g x (succ m))
    kₚ q u₁ … uᵢ [A] b =
        j (fst q) u₁ … uᵢ [A] (q[B] (λx m.p m [B] b true)).

Here p m [B] applies the Boolean p m to the result type B. Define
Eₚ:G(S)→F(S) by opening the source at the requested answer R and
sending a,Q(a),h,t,kₚ to the target handler in response to a,j.
For every Z set

    Dₙ[Z] v[Y] s =
        v[Y] (ΛX P.λh t k.s[X] (λx.k (tⁿ (h x))))     v:F(Z).

If p n = true, Dₙ[S] ∘ Eₚ is identity on a **free** source. The state
reduces to ⟨x,n⟩, the distinguished Boolean argument becomes b,
and η gives j and then the source itself. No equation on arbitrary
Church pairs was used.

## Any one decoder forces a common number

Suppose a fixed d:F(S)→G(S) works for a nonempty family of p, even
just on constructed packages. It may use auxiliary assumptions,
independent of a,Y,j,s. Replace them by instances of o:∀Z.Z.
For each such p we have

    d (pack a Q(a) h t kₚ)[Y] s = s[a] j.

Take Y=S and s=ΛZ.λf.f (o[Z]). Apply fresh arguments π through S
to an atom r, using distinct type variables at ∀. The target is
j (o[a])·π. Its B input just after the first type argument is a
fresh variable b₀.

**Before** substituting the package fields, use a fresh atom P and
variables h:a→P, t:P→P, l:P→S. Normalize by β alone

    d (pack a P h t l)[S] (ΛZ.λf.f (o[Z]))·π.

There is just one package expression here. A decoder can duplicate it,
with every copy using the same free variables. Specializing P,h,t,l
after reduction specializes all copies. The normal result at r is
neutral. Its head cannot be h or t, which end in P. An ordinary head
other than l would survive specialization and could not become j.
Thus the head is l with first argument q:P. Since r is atomic,
this call also supplies all the initial arguments of S through its
B input. On specialization the resulting head is j, with B argument

    q′[B] (λx m.p m [B] b′ true)                         (1)

for the specialized q′ and supplied b′. The surrounding result is
atomic, so η cannot erase a supplied argument of j.

Peel t from the front of q as often as possible. If the remaining
head is h we have q=tⁿ(h v) for a fixed n. Otherwise the remainder
z:P stays neutral on specialization. Indeed its head is ordinary or
l. In the latter case it too must already supply arguments through
the B slot to end in the distinct atom P. It therefore becomes
j-headed. This argument uses no restriction on type operands or on
the arguments of these heads. In (1), all the t calls forward the
observation to z′[B] with a modified handler. A neutral with that
nonempty spine cannot be the bare b₀. This excludes the second case.

For q=tⁿ(h v), (1) becomes p n [B] b′ true. A closed Boolean
normalizes to a projection. False would give true, distinct from b₀.
Thus **the same n satisfies every p**. Also v′ must give o[a] by
comparing the first argument of j. This proof inspects one necessary
observation, without assuming that it suffices for a decoder.

Together the two directions characterize existence of a common decoder
for any family by existence of a common accepted numeral. In particular
predicates accepting distinct singletons have no common decoder.

## From local to global

For **any** S of the displayed shape, the set of closed E:G(S)→F(S)
with a closed left inverse is computably enumerable complete under
many-one reductions. So is the set admitting the constructed-package
equation. Enumerate proposed programs and finite conversions for the
upper bound. For hardness, given a machine and input take p n to test
halting within n steps. This is an effective closed System F program.
Encode the state and tape symbols by finite projections, the two sides
of the tape by Church lists, and the configuration by a Church tuple.
Keep the scanned symbol separately. A move pushes the written symbol
on one side and pops the other, reading blank at empty. A right fold
computes a list and its tail together by sending (l,t) at a cell x to
(cons x l,l), starting at two empty lists. Head with blank default is
another fold. Finite selection implements the table with halting
configurations fixed. Iterating this step at the configuration type
gives the required predicate by induction on the numeral. Thus decoder
existence is equivalent to [halting](https://cse.buffalo.edu/~regan/cse491596/CSE596lect100419.pdf#page=2).

For the global claim, a recursor for G gives a left inverse by the
[step using postcomposition](global-one-map.md#necessity). Even
the constructed-package equation suffices for YES by the
[one-map construction](global-one-map.md#sufficiency). This proves
the empty case. For the other case assume YES and choose a full
constructor and recursor for F at S₀. Both G and F are positive.
The occurrence in the last field crosses two arrow domains.

Here is the only transport rule needed. Suppose C,R solve body H at S.
Given e:J(S)→H(S), d:∀Z.H(Z)→J(Z) with d[S](e w)=w on free w, use

    C′ = C ∘ e
    R′[Y] g = R[Y] (ΛZ.λf r q.g[Z] f r (d[Z] q)).

Applying to C′ w gives g[S] id (R′[Y] g) (d[S](e w)) exactly.
The recursive argument is unchanged. No naturality equation on d
or map on J is required.

[Mark every ∀](global-one-map.md#carry-an-extra-argument-through-1)
by a raw B input. Forward the marker on variable operands and use
true at compounds. Put S=S₀★. Closedness ensures a first ∀ somewhere
on the result spine, so S has the displayed shape. Write F★(Z) for
the marked template before inserting Z. The translated law has an
extra marker after the answer type and one after the step's type
argument. Use true at the answer, and make the step ignore its marker.
The closed operand S₀ gets true. The recursive call also uses true at
the answer. This gives the full law for F★ at S.

Transport to F at S. Into F★ ignore the answer marker, open the source
at the same answer and forward both hidden types with true after
each, keeping all fields. Back, supply true at the answer and ignore
the two markers received by the handler. On a free F package the
composite is identity by η. Denote the resulting F solution by C,R.

Finally set cₚ=C ∘ Eₚ. If p accepts n, transport using Eₚ,Dₙ.
Conversely, even a constructed-package decoder for cₚ gives one for
Eₚ by precomposition with C, forcing an accepted n. The maps C,R
and S are fixed before the machine and input. This proves the dichotomy.

## What the intersection misses

Use the [two menus](global-markers.md#the-open-package-law) with S
in the payload role, writing o for the neutral default there. At a
use floor plus x₀ or floor plus x₁. Add their intersection, the floor,
in the new menu. In either interpretation

    kₚ q passes S   iff   fst q is in the floor at a.

For sufficiency j on such an input is in the floor, which is closed
under elimination. Test the abstractions in kₚ by application.
For necessity take a rigid atom with floor only at every universal
on the result spine, and o at the required types for all inputs.
A call headed by j outside this rule remains outside the floor.
This argument allows **arbitrary** raw q, including neutral pairs.

Thus at any fixed choice L for P, the three field tests are just
h(C)⊆L, t(L)⊆L, and fst(L)⊆floor for the chosen C at a. None reads p.
Only the first varies with C. Joint passage requires C⊆floor and
then works with L the inverse image of the floor under fst. This
contains the floor by closure under elimination, and fst(t q)=fst q.

Take S to be F(I) with the Boolean marks,
I=∀A.A→A. Its negative sign at X survives marking. The actual
a→Q(a) has only the positive sign from N. By the
[sign rule](global-markers.md#rule-for-retractions), even allowing
auxiliaries, a→S cannot retract into this changing field.
These are the three field tests at the actual hidden types. They
do not describe every observer on the entire package.

## Checks and limit

Run [`python3.12 -B experiments/global-feedback/stacks.py`](../experiments/global-feedback/stacks.py)
with Python 3.12.5. At two marked types, with zero or one preceding
arrow, each set of 320 trials gave 96 open-map and 64 free-package
successes. Feeding a previous read back as the state failed, as predicted.
A second opening can disappear on constructed packages while staying
neutral on a free one. The probe also checks 1,024 finite state/menu
cases and removal of the marks on a free F package. It tests finite
predicates, without implementing a general machine compiler.

In `formal/`, Lean 4.33.1 via `lake env lean --stdin` checked marker
substitution on F17.Ty, the transport rule on ordinary functions
assuming the split and source law, and removal of the two outer
markers assuming the translated law. The normal-form argument,
term translation and computability proof are informal.

**Open.** Can one decide extension for G(S)→S using equality of
the two occurrences of S? The unconditional reduction loses that
equality. In particular it gives no contradiction from the existence
of one successful constructor.
