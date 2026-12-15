# One constructor and every finite set of inputs

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7738151251) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c1be4eca5fca8066f384ffb7afa556330b78b0fd)

**Informal result for the [working question](../research/problem.md).**
Write N for Church numerals, B for Church Booleans and × for the
Church pair. Fix the positive body

    G(Z) = ∃X. X→Z            J(Z) = N × G(Z).

For a closed constructor c:J(S)→S at a finite closed S, test a single
closed Mendler recursor R for J at the inputs ⟨i,w⟩, i a standard
numeral. Keep Y, g and w:G(S) **free** in each test.

    R[Y] g (c ⟨i,w⟩) =βη g[S] id (R[Y] g) ⟨i,w⟩.                (1)

* If NO, even one such test is impossible at any S,c.
* If YES, there is **one S,c** such that every finite set of tests
  has a common R, but no R works at all numerals. In fact the set
  of e admitting an R for all i of the form code(e,n) is Σ₂-complete,
  for a fixed primitive recursive pairing with primitive recursive
  inverses. This means it can express any computable test prefixed
  by an existential and then a universal natural number quantifier.

The same holds with a decoder returning ⟨i,w⟩ in place of (1).
Hence a general principle combining these finite successes into one
program would prove NO. This does not assume that numeral tests suffice
for the full equation on a free J(S) input.

Indeed, from (1) decode J by taking the step at X to apply J of
its first map to the payload. J acts by mapping G inside the pair,
forwarding both fields to the original answer type. J(id)=id by η
even on a free pair. Holding i fixed, precompose c with pairing at i
and project G after decoding. The resulting split G(S) ≤ S gives
[YES](global-one-map.md#sufficiency).

## The step count is itself programmable

Use [the private state test](global-stacks.md#any-one-decoder-forces-a-common-number)
at a closed S whose first ∀ on the result spine is followed by a B
input. Recall F(Z)=∃X P. (X→P), (P→P), (P→Z) with one eliminator.
The encoder Eₚ:G(S)→F(S) stores an X and a counter in P. At count m
its last field forwards the B input if p m is true, substituting true
otherwise. For p:N→N→B closed, take H(Z)=N × F(Z) and define

    e:J(S)→H(S)         e z = z[H(S)] (λi w.⟨i,E_{p i} w⟩).

For any set A of numeral indices, **a closed decoder for e on A exists
iff some closed System F f:N→N satisfies p i (f i)=true for all i∈A**.
This part requires no conjectured solution.

Given f, unpack i and the F package, return i and use the
[decoder at f i](global-stacks.md#can-the-change-of-a-test-locate-the-recovered-map).
That is, at abstract P use (f i)[P] t (h x) as the state read back.
This works uniformly at every Z as D:∀Z.H(Z)→J(Z), with the required
equation at S on each ⟨i,w⟩. Opening the F package at the caller's
answer type is essential for free w.

Conversely pair i with the supplied F package, decode and project G,
giving d:N→F(S)→G(S). We cannot just normalize d separately for each
i. That gives an external algorithm, whereas f must be a System F
term. Form **one open expression** at free i:N using fresh atoms a,P,
variables o:∀Z.Z, h:a→P, t:P→P, l:P→S and fresh arguments π through
S to an atom r.

    L(i) = d i (pack a P h t l)[S] (ΛZ.λj.j (o[Z])) · π.

At each i∈A the [normal-form argument](global-stacks.md#any-one-decoder-forces-a-common-number)
gives a β-normal form l (tᵐ (h v)) · σ with p i m=true. It applies
to d i on constructed packages even if d duplicates its input. Every
elimination of l down to a fresh atom must pass the first B slot.
We need no assumption on v or the types or terms in σ.

To read m, translate the expression before giving i. Keep arrows and
variables. Replace ∀X.D by ∀X.(N→X)→D*, with N raw. Pair every type
variable X with u_X:N→X. Use these terms at the type applications.

    ι_X n       = u_X n
    ι_{A→D} n   = λ_:A*.ι_D n
    ι_{∀X.D} n  = ΛX.λu_X:N→X.ι_D n
    (q[A])*     = q*[A*] ι_A             (ΛX.q)* = ΛX.λu_X.q*

Use ordinary homomorphic term clauses with translated annotations.
Simultaneous substitution of A*,ι_A for X,u_X in D*,ι_D gives
(D[A/X])*,ι_{D[A/X]} up to βη. At X the two replacements give
exactly the required type and function. Other variables are fixed.
At an arrow use the type induction on the ignored domain and both
inductions on the codomain. At ∀ rename the two binders fresh and
apply both inductions to the body. The inserted N is closed. This
proves typing and, by induction at each operand, compatibility with
type β. Ordinary substitution is homomorphic. Both η rules hold,
using two η contractions at a type binder.

In particular a spine from S to r applied in translation to ι_S m
yields ι_r m. Each ordinary application discards the argument, and
each type application uses the substitution just proved. This includes
any further eliminations exposed by impredicative instantiation.

Now close L(i)* by assigning all free type variables raw N with
marker id, h constant zero, t successor and l equal to ι_S. At each
remaining free term of type D except i use ι_D 0 after that assignment.
For the input n:N supply ΛX.λu_X:N→X.n[X] at i. On standard numerals
this is exactly the translated numeral. Abstracting n gives the
required closed f. On i∈A, use the translated normal form. The state
becomes m because h ignores v. The rest becomes ι_r m=m.

## One difficult family

Enumerate the closed explicit System F terms fₖ:N→N by finite strings,
using constant zero for ill-typed strings. Let machine e emit at most
one tick per step. At i=code(e,n), if step n emits no tick, accept
every m. Otherwise let k be the number of earlier ticks. Accept iff
a fixed machine evaluating fₖ i has finished within m steps with a
numeral strictly below m. Use β-normalization and read the numeral
under its introductions. Typing is decidable and closed numerals are
canonical. Strong normalization ensures each row eventually accepts.
The bounded simulations and comparison give a closed p by the
[finite machine construction](global-stacks.md#from-local-to-global).

One constant m works for any finite set of rows. For fixed e it
works on the whole column if there are only finitely many ticks.
With infinitely many ticks every k occurs. At the tick for k the
choice m=fₖ i cannot be strictly larger than itself. Thus no closed
selector works on that column, and none works globally.

Having finitely many ticks is Σ₂-complete. One can guess a last
time bound and test every later step. Conversely given a computable
predicate Q(e,u,v), at successive stages n find the least u≤n passing
all v≤n, using n+1 if absent. Emit a tick at every strict increase.
These numbers never decrease. They stabilize exactly when some u
passes every v. Each stage terminates, even though a stage may take
many machine steps. For (1) the upper bound guesses R and checks
typing and conversion for every n.

## Transfer to the same carrier

Under YES take a full solution for H. As in the
[Boolean marking argument](global-stacks.md#from-local-to-global)
mark every ∀ and remove the marks on the answer and step. This gives
a solution at S of the required shape for H★. To transport to H,
map the two fields at the same answer, inserting or discarding the
answer marker on the pair. Use F ≤ F★ as there, and N ≤ N★ by

    n ↦ ΛX.λ_:B.n[X]                  v ↦ ΛX.v[X] true.

Their composite on N is identity by η. Thus the pair composite is
identity even on a free H package. Write C,R₀ for the resulting
solution for H at S. Put c=C ∘ e. For the selector on any A take

    R[Y] g = R₀[Y] (ΛZ.λj r q.g[Z] j r (D[Z] q)).

The source equation at e ⟨i,w⟩ gives (1) because D[S] recovers that
input. In the other direction precompose a decoder for c with C.
This gives exactly the decoder for e used above.

## Checks and limit

With Python 3.12.5 run
[`python3.12 -B experiments/global-feedback/parameters.py`](../experiments/global-feedback/parameters.py).
It typechecks the compiled selector before supplying any index.
On each of three shapes, all 45 choices agreed with direct normalization.
Twelve passed the numeric test and four restored the free package.
Reopening and changing the answer type are negative controls. The
script also checks removal of B markers on free H(X). It uses a finite
table, without simulating the diagonal evaluator.

In `formal/` Lean 4.33.1 via `lake env lean --stdin` checked type
substitution for the N→X markers on F17.Ty and the finite versus
infinite tick argument given evaluation times, values, constant
programs and the stated event coverage. The term translation, machine
coding and global implication are informal.

**Open.** Can the equality of the payload carrier and constructor
target force a common decoder whenever one exists on each finite set?
A general result for two different carriers is ruled out above.
