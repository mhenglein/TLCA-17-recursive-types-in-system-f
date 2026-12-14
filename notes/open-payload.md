# Why the joint constructor cannot give the payload and this call together

14 December 2026 · 17-AV · [Issue 94](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/94) · [Proposal](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/94#issuecomment-7689157799) · [Starting revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9a33ec4016edc0927b8cc9d35d63bc55583ecad9)

**Ordinary theorem.** Take exactly T = Joint.N and C = Joint.make in
[Joint.lean](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean).
Write P X = ∀Z.Z→X. In the context of a fresh type Y and j:P T→Y→Y
there is no System F term h:T→Y satisfying the following open equation
in a further variable p:P T, with U = T→Y.

    h (C p) =βη j p (h (p[U] h))                                 (1)

In particular h cannot be H[Y] j for any closed H, regardless of the
types used inside H. This removes the [earlier restriction on the program](decoder-argument.md).
The constructor is fixed throughout. We do not know this for every
constructor on T, still less for every representation in [problem 17](../research/problem.md).

**Idea.** We can observe the same child in two ways. One permits a recursive
call but fixes the result type at which we inspect the child. The other
permits changing the type but changes the child's handler. Neither recovers
a whole fresh payload at a new type in that call. An auxiliary reduction
then makes any remaining way of passing the real h to p repeat forever.

## Why this particular test matters

For a full recursor use the step

    step[X] f r q = j (ΛZ.λz:Z.f (q[Z] z)) (r (q[X→Y] r)).

Taking X = T, f = id and q = p reduces the first argument of j to p
by term and type η. Taking r to be the recursor at this step gives (1).
The converse is not used. The known exclusion of the full law at this C
in [C064](../research/claims/C064.md) does not imply this result.

For example, drop the requirement to return p to j. The joint iterator
I already gives a solution to the resulting equation. Put
k[X] r q = r (q[X→Y] r) and h₀ = I[Y] k. Then

    h₀ (C p) = k[T] h₀ p = h₀ (p[U] h₀).

Also, the joint decoder alone recovers p. Counting occurrences of p or j
before normalization misses that the handler can duplicate and discard
terms. The proof will use both demands in (1).

## The exact two fields

We spell out the de Bruijn definitions with names. Application associates
to the left. Multiple arguments on the left specify abstractions.

    K B = ∀X.(X→B)→P X→B
    L B = P B→(K B→B)→B
    Q A = ∀B.(B→A)→(A→B)→L B→A
    H A = Q A→A
    T   = ∀A.H A→A

    M(f,g) q[S] v w c = f (q[S] (λs:S.g (v s)) (λx:B.w (f x)) c)
    C p[A] l = l (ΛB.λf:B→A.λg:A→B.λd:L B.
                     f (d (ΛZ.λu:Z.(p[Z] u)[B] (λq:Q B.g (l (M(f,g) q))))
                          (λk:K B.k[T] (λx:T.g (x[A] l)) p)))

In M the maps f:B→A and g:A→B take q:Q B to M(f,g) q:Q A.
The first field is called the reader below, the second the iterator.

We use typed β normalization and comparison of β-normal η-short forms,
including for raw conversion between typed endpoints, as justified in
[the normal-form argument](diagonal-argument.md) and its [sources](../sources/child-transform.md#normal-forms).
Both kinds of application remain visible. In particular, when a neutral
term is shortened, its own head and arguments remain, with the arguments
shortened. Contracting η in a larger expression can discard trailing
eliminations with their binders. It cannot create an application.

## Record the type of an observation

Treat Y as an atomic constant. Extend the syntax for this proof only.
Add an opaque type R(A) distinct from every arrow, quantifier, variable
and Y. Its index admits substitution. Introduce constants p:P T and
b_A:P(R(A)), and a primitive expression

    x:R(A)
    ------------------
    obs_A(x):H A→A

It is always applied to x. There is no bare cast. Let t:T be C p as
displayed, with only the iterator changed to

    λk:K B.k[R(A)] (λx:R(A).g (obs_A(x) l)) b_A.

The translation θ back to System F sends R(A) to T, Y to the free type Y,
p and b_A to the free p, and obs_A(x) to (θx)[θA]. Thus θt is C p
with its first redex contracted. All bindings are capture avoiding.
Translation respects typing and both substitutions by induction, using
the substitution of indices for obs and b and closedness of T for R.
It takes β steps to β steps. A β-normal term translates to a β-normal
term. In the only new application case the argument of obs has opaque
type, hence is neutral, and its translation is neutral by the same induction.

The type T has no proper subtree that is closed when cut out on its own.
This can be checked in the displayed types or by Joint.unsafeCarrier and
[Diagonal.unique](../formal/FrontierResearch/Diagonal/Carrier.lean).
Thus a nonvariable pattern filled by closed types to give T already
was T. Any substituted free variable would occupy a proper closed subtree.
The argument still holds with Y and R in the grammar. A second consequence
we will need is

    θV = U  implies  V = U  or  V = R(B)→Y.                      (2)

Indeed only the whole domain T can come from an erased R. The codomain
Y cannot come from one. Variables distinct from Y stay distinct.

## A terminating auxiliary reduction

Add inert constants e:Y→T and e_A:Y→R(A). Use contextual β of both
kinds and just the following extra rules. The tag U must be literal.

    p[U] a   → e   (a t)
    b_A[U] a → e_A (a t)                                         (3)

In this system obs is inert. We claim h t is strongly normalizing.
Here and below strong normalization means there is no infinite reduction,
including under binders. We give the details because substitution can
turn p[X] a into a new redex.

**Candidates.** Work with raw terms, possibly open, up to renaming.
The two rules preserve typing on typed terms. Every existing step
persists under term and type substitution. In (3) the tag U and t
are closed. The letters p, b, e and the indexed e are rigid constants.
For any type substitution σ the extra clauses are

    R(A)σ       = R(Aσ)           b_A σ = b_(Aσ)
    obs_A(x)σ   = obs_(Aσ)(xσ)    e_A σ = e_(Aσ).

Term substitution enters only the argument of obs in these clauses.
Both sides of (3) therefore change indices together. The converse
to persistence fails and will not be used.

The translation θ is needed only on terms without e or e_A. We
do not translate (3) into a conversion. In the final descent we
select the proper subterm a t, leaving the inert constant outside.

Write SN for the terms strongly normalizing under these rules.
A candidate is a subset of SN closed under reduction and containing
each neutral whose immediate reducts it contains. For this definition
a neutral is any term except

* a term or type abstraction,
* p, b_A, or either of these with just one type application.

Thus adding one argument to a neutral cannot create a root step.
A saturated special redex itself counts as neutral and must pass the
reduct test. SN is a candidate. Every candidate contains variables.
It contains e u, e_A u and obs_A(u) for u in SN, by induction on the
reductions of u. All inductions on reduction height are legitimate
since the rules are finitely branching.

Assign a type variable both a closed type tag V and a candidate c.
Permit exactly those pairs satisfying

    V = T  implies  t belongs to c
    V = U  implies  a t belongs to SN for every a in c.           (4)

This definition refers only to the raw syntax and reduction.
There is always at least the pair (Y,SN). In fact t itself is normal
as displayed, so (T,SN) is allowed. We will need more than this fact.

Interpret Y and R(A) by SN, a variable by its assigned candidate,
an arrow by all terms mapping members of the domain candidate to
members of the codomain candidate, and a quantifier ∀X.B by the terms
m for which m[V] belongs to the interpretation of B at X=(V,c) for
every permitted pair. These interpretations are candidates by induction
on the type.

* For an arrow, test on a fresh variable to get SN. Closure follows
  by reducing in the function position. For neutral expansion, apply
  the neutral to a member a of the domain. Induct on reductions of a.
  A reduction on the left is covered by the hypothesis on the neutral,
  one on the right by induction. There is no root step.
* For a quantifier use the pair (Y,SN) to get SN. Closure and neutral
  expansion follow by testing each permitted instance. The exclusions
  above ensure there is no new root step on adding that instance.

Interpretation ignores unused assignments. Interpreting B[V/X] amounts
to interpreting B at X assigned the closed tag of V and the interpretation
of V, **provided that pair is permitted**. Both facts follow by induction
on B, renaming under a quantifier. For R the interpretation is constant,
and the tag calculation substitutes inside its index.

**Typing induction.** Substitute the assigned tags for type variables
and any members of the assigned type interpretations for term variables.
We first prove membership for derivations using type application only
at variables and R(A). These instances are permitted by assignment or
because their tags have head R. No restriction is placed on annotations
or on the quantifiers being eliminated.

Variable and application cases follow from the definitions. For an
abstraction, the induction hypothesis gives the contractum in the
desired candidate for every test argument. To see that the redex
itself belongs, induct on the sum of the reduction heights of the
contractum and argument. A body step persists after substitution and
strictly decreases the first height. An argument step gives zero or
more steps in the contractum, one at each copy, and decreases the
second height. Use reduct closure, then neutral expansion at the
redex. For a type abstraction fix a permitted pair, using a fresh
binder for all term images. Apply the induction hypothesis to the
body at this extended assignment, so its tests use the concrete
tag even when it is U. There are no tag steps. Induct just on
the contractum height. This uses persistence of existing steps only,
never preservation of normality or candidate membership by substitution.

For p or b_A, test at **every** permitted (V,c) and a in c. The goal
is membership of p[V] a or b_A[V] a in the result candidate for T or
R(A). Induct on reductions of a and use neutral expansion on this
saturated term. Steps in a follow by closure of c and induction.
If V = U, the other reduct is e (a t) or e_A (a t), in every candidate
by (4). This explicitly covers new redexes after instantiation.
The obs case uses the inert application fact above. The inert constants
themselves pass their arrow tests by the same fact.

Now apply this restricted induction to t. Inside the reader the
instances are Z, B and the local S in M. Inside the iterator the only
instance is R(A), with obs a primitive. Thus

    t belongs to the interpretation of T.                        (5)

In particular t[V] l passes the test at every permitted pair and
every corresponding handler, including at V = U.

Finally every type expression V gives a permitted pair of its closed
tag and its interpretation. For a variable this is by assignment.
For a compound type giving T use rigidity and (5). A compound giving U
is an arrow whose domain gives T. That domain is a variable assigned
a candidate containing t or literal T. Every member of the arrow
interpretation therefore sends t into a subset of SN. All remaining
tags are unrestricted. The typing induction now works without any
instance restriction, with the very same proof. Use j itself for the
variable j. This proves the claim about h t.

## A fresh handler cannot pass through the old type

Here we work in ordinary System F. Write B₀ for an arbitrary old type
and take a fresh type D. Suppose

    f:D→B₀,  g:B₀→D,  l:H B₀,  k:H D.

The first three terms may use k and any further parameters. We claim

    λq:Q D.g (l (M(f,g) q))  ≠βη  k.                             (6)

First, if s:S and v:S→D are fresh for g and a:B₀ may use them both,
then g a cannot convert to v s. Here S can be a fresh variable.
For completeness, use the [tagged graph interpretation](../formal/FrontierResearch/OpenPayload/Relay.lean).
Assign every type the same tag and all old term variables bottom.
Read D first by the predicate containing only bottom. The fundamental
lemma for g says it sends every admissible B₀ value to bottom. Now
read D by the total predicate, with v a constant function returning
the ground token and s bottom. Every old variable still passes its
type. Hence a passes B₀, which has unchanged interpretation since
it does not contain D. The value of g is unchanged since its tags
and term arguments are unchanged. Thus g a gives bottom while v s
has the ground token. Conversion is sound in this model. The Lean
proof orders S before D in the type context and weakens g by v and s.
All other variables may have types mentioning D and S.

To prove (6), apply a purported equality to fresh q:Q D. Normalize
the left by β. It must have head k with one argument m converting
to q, since D is atomic. Test m at fresh S, v:S→D, w:D→S and c:L S.
The result must have head q with first map converting to v.

Track the free q in this calculation. It enters only inside

    q[V] (λu:V.g (v₀ u)) (λx:D.w₀ (f x)) c₀

in the expansion of M. The whole displayed application returns D.
A β step outside such an application keeps, copies, substitutes into
or discards it as a whole. A step inside can only reduce arguments,
since the head is free. Thus every surviving occurrence retains all
four eliminations and the first map remains convertible to the
displayed form, with the substituted v₀. In this argument g is fixed
before q,S,v,w,c are introduced. To see the invariant even with
nested copies, mark the entire application and postpone all reductions
inside marked applications. The marks have atomic result, so they
cannot hide any redex at their boundary. Normalize outside first.
The argument m of k has type Q D, so extracting it cannot cut a mark.
Apply the four fresh arguments and repeat. At the head the required
q must be a mark, now with V = S. Completing reductions inside its
arguments leaves the same convertibility test. Applying its first
map to fresh s:S would give g (v₀ s) =βη v s, already excluded.
This proves (6).

## Why a fixed observation cannot decode the fresh payload

Suppose (1) holds. Let a:R(B)→Y be an auxiliary term with θa =βη h,
using neither e nor e_A. It may have extra parameters, for example
binders around a subterm. We derive a contradiction.

Introduce a fresh constant z:R(B) and a fresh copy p′, b′ of p, b.
This is a separate test. Rule (3) is absent. No use of (5) is needed
for its termination. Translate z to the displayed expanded term for
C p′ and p′, b′ to a fresh free p′. Use **only** β and the test rule

    obs_B(z) → t′[B]                                              (7)

where t′ uses the fresh copy. On the right we immediately perform the
outer type contraction, so the iterator contains b′_B. The index of
every direct observation of z must be B by typing. All free variables
of B are kept as parameters, with bound names chosen fresh. Neither B
nor z is substituted in the test.

Translation respects β. The left of (7) translates to a type
application of the expanded constructor ΛA.λl.… to θB. Its one type
contraction gives exactly the translation of the right side.
Thus **every** step of this separate test maps to a β step. Strong
normalization in ordinary System F proves termination here. A normal
result translates to
a β-normal term. Indeed z itself now translates to an introduction,
but z has opaque type. It cannot occur as the function of an ordinary
application. The only new redex it could cause is at obs_B(z), and
that case has been removed. Induction on neutral terms other than
z gives neutral translations, as before.

Normalize a z this way. Its translation converts to h (C p′), hence
to j p′ (h (p′[U] h)). At atomic Y the normal result must be headed
by j, with first argument d:P T translating to a term convertible to p′.
Here obs can append a type elimination, but a j-headed term cannot
have opaque type before it. Test

    d[Z] u[D] k

at Z,u:Z,D,k:H D fresh after B is fixed. Normalize with the same rule.
Its translation must have head p′ and exactly the eliminations
[Z], u, [D], k up to conversion of arguments. We now check all sources
of that head.

* An untranslated z cannot supply the head. It is opaque and the
  direct observation would be a redex. The original a had no fresh
  constants. Every b′ introduced by (7) has index B. After two
  eliminations at b′_B the result has type R(B). To continue that
  spine the next operation must be obs_B, giving the tag θB.
  This is different from the fresh D. This is a claim about the
  final neutral **head spine**. The value b′_B[V] u₀ can certainly
  be passed as an argument to a map out of R(B). If the map remains
  a different neutral head, it cannot give the required head p′.
  If it reduces, inspect the resulting spine.
* The only remaining source is the reader in (7). Every p′ there
  occurs in a whole application

      (p′[V] u₀)[E] (λq:Q E.g (l (M(f,g) q)))

  with outer type B, f:E→B, g:B→E and l:H B. All four eliminations
  persist, even if more are added at the result E. In detail, a step
  outside the displayed neutral spine can erase or copy it, or
  substitute into its types and arguments. No step can contract a
  prefix at p′. Steps in arguments preserve convertibility of their
  translations. Substitution preserves that convertibility, with
  binders renamed so q stays fresh for the substituted f,g,l. We may
  keep those three expressions before their internal reductions as
  witnesses. A new (7) inside introduces another whole application
  of the same form. Taking the first argument of the neutral head j
  cuts none of these spines. This proves the stated origin property
  by induction over both normalizations.

  Consequently θE = D and the translated last argument must convert
  to k. Apply (6) with B₀ = θB. The terms f,g,l after translation
  can depend on k, yet (6) rules out exactly this conversion.

Thus no such a exists. This argument used the first argument of j
in (1). It would fail for the isolated iterator example.

## The forced repetition

Use a β-normal η-short h. It is λx:T.u since j alone cannot head a
neutral of type T→Y. The variable x occurs. Otherwise there would be
a normal term at Y in j alone. Its head would have to be j with a
strictly smaller argument of the same type, an infinite descent.
With w = p[U] h, the term u[w/x] is β-normal and η-short. Substitution
of this neutral creates no β redex. It cannot create a trailing fresh
variable argument or remove an occurrence of a bound variable.
Thus the short right side of (1) contains p[U] h.

Start with s = h t. More generally let s:Y have no e or e_A and
have translation convertible to h (C p). Use only β to normalize it.
The translation of this normal form is β-normal. Shortening it by η
must show the occurrence p[U] h just found. Hence before translation
there was a subterm

    p[V] a    or    b_A[V] a,    with θV = U and θa =βη h.

Indeed θ keeps both eliminations. It can add a type application at
obs, but neither p nor b_A can reach opaque type before both arguments.
Shortening cannot have created either application. Enclosing binders
of a are treated as fresh parameters. By (2) and the fixed observation
argument, V must be U.

Now (3) exposes a t as a subterm. This new term has type Y, contains
no e or e_A, and translates to a term convertible to h (C p).
Its maximal reduction length is strictly less than that of s. We took
at least one step, and every reduction in a subterm is available in
the whole term, even under binders. This contradicts strong normalization
of h t and proves the theorem.

## Verification boundary

[Relay.lean](../formal/FrontierResearch/OpenPayload/Relay.lean) proves
the fresh-map separation and endpoint typings. [Controls.lean](../formal/FrontierResearch/OpenPayload/Controls.lean)
checks both a closed inhabited old type and the successful identity
when B₀ is allowed to be D. It also checks the isolated iterator
equation and the specialized step at free r,p,j. The auxiliary syntax,
normalization, head tracking and unrestricted conclusion above are
ordinary arguments. No completeness claim rests on a bounded search.
