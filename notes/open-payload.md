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

The term a belongs to the original auxiliary grammar. It contains
none of z, b* or read. In the separate test below only (7) introduces
a new read node. Substitution can copy existing nodes. Rule (3) is absent.
Keep the free variables of B as parameters. Choose a new free p′:P T
on the System F side. On the auxiliary side add the rigid constants

    z:R(B)          b*:P(R(B))

and one primitive expression, written with every argument present,

    u:V      f:E→B      g:B→E      l:H B
    ------------------------------------
          read(V,u,E,f,g,l) : E.

Its purpose is to retain a whole reader call as one syntactic node.
Translation on the old syntax is unchanged. In particular both p
and the old b_A still give p, never p′. Set

    θz     = the expanded body ΛA.λl.… of C p′
    θb*    = p′
    θread  = (p′[θV] θu)[θE]
               (λq:Q(θE).(θg) ((θl) (M(θf,θg) q))).

Use q fresh for every argument. The displayed read is a constructor
of syntax, with no rule of its own. Substitution acts on V,u,E,f,g,l.
It commutes with translation, by induction on these components and
freshness of q. Bound names always avoid the fixed parameters and p′.
This includes substitutions of arbitrary compound types below binders.

**Substitution lemma.** Let σ replace local type and term variables,
with well-typed images and fixing the parameters of the test. Translate
its images to get θσ. For every expression r,

    θ(rσ) = (θr)(θσ)

up to bound names. For variables this is the definition. For
abstractions, rename fresh for both substitutions, extend them by
the bound variable itself and apply induction to the body. For both
application forms apply induction to their components. In R the
translation is the closed T. In obs use induction on the term and
the type index. All constants have translations fixed by θσ. In
read use induction separately for V,u,E,f,g,l. Substitution in its
translation reaches each occurrence of these six images, under fresh
q and fresh binders of M. The remaining operations are fixed. This
also proves by the same cases that θ adds no free type names
outside Y and the old parameters.

**Scoping lemma.** Choose D outside those parameters, Y and the free
names of a and B. Rename the bound names of B away from D. Then θB
contains no free D, by the type cases just proved. In an enlarged
context a direct observation of z or of a saturated b* must still
have index B. Its type is R(B) by the constant declarations, and the
typing rule for obs requires the very same index. This remains true
after substitutions for locally bound types, which fix the parameters
in B. Under an inner type binder this is simply weakening B.

Use contextual β and just one additional rule, in which all names
except B, z and b* on the auxiliary side are locally bound.

    obs_B(z) →
      λl:H B.l (ΛE.λf:E→B.λg:B→E.λd:L E.
        f (d (ΛV.λu:V.read(V,u,E,f,g,l))
             (λk:K E.k[R(B)] (λx:R(B).g (obs_B(x) l)) b*)))       (7)

**Simulation lemma.** Each test step translates to a nonempty finite
sequence of ordinary β steps. At the root a term or type β step
translates to the matching β step by the substitution lemma. For (7)
the source and target have type H B→B. The index in any direct
observation of z must be B by typing. The translation of the left
side is **(θz)[θB]**. Its one type β step gives the translation of
the right side. For the contextual part
there may be several copies of a component inside θread, but each
term component is used at least once. A step under read is simulated
by reducing every copy. Type indices have no reductions. Substitution
under either binder first renames that binder away from B and the
fixed parameters. A contextual step beneath it is therefore simulated
beneath the same binder. Induction on the enclosing context gives
the simulation even through nested reads and direct observations. Thus ordinary typed strong normalization
proves termination of this separate test, including nested uses of (7).

### What a normal head can be

Take a term normal for this test in any enlarged context. For a neutral
term other than z, the β-normal form of its translation has the
following head and ordered list of eliminations. The list may include
arguments whose translations still need internal normalization.

| Auxiliary expression | Head and initial eliminations after translation |
| --- | --- |
| Ordinary variable, including j | That variable, no eliminations |
| p or an old b_A | p, no eliminations |
| b* | p′, no eliminations |
| read(V,u,E,f,g,l) | p′ followed by [θV], θu, [θE] and the displayed handler |
| Ordinary term or type application | The function's list extended by the translated argument |
| obs_F(y) | The list for y extended by [θF] |

Here is the simultaneous induction for normal terms. Abstractions
translate to abstractions after normalizing their bodies. The exceptional
term z translates to an abstraction. None of these can supply the
function in the ordinary application rows. An abstraction of the
right sort would already form a redex, a wrong sort is ill typed,
and z is opaque. In the obs row the argument has opaque type and
cannot be z, by (7). A substituted z might occur inside a function's arguments, but could
not be that function. The substitution lemma and subject reduction
give this same typing for every intermediate term. In each extension
case the induction hypothesis
therefore gives a neutral head, so only arguments can reduce. In the
read row p′ is free, again allowing only internal reductions. This
completes the induction. The same proof after deleting the new rows
works for the original auxiliary syntax without e or e_A.

This is a classification of final normal terms. It does not require
tracking an occurrence through a substitution. Subject reduction and
the syntax of (7) ensure that all results are terms of this grammar.
For instance, a map applied to b*[V] u may reduce, duplicate it, or
ignore it. The resulting normal term still obeys the table. No choice
of an argument or of a substitution can insert a free auxiliary p′,
since that name exists only on the translation side.

For a neutral expression as a whole, η shortening preserves its head
and entire list, shortening only inside the arguments. This follows
by induction on the list, since every prefix is neutral. This statement
does not assert that a spine inside a surrounding abstraction survives
shortening of that abstraction.

### Two atomic comparisons

Normalize a z in this separate test. At Y the normal result is neutral
and is not z. Its translation converts to h (C p′), hence by (1)
to j p′ (h (p′[U] h)). By the table and neutral comparison its head
must be j. The only possible start of such a list is the original j.
Its types before and after successive applications are P T→Y→Y,
Y→Y and Y. None is opaque, so obs cannot insert an argument in this
list. Thus there is an actual first argument d:P T with θd convertible
to p′. The argument can contain any of the new primitives.

Only now take fresh Z,u:Z,D,k:H D. Normalize d[Z] u[D] k in the
same test, **before** any η shortening. At D the same induction forces
the translated head p′ with list [Z], u, [D], k up to conversion of
arguments. There are exactly two possible starting rows.

* With b* the first two arguments must be ordinary eliminations.
  The result has type R(B), so the next extension of the list must
  be obs_B. It supplies θB, which cannot be D.
* With read all four eliminations are already supplied. No list
  extension is possible. Even if E has opaque type, following the
  read by obs would give at least five eliminations, whereas the
  required neutral has exactly four. Hence θE = D
  and the translated handler would have to convert to k. This is
  impossible by (6) with B₀ = θB.

For the latter comparison θf, θg, θl are ordinary typed System F
terms. They may contain C p′ in place of z, as well as occurrences
of k or terms from further read nodes. The graph argument quantifies
over arbitrary terms at those types, with a single valuation of their
free variables. It does not require these terms to be neutral or
bottom. Specifically, put all their free variables, including p′,k
and j, in Γ of Relay.separate. Only S,v,w,c,s are added later, with
S ordered before D in the type context and w,c added as extra old
term parameters by weakening g. The later test argument may also
use q, which is placed in Γ. Thus arbitrary translated subterms are
covered by the two typing hypotheses of that lemma. Explicitly use
the expanded term θg itself as the parameter g of the theorem,
with b the type θB before weakening across D. Use v₀ s as its
parameter a in the enlarged context. Neither hypothesis imposes a
condition on syntax beyond typing. The semantic value of the old
function need not be bottom. Only its result on this particular
passing argument is proved bottom. The variables S,v,w,c,s and q
are introduced only **after**
the three terms are fixed. This proves the fixed observation exclusion.

## The forced repetition

Use a β-normal η-short h. It is λx:T.u since j alone cannot head a
neutral of type T→Y. The variable x occurs. Otherwise there would be
a normal term at Y in j alone. Its head would have to be j with a
strictly smaller argument of the same type, an infinite descent.
With w = p[U] h, the term u[w/x] is β-normal and η-short. Substitution
of this neutral creates no β redex. It cannot create a trailing fresh
variable argument or remove an occurrence of a bound variable.
Thus the short right side of (1) contains p[U] h.

**Backwards through η.** In a typed β-normal term, if one η step
leaves an occurrence p[U] a₁, then the earlier term contains p[U] a₀
with a₀ convertible to a₁. Write the contraction as λx.F x to F or
ΛX.F[X] to F. If the occurrence is in F, including F itself, it
already occurred there under the binder. Disjoint occurrences are
unchanged. In the remaining case the contracted position is properly
inside the occurrence. It cannot be the function prefix p or p[U].
That would put the old abstraction in function position of a matching
application, contradicting β-normality. The type U has no term
positions. Thus the step was inside the argument. Take its previous
form for a₀. In the binder case the removed name is fresh for F,
so comparison is valid by weakening. Iteration proves the assertion
for any shortening sequence, even when other applications disappear.

**Backwards through θ.** In the original syntax each occurrence
of p[U] a₀ in a translation has the indicated preimage below.
The outer term application can only come from a term application.
Its function translates to p[U]. A source obs_F(y) for that function
would require θy = p with y of type R(F). The only sources of the
bare variable p are p and b_A, both of universal type. Therefore the
function was an ordinary type application. Its own function was p or
b_A and its argument V satisfies θV = U. These inversions also hold
inside any larger expression by descending to the occurrence. No other
translation clause inserts a term application or an occurrence of p.
This proof uses only the original syntax, with none of z, b*, read
or the inert e constants.

Start with s = h t. More generally let s:Y have no e or e_A and
have translation convertible to h (C p). Normalize it by β only.
Its translation is β-normal. By comparison of short forms it shortens
to the same term as the right side of (1). Apply the two backwards
arguments to the occurrence found there. The auxiliary normal form
therefore has a subterm

    p[V] a    or    b_A[V] a,    with θV = U and θa =βη h.

Keep enclosing binders as extra parameters, renamed apart from Y,j,p.
By (2) and the fixed observation argument, V must be U.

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
