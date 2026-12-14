# A later observation with a changed first map

14 December 2026 · 17-AV · [Issue 96](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/96) · [Plan](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/96#issuecomment-7689592162) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ec6dfde25f0393e6ac88ab7b8ea01675f7a50dc5)

**Ordinary theorem.** Use the [joint types and the transport M](open-payload.md#the-exact-two-fields).
Write P X = ∀Z.Z→X and T = Joint.N. The following condition on a closed
System F constructor C:P T→T suffices to rule out the full open law for
**every** typed recursor at this C. No fixed outer form of C, bound
on the number of calls, or restriction on the recursor is required.
We make no claim that every constructor on T satisfies the condition.

## Condition on C

Work in auxiliary syntax with the ordinary System F rules. Add opaque
R(A), constants p:P T and b_A:P(R(A)), and obs_A(x):H A→A when x:R(A).
Translation θ sends R(A) to T, p and b_A to the input variable p and
obs_A(x) to (θx)[θA]. In addition allow the following primitive expression.

    x:R(A)    f:D→A    g:A→D    u:Q A→D
    -----------------------------------
           later(x,D,f,g,u) : D

Its translation is written here with θ implicit on all constituents.

    x[D] (λq:Q D.u (M(f,g) q))

Choose q fresh, with M expanded. This is a term of type D. The new
expression is a syntactic operation with no reduction rule. Its
arguments can themselves contain operations. Substitution acts on all
indices and arguments. It commutes with θ by induction, with renaming
of q. Each observed value can now be tested at arbitrarily many types
chosen **after** it is received.

Require a term t:T in this syntax, with no free variables or free
type variables apart from the specified constants, with θt =βη C p.
Require also that no ordinary type application in t use the literal
type T as its argument. Annotations can contain T. The operation
later itself may take D = T. Instantiation at R(A) is permitted,
even though it becomes instantiation at T under θ.

## Why a step cannot receive the identity

Here and in the rest of this note Y is a separate atomic constant.
For any A, there cannot be a term i:R(A)→T with θi convertible to
the identity at T. This holds with arbitrary additional parameters,
and with the rigid step constant introduced below, translated to
an ordinary free variable.

To prove this, take a fresh variable x:R(A), then a fresh type D and
k:H D. Normalize (i x)[D] k by the two ordinary β rules. Termination
follows by translating. Each ordinary step gives at least one β step,
as every term component occurs in the translation, possibly repeatedly.
The result has atomic type D. Its translation must convert to x[D] k.

For a neutral β-normal source term its translated β-normal form has
an ordered list of eliminations starting from its head. Prove this
by structural induction. A variable or constant starts a list at
its translated variable. Ordinary applications extend the list.
An abstraction stays an abstraction, so it cannot occur as the
function of a normal application. Both observation forms start with
a neutral argument of opaque type. This induction also handles
observations inside arguments and their bodies. For example, if
later itself returns R(F), first apply the induction hypothesis to
that whole earlier expression. The outer observation then has
a translated neutral on the left, with its existing list intact.
The fixed observation extends its input list by
[θA]. The second appends [θD] and the translated handler. The handler
can contain new term or type β redexes, but only inside an argument
of a neutral. First normalize that argument at both sorts of redex.
Normalizing all arguments leaves that head and list unchanged.
Shortening the whole neutral has the same property because no prefix
is an abstraction. The induction allows arbitrary enclosing binders.

Thus the required head must start at the fresh x itself. Rename
all inner binders away from the free type variables of R(A) and
the new D. Subject reduction preserves the declaration of x in
this outer context. At its **first** observation, if the operation
expects R(F), typing requires R(F) = R(A), so F = A by injectivity
of the auxiliary type constructor. This holds after any substitution
in any inner binder, because the declaration of free x is unchanged.
A subsequent operation can have a different index, but each adds
an elimination to the list and cannot change this first one. The first
operation on it cannot be an ordinary application because its type
is opaque. A fixed observation supplies the wrong tag since A
predates D. A later observation has to supply D and the entire
handler, with no further eliminations possible in this list. In
ordinary System F notation this forces

    λq:Q D.u (M(f,g) q) =βη k,     g:θA→D.

The [fresh map argument](open-payload.md#a-fresh-handler-cannot-pass-through-the-old-type)
suggests the following ordinary lemma, which allows arbitrary u.
Apply the equation to fresh q. Each
occurrence introduced by M is inside a complete neutral block

    q[S] (λs:S.g (v₀ s)) (λd:D.w₀ (f d)) c₀.

Mark that whole block. Its result D is atomic. Reduce outside the
marks, copying the marks with the terms and substituting in their
arguments. No marked term can be the function of a redex. To agree
with k q the output must be k applied to a term converting to q.
That argument has type Q D and cannot cut a mark. Apply it to
fresh S,v:S→D,w:D→S,c:L S and normalize outside marks again.
Since q was fresh, the required head q is a mark. Its first map must
convert to v. On fresh s:S we get g (v₀ s) =βη v s. This contradicts
[OpenPayload.separate](../formal/FrontierResearch/OpenPayload/Relay.lean).
The terms f,g,u can all contain k or earlier parameters. They
cannot contain the freshly chosen q,S,v,w,c,s. Even if they contain
other observations, the fresh q enters only through this one M.
The domain θA of g is independent of D.
In particular, this proof does not use the fresh copy or the payload
comparison in issue 94.

## The full open computation

Suppose R₀ is a closed System F recursor for C. Introduce a rigid
constant G:∀X.(X→T)→(X→Y)→P X→Y, translated to the free step G.
Put h = R₀[Y] G. The required law in ordinary System F is

    h (C p) =βη G[T] id h p.

For a termination test use contextual β and one extra rule at
literal T, with no condition on the first map.

    G[T] i r a → r t

The rule preserves types and existing steps persist under substitutions
because t and T are closed and G is rigid. We justify strong normalization
of h t. Use the [candidate construction](open-payload.md#a-terminating-auxiliary-reduction)
with the following changes.

* The only excluded neutral prefixes besides abstractions are G,
  G[V], G[V] i and G[V] i r. The saturated redex counts as neutral.
  The other constants and observation operations are inert. Any such
  inert primitive whose arguments are strongly normalizing belongs to
  every candidate, by induction on reductions of the arguments.
* At a closed tag T allow precisely the candidates containing t.
  Every candidate is allowed elsewhere. The interpretation of R(A)
  and Y is the set of strongly normalizing terms. There is always
  an allowed pair at Y. Also t is strongly normalizing in isolation.
  It contains no G, and all its β steps are simulated by ordinary
  β in its translation. Thus (T,SN) is permitted too. For arrow and
  universal interpretations, neutral expansion and introduction follow as in the cited proof.
  In particular, after choosing a concrete tag, apply the induction
  hypothesis on the body at that assignment.
* For G, choose any permitted tag and candidate and three arguments
  in the required interpretations. Use neutral expansion by induction
  on the sum of their reduction heights. Reductions in an argument
  preserve its membership. At tag T the one extra reduct r t belongs
  to the interpretation of Y since r maps every member of the
  chosen candidate there, and that candidate contains t. This is
  also the check for G[X] when X is given tag T. We first assign
  that tag and candidate in the typing induction. Then the saturated
  application already has a root step, handled as just shown. No
  inference from neutrality before substitution is needed.
* First prove the typing lemma for terms with no ordinary instance
  at literal T. Each allowed syntactic instance gives a permitted
  pair. A variable uses its assigned pair. A nonvariable pattern
  becoming T would already be T by [rigidity](open-payload.md#record-the-type-of-an-observation).
  This reasoning is **before translation**. The tag of R(A) after
  substitution is R of the substituted index, never T, even though
  θ later sends that type to T. A variable assigned tag T uses its
  assigned candidate, already required to contain t. These checks
  apply to t itself, hence t belongs to the interpretation of T.
  The typing induction now works at literal T as well. In particular h t is strongly normalizing.

Starting at h t, normalize any current term of type Y by β alone.
Maintain that its translation converts to h (C p). By the neutral
list induction the normal result must have head G. No observation
can extend this list since no prefix at G has opaque type. The
source is G[V] i r a with θV = T, θi convertible to id, and θr
convertible to h. The only possible V are T and R(A), since no
proper subtree of T is closed on its own. The identity comparison
excludes R(A). The extra rule at T now produces r t, again with
translation convertible to h (C p). This strictly decreases the
maximal reduction length. Repetition contradicts strong normalization.

## Examples and boundary

For [Joint.make](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean)
use its unchanged reader and replace the iterator by

    λk:K B.k[R(A)] (λx:R(A).g (obs_A(x) l)) b_A.

For the [live constructor](../formal/FrontierResearch/LivePackage/Term.lean)
use the same change of instance and payload. In the notation of the
[live package](live-package.md#the-term), let the child n have type
R(A), replace the direct call by obs_A(n) h and use

    request n[D] a b l' = a (later(n,D,a,b,λr:Q A.b (h r))).

The translation reduces to the stated request because carry is
M(a,b). The fresh binder of the supplied reader and all local type
applications at variables are allowed. These two exclusions were
known. The template also allows new binders around observations.
For example inside this request one may instead use

    a (l' (ΛZ.λz:Z.later(n,D,a,b,λr:Q A.b (h r)))
          (λk':K D.b (obs_A(n) h))).

Both inputs to l' have the required types. This example demonstrates
coverage, with no additional claim of recovery or iteration for the
modified program. Compare the source grammar in [C081](../research/claims/C081.md),
which treats whole calls as leaves and allows arbitrary handlers
there. Neither statement assumes every constructor is of its form.

If the later operation may take an arbitrary handler k directly, then
λx:R(A).ΛD.λk:H D.laterFree(x,D,k) translates to the identity by
the two η laws. This breaks the identity argument. It gives no
recursor by itself. [Issue 97](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/97) tests a larger
class of handlers. This proof is ordinary except for the cited
Lean lemmas. It concerns the full law, not the weaker test with j.
