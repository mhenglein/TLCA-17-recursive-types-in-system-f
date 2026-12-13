# Live specialisation at the reader cut

13 December 2026, #62. Route from A018 and the #55 case proposal.
Build a reader directly into the package. Test open recovery by two
projections, then follow its head demand through a common carrier.
Check both input shapes in the repository calculus and challenge
the finite count with collapsed and independently varying domains.

## Result

Both local tests have **positive** answers. In fact let R X be any fixed
finite telescope ending in X. Each position introduces a fresh type or
takes a term of a type using earlier type parameters but independent of X.
Allow an empty list, arbitrary System F domains and fixed ambient type
parameters. Write σ for the full argument list, λσ for its introductions
(including Λ), and x·σ for the eliminations. Use fresh copies throughout.
The same telescope is used in both maps. The carriers can differ between
telescopes. Lean checks R X = ∀Z.Z→X and R X = Bool→X with
Bool = ∀Z.Z→Z→Z. The telescope generalisation is an ordinary proof.

    Q A = ∀B.(B→A)→(A→B)→B→R A
    T   = ∀A.(Q A→A)→A

For f:B→A and g:A→B transport q:Q B to Q A by

    M(f,g) q = ΛL.λu:L→A.λv:A→L.λc:L.λτ.
                 f ((q[L] (g ∘ u) (v ∘ f) c)·τ).

Here τ is the local telescope, independent of the outer σ. Use ordinary
lambda composition. The first map is

    C : R T → T
    C x[A] h = h (ΛB.λf:B→A.λg:A→B.λb:B.λσ.
                   f ((x·σ)[B] (λq:Q B. g (h (M(f,g) q))))).

The encoder ignores b. Fix the decoder's fresh r and k:Q r→r. Put

    W r = (r→r→r)→r
    pair s t = λd:r→r→r.d s t
    δ s = pair s s
    π w = w (λs t.s)
    ρ w = w (λs t.t).

Thus π and ρ both split δ. With y:T and the decoder's σ in scope set

    h p = pair (π ((p[r] δ ρ (y[r] k))·σ))
               (k (M(π,δ) p))
    D : T → R T
    (D y)·σ[r] k = π (y[W r] h).

In this notation [r] follows all of σ. Here p:Q(W r), so the first
projection takes W r and the second component feeds Q r to k. The dummy
y[r] k supplies r without any ambient term. No appeal to inhabitants of
the telescope domains is needed.

## Open reduction and falsification

Substitute C x for y. Call the package supplied to h by C at W r and h
itself p₀. This is a finite expression since h uses y, never itself.

    π ((C x)[W r] h)
    →* π (h p₀)
    →* π ((p₀[r] δ ρ ((C x)[r] k))·σ)
    →* π (δ ((x·σ)[r] (λq.ρ (h (M(δ,ρ) q)))))
    →* (x·σ)[r] (λq.k (M(π,δ) (M(δ,ρ) q))).

The last package on [L] u v c τ reduces to

    π (δ ((q[L] (ρ ∘ δ ∘ u) (v ∘ π ∘ δ) c)·τ)).

Both composites cancel. Contract the wrappers on u and v and the
introductions of τ in reverse order by term or type η. Then contract
c,v,u,L, giving q. The same rules on q,k,r,σ recover x. Freshness follows
from using fresh binders and the absence of later parameters in earlier
types. This also works with a vacuous type slot or no slots. The equation
is on an open variable. No equations about arbitrary Boolean values or
parametricity are used. In particular, testing only two closed Booleans
would have been weaker.

Erasing b saves the dummy call. Reducing the first selector discards the
second argument of the first pair, while the new redex under ρ selects
the second argument of the next pair. The two copies of h therefore need
different branches. Replacing ρ by π fails to expose k there. Identifying
the two splits just because each splits δ would invalidate the calculation.

## A finite graph with unbounded requests

Use a graph of demands on the **outer binder of T**. A port is a retained
entry r. For a displayed head reduction from a decoder output to a cut
projection, record the requested type as a function of r. Ignore subterms
erased before this projection. Keep distinct residual calls until the
interface is identified. This is a necessary subgraph for projection
evaluation of these programs, not a proposed decision procedure for
arbitrary reductions.

There are two vertices, output T and cut T. The edge output → cut sends
r to W r by the very first projection above. The return edge cut → output
is identity when they use the same table and we require every output entry
at a single fixed reader argument. For P assume an actual outer choice Z,z
is observed. For the Boolean reader fix one argument. At the head the
open y is neutral and the selector demands its result. After substitution
this very redex supplies p₀. No discarded projection has been used to
obtain the edge. The input occurrence x returns at r, not W r. This last
fact is why a single unfolded trace can terminate.

After identifying vertices there is one loop adding W. For syntax, the
number of right arrows and universals down the result increases by one.
A finite nonempty table cannot close. For full finite sets, pair embeds
r² in W r by evaluation at the two selectors. Thus every starting size
at least two strictly increases at each step, even allowing isomorphic
sets to share entries. Sizes zero and one stay zero and one respectively
(the selector set at zero is a singleton). With full functions and a
nontrivial product T, some retained r has size at least two, since each
factor ends in r. This argument uses exact projections. A compiler that
fuses the cut first, changes representations or synthesises missing
values need not literally request W. The next argument covers even those
alternatives if they preserve the specified finite interface.

The #12 comparison is only arithmetic. In C279 DualRoute the original
test is on labelled substitution networks. DualSync and OffsetJoin
reconcile compatible projections. C280 and C281 handle cycles and least
schedules. On our identified loop take one letter W, empty giving word,
one-letter taking word. Its diagonal update sends length n to n+1, so
even the longest finite prefix fails the final check. We derived the
edge directly from System F. Neither commutation nor a transfer of the
#12 labelling theorem to System F is assumed. Unlike the [#18 control](instances.md),
the growth here occurs across the required output and cut tables even
after discarding dead branches.

## What any finite transfer would need

Let V be the single carrier, X the interpreted reader input, E:X→V and
D':V→X fixed across tests. Suppose for every u,v in V there is an input
i(u,v) with two fixed observations returning u and v, and D'(E(i(u,v)))
recovers i(u,v). Even recovery of just the observations suffices by
applying them to an equality of encodings. This makes (u,v) ↦ E(i(u,v))
injective. For distinct a,b the row (a,v) already uses |V| places, and
(b,a) needs another. This excludes every finite transfer with these
properties, even if only this family of inputs is interpreted. It does
not exclude the programs. They refute a universal transfer of that kind.

For full function tables at Bool→V take two distinct arguments and assign
the two values independently, filling all other places with u. For a
Boolean product containing a factor at a set of size at least two the
two closed selectors differ by evaluation there, and give such arguments.
For P take two distinct positions (entry,element), possibly in different
factors. Use the same filling. This needs a common V in those factors.
A restricted predicate or only definable inputs need not contain these
fillings. One position gives only one arbitrary value, zero positions
give a singleton product. For |V|=0 the square is empty and its injection
exists, but any nonempty X has no encoder to V and observations X→V
then cannot exist. For |V|=1 the square is a singleton. Neither case
yields the count. No inference from finite syntax to finite sets is used.

## Relation to the full problem

The compound instance W r depends on a bound r, as allowed by
[C015](../research/claims/C015.md). The two carriers also meet
[C045](../research/claims/C045.md). The only possible negative universal
is Bool, safe by [C031](../research/claims/C031.md). The only closed
proper subtree possible is Bool itself. Thus **neither carrier can
support the full open rule**, even with a different constructor. This is
a separation of the local test from the rule at a fixed carrier. It says
nothing against other carriers. The next question is whether a carrier
outside C045 can retain the recursive call at the required step type,
instead of simply recovering the reader.

[Lean](../formal/FrontierResearch/FiniteSpecialisation/Reader.lean)
checks the two concrete cases. [Counting](../formal/FrontierResearch/FiniteSpecialisation/Count.lean)
checks the conditional injection obstruction and syntactic loop once
the edge is given. The edge extraction, set interpretation and general
telescope argument are ordinary proofs. [Separation](../formal/FrontierResearch/FiniteSpecialisation/Separation.lean)
specialises the repository theorem.

## Follow-up: the same constructor supports recovery and iteration

13 December 2026. Second investigation on #62 from 202f630.
The aim is the full [open law](../research/claims/C031.md) for P.
Put the recursive call beside the reader inside one package, then ask
whether **any** recursor can use that constructor. The names below are
local to this follow-up.

    P X = ∀Z.Z→X
    K B = ∀X.(X→B)→P X→B
    L B = P B→(K B→B)→B
    Q A = ∀B.(B→A)→(A→B)→L B→A
    H A = Q A→A
    N   = ∀A.H A→A

Every proper subtree has a free variable when detached. In particular
N is bare in the sense of Diagonal.Carrier. K occurs negatively, with
X negative in its first domain X→B. Thus N fails the negative safety
test of C045. Define transport as before, with the last argument now
l:L S unchanged.

    M(f,g) q[S] u v l = f (q[S] (g ∘ u) (v ∘ f) l)
    C p[A] h = h (ΛB.λf:B→A.λg:A→B.λl:L B.
      f (l (ΛZ.λz:Z.(p[Z] z)[B] (λq:Q B.g (h (M(f,g) q))))
           (λk:K B.k[N] (λn:N.g (n[A] h)) p)))

For D y[Z] z[r] k use π (y[W r] h) with the same W,δ,π,ρ as above and

    h t = pair (π (t[r] δ ρ (λs i.s[Z] z))) (k (M(π,δ) t)).

For I[Y] k y use y[Y] h with

    h t = t[Y] id id (λs i.i k).

The first choice erases the iteration field. The two splits again cancel
inside M. The second erases the reader and returns k[N] (λn.n[Y] h) p.
Consequently the **same** C satisfies

    D (C p) = p
    I[Y] k (C p) = k[N] (I[Y] k) p.

[Joint.lean](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean)
checks the closed typings, these open equations and the carrier tests.
The de Bruijn context in iterateLaw has p first and k second, under Y.
Closed terms are unchanged by weakening. This differs from C029, where
the constructor lives at the usual iterator carrier itself.

The full target needs a further argument in the step, specifically

    R[Y] s (C p) = s[N] id_N (R[Y] s) p,
    s : ∀X.(X→N)→(X→Y)→P X→Y.

### Why this constructor cannot satisfy the full rule

Ordinary proof using System F normalization, uniqueness of long normal
forms and the repository's C031 model. We allow any closed typed R,
not just an adapter for I. The following change of constructor is a
proof device. It does not preserve the reader equation.

Write O = ∀Z.Z. For w:O form C₀ w by using p = ΛZ.λz:Z.w[N] in the
reader and replacing the whole iterator field by

    λk:K B.k[O] (λn:O.g ((n[N])[A] h)) (ΛZ.λz:Z.w).

Every direct use of [N] here is on O, a safe binder. The unsafe call
is at O, which is not N. All other instances are variables.
[Descent.lean](../formal/FrontierResearch/FiniteSpecialisation/Descent.lean)
checks this claim (coldSafe) and the following consequence (noPrefix).
Use the C031 environment with w interpreted by bottom, Y by the other
code and s by the probe for N and t = C₀ bottom. The interpretation of
R[Y] s t cannot start an infinite sequence aᵢ = grow(aᵢ₊₁). Indeed t
is admitted by the guard, no proper pattern can match bare N in R,
and each growth exposes its argument as an immediate predecessor in
the accessible tree. This uses accessibility, not a uniform finite
height bound.

It remains to transfer just the repeated **heads and identity maps**
to C₀. Recursive arguments need not remain identical. The details matter
because merely changing [N] in an arbitrary βη proof is unsound.

#### Which equality is needed

The repository allows raw conversion, including ill-typed intermediate
terms. Do not assume confluence of annotated raw syntax. In first-reading
comparisons below it suffices throughout to use equality after this
translation to ordinary untyped βη. Drop lambda annotations, keep type
abstractions as lambdas and type applications as applications to type
codes. Code variables by themselves, arrows by a rigid binary constructor
and universals by a rigid constructor applied to a lambda for the body.
Use disjoint fresh names for both constructors. Substitution commutes
by induction and all four conversion rules translate. By ordinary
Church-Rosser, equal neutral spines have the same head and number of
arguments and corresponding arguments are convertible. Codes are
injective by peeling constructors and applying binder bodies to fresh
variables. At a known typed head each successive elimination sort is
fixed by its type. Thus all first-reading comparisons, including the
induction hypothesis for the recursive argument, can use this weaker
equality. Strong normalization is needed only for the typed first reading
under β. In the second reading we derive actual System F conversions
by the displayed reductions and fresh η tests. There is no reflection
assumption from untyped equality to typed equality.

#### Two readings of a computation

Consider expressions with a marked, fully supplied subexpression

    J(A,h,B,g,k) : B

at the body of the iterator field. Its first reading is
k[N] (λn:N.g (n[A] h)) p. Its second is the body of the replacement
above. Everywhere else p reads as p or as ΛZ.λz:Z.w[N], respectively.
Use ordinary capture-free substitution in all five operands. Mark the
whole body including the call to k, not the partial application k[N].
Every time a mark reaches the head, open it by the following instruction
with a previously unused type variable Xᵢ and term variables
bᵢ:P Xᵢ and eᵢ:Xᵢ→N.

    k[Xᵢ] (λn:Xᵢ.g ((eᵢ n)[A] h)) bᵢ.

In the first reading substitute N,id_N,p for Xᵢ,eᵢ,bᵢ. In the second
substitute O,λo:O.o[N],ΛZ.λz:Z.w. Both readings of the instruction
are β-convertible to the respective readings of the mark. Fresh names
are local bookkeeping, never System F typecase. All ordinary β steps
in either sort commute with both readings up to conversion.

Use weak head reduction only, with no steps under binders. To inspect a
function or a universal, first apply fresh arguments explicitly. Once
introduced, each eᵢ occurs only in a block (eᵢ t)[Aᵢ] hᵢ at the fixed
type Aᵢ and handler from that opening. Outer β substitutions cannot
change these free parameters. In particular no future fresh type can
occur in Aᵢ. Copying a block retains its index. Copying an unopened
mark permits independent openings. Type applications newly exposed by
β reduction obey the same convention.

#### Inspecting a head

Expose a symbolic neutral head, and if it is eᵢ inspect its first
argument t:Xᵢ in the same way. This gives a base variable with its
eliminations, possibly followed by a block boundary, its [Aᵢ] hᵢ,
more eliminations and further boundaries. In the first reading the
boundaries disappear, with **all** the eliminations still present.

Here is justification of termination and of this description. For
measuring reduction expand J in the first reading with its id redex
still present, as k[N] (λn:N.g (((λv:N.v) n)[A] h)) p. Opening is then
literally unchanged in that reading. Ordinary head β decreases the
maximum β reduction length there. Between β steps, opening follows the
strict subexpression k, with any new operands on the argument stack.
At a boundary, descent to t removes an identity redex and its surrounding
eliminations, so also strictly decreases that measure. This gives a
lexicographic measure with head syntax size for the unchanged steps.
At an atomic type Xᵢ no symbolic introduction can stop this search.
The base variable stays neutral in the first reading, including bᵢ
which becomes p. Hence appending eliminations cannot create another
head redex there. This reasoning uses no normalization assumption about
an extended calculus with extra rewrite axioms.

#### Reading the first two arguments of s

Suppose the first reading is convertible to s[N] id_N v p at fresh
atomic Y, in the outer context Y,s,p and the accumulated fresh names.
Its head must be s. No boundary can intervene since the eliminating
spine of s ends at Y and none of its prefixes has type Xᵢ (partial
spines have universal or arrow type). Thus the symbolic result is

    s[U] j v' z.

Here U becomes N in the first reading. Since N has no proper closed
subtree, U is N or a single Xᵢ. A replacement inside a proper subtree
would insert a closed N there. The first reading of j is the identity
and that of v' is convertible to v by uniqueness at the neutral head.

Apply j to x:U, then [D] d with D fresh and d:H D. The first reading
has head x with exactly [D] and one argument η-equal to d. If U=Xᵢ,
the symbolic head x cannot itself take any arguments. The innermost
boundary must therefore be eᵢ on x, and its next type argument must be
Aᵢ, fixed before D was chosen. This contradicts the observed [D].
If U=N, no prefix x, x[D], x[D] d' has type Xᵢ. The symbolic head is
therefore x[D] d' without a boundary.

For clarity, η comparison of d' with d also survives the second reading.
Inspect the finite long expansion of d:H D using fresh type variables
and fresh term variables for introductions. At each atomic result the
first reading forces the corresponding fresh variable or d as head,
with exactly the eliminations of its η expansion. None can be bᵢ,
since that reads as p. Every type argument of this expansion is a
fresh variable, so its preimage is itself. The types of these heads
and all elimination prefixes mention only D and the newly introduced
η parameters. None can be Xᵢ, even for indices opened during inspection.
There is therefore no first boundary. Recursing over the strictly
smaller argument expansions proves agreement in the second reading.
This is induction on the long identity tree, not on arbitrary
impredicative substitutions. Contracting the fresh introductions gives
j = id_N in the second reading as well. Branches inspected under these
fresh probes do not change v'.

#### Iteration

Start with R[Y] s applied to the marked constructor on p. By the proposed
law the first reading is s[N] id_N (R[Y] s) p up to conversion.
After the head inspection the second reading is convertible to
s[N] id_N v'₂ z₂. Continue symbolically with v' applied to a fresh
copy of the marked constructor on p. Its first reading is again
convertible to the original starting expression. Its second reading
is v'₂ (C₀ w). This induction needs no syntactic equality of successive
recursive functions and never identifies the fresh Xᵢ before inspection.

Interpret the second readings in the single environment of noPrefix.
The C031 probe fires at the literal N and identity, ignores z₂ and
returns grow of the value at the next stage. Soundness for both β and
η rules thus gives the prohibited infinite sequence. This proves the
fixed-constructor exclusion. The symbolic head argument is ordinary
mathematics, not formalized by noPrefix.

### Limits and next gap

The critical invariant is the fixed first elimination [Aᵢ] at every
escape from Xᵢ. Giving the field a polymorphic observer that can choose
its answer **after** x is supplied would break that argument. For example
an unrestricted e:X→N becomes identity at X=N and immediately supplies
x[D] d, so freshness alone cannot exclude a step. Such an observer would
need a type expressible inside the carrier without recursively naming N.
Other constructors on N, other carriers and TLCA 17 remain open.

### Simulation details after review

There is no requirement to replay a given conversion backwards. Such a
claim about arbitrary conversions would be too strong. The simulation
runs the symbolic **forward β head search**. Its invariant is a typed
expression together with untyped βη equality to the specified target
in reading one and System F conversion to the current expression in
reading two. Here are the substitution details.

* Variable, abstraction and application clauses of each reading commute
  with substitution by the usual structural induction. In the extra
  clause J, first rename bound variables away from the reserved free
  parameters. Both right sides are fixed templates with holes for the
  five operands. A substitution for a local variable distributes to the
  holes. The fixed parts contain none of those local variables. This
  proves the term and type substitution clauses, including substitution
  under a binder, without assuming linear use of the holes. Zero uses
  delete all copies and multiple uses copy the whole template.
* Opening at the head extends the two substitutions on fresh names and
  changes no old expression. It preserves both conversions by the one
  displayed identity or bottom instantiation. The reductions inside
  probes use fresh variables as constants. On discharge they are
  abstracted again. The second-reading substitutions for reserved names
  contain none of these constants, so η side conditions persist. No η
  contraction across a mark is needed. In particular the two readings
  need not preserve the same η contraction on an arbitrary raw term.
* At the neutral s the Church-Rosser comparison gives equality of the
  **whole** encoded third argument with the encoded R[Y] s, before
  either is applied. Congruence therefore supplies the next first-reading
  comparison. An assumption about just one observation would not suffice.
* If Eᵢ is the symbolic starting expression at stage i, take aᵢ to be the
  value of its second reading. At zero that reading is R[Y] s (C₀ w)
  by β on the let-binding of the reader payload in cold. Thus a₀ is
  exactly ap (Diagonal.call N cold R) (start N cold), by weakening closed
  programs as in Diagonal.loops. For t = start N cold and u the value
  of v'₂, the run and success lemmas of Diagonal.Test give

      aᵢ = output N t (code N) id u = grow (ap u t) = grow aᵢ₊₁.

  The first fire test holds by reflexivity on the tag. The second holds
  since the identity maps the greatest filter to itself. All arguments
  are closed model values by evaluation in this environment. The next
  expression is literally v' applied to the same marked constructor,
  so the last equality is compositionality of application. This is an
  infinite path, not a claim that any two aᵢ are equal.

The head proof extends to finitely many fixed observations per opening.
For example replace the marked body by any well-typed template at the
same result type with a fresh abstract parameter X, a variable b:P X
and finitely many maps uⱼ:X→Aⱼ, with other parameters independent of X.
Supply N,p and λn:N.n[Aⱼ] hⱼ respectively, with Aⱼ,hⱼ fixed when
the mark opens. Require that the second reading replacing these by
O, the constant w payload and λn:O.(n[N])[Aⱼ] hⱼ gives a typed
constructor passing the same coldSafe check. This is a sufficient
condition, not inferred from finiteness. In the search each use of uⱼ
exposes the same earlier type argument after β. For the termination
measure expand the first template with the same administrative lambda
wrappers in both the unopened and opened forms. To ensure opening strictly
reduces a measure even for general templates, put a dummy identity redex
around the whole unopened expansion in the measuring term only. Then
opening consumes it, while ordinary β still acts by substitution.
The remaining argument uses just the first boundary, for which no Aⱼ
can be the later D. No unrestricted reverse map into X is assumed.

## A different sufficient condition for the full law

Permit an independently chosen closed type U. Define

    S(U,A) = ∀X.(X→U)→(X→A)→P X→A
    T(U)   = ∀A.S(U,A)→A.

Write T for T(U). The negative binder in S is unsafe. Suppose e:T→U
and d:U→T are closed. For s:S(T,Y) put

    Cₑ p[A] k = k[T] e (λn:T.n[A] k) p
    kₛ[X] j f b = s[X] (λx:X.d (j x)) f b
    R_d[Y] s y = y[Y] kₛ.

Direct substitution gives

    R_d[Y] s (Cₑ p) = s[T] (λx:T.d (e x)) (R_d[Y] s) p.

[Relative.lean](../formal/FrontierResearch/FiniteSpecialisation/Relative.lean)
checks this equation with U free and arbitrary e,d, the program types
and both open endpoints. Thus **a retraction of T(U) into U suffices**.
For typed βη this is also necessary for these very programs. Compare the first term
arguments at the neutral s in the required and actual equations. For
typed βη use normal form comparison, or erase annotations as above
for raw equality (the latter gives encoded equality). Unlike the first
construction, e can keep the full input until the later test at D.

A quick check excludes inhabited U: d would give an inhabitant of T,
but at A = ∀Z.Z the step ΛX.λj f b.f (b[A→A] id) returns A. Thus T implies the empty type. Also
any d gives an embedding of P U into T by

    p ↦ ΛA.λk.k[U] id (λu.(d u)[A] k) p.

Its decoder takes t[P U] (ΛX.λj f b.ΛZ.λz.j (b[Z] z)).
With e,d splitting, P U must therefore embed in U. This rules out U
already excluded by reader tests such as C020. Recovering P U alone
does not provide d (e t) = t on arbitrary t:T. Finding such a U or
excluding this precise embedding remains open.

## The full rule also follows at the target U

13 December 2026. Third investigation on #62, from 6a2ee43.
Test T(U) ≤ U by changing where the full rule is run. Then transfer
an exclusion along retractions and try the reader witnesses outside
the original syntax restriction. Write B ≤ C for closed, term-closed
System F maps B→C and C→B with the composite on a variable of B equal
to that variable by βη. We impose no equation on the other composite.

**Result.** If T(U) ≤ U, then U itself admits the full open P rule.
Hence every exclusion of that rule at U rules out this retraction.
In particular there is no such pair for the two earlier reader carriers,
or anywhere in either of their classes of mutual retracts.

Keep e:T(U)→U and d:U→T(U) with d(e t) = t. Use the notation S above.
For p:P U, y:U and s:S(U,Y), set

    R[Y] s y = (d y)[Y] s
    C p = e (ΛA.λk:S(U,A). k[U] id_U (R[A] k) p).

Here R is defined first. The expression under e has type T(U).
Writing q for it gives

    R[Y] s (C p) = (d (e q))[Y] s
                 = q[Y] s
                 = s[U] id_U (R[Y] s) p.

The middle line substitutes q into the **open** inverse equation.
It need not hold for a decoder tested only on closed examples.
In the earlier relative calculation the carrier was T(U). Here it
is U, so the closed subtrees relevant to the exclusion change too.

[AtTarget.lean](../formal/FrontierResearch/FiniteSpecialisation/AtTarget.lean)
proves the two typings (rt, ct), the unrestricted open conversion (law),
the [C045](../research/claims/C045.md) consequence (exclude) and
the two direct reader exclusions (readers). The last theorem concerns
T(U) into U even though each U has its own checked local reader
retraction. The Boolean local equation does not itself assert P U ≤ U.

### Ordinary transfer beyond the syntax test

For f:B→C define T(f):T(B)→T(C) by

    T(f) t[A] s =
      t[A] (ΛX.λj:X→B.λr:X→A.λp:P X. s[X] (λx:X.f (j x)) r p).

Here s:S(C,A), so the displayed argument of t has type S(B,A).
For g:C→B splitting f, substitution in T(g)(T(f)t) gives the original
handler with j replaced by λx.g (f (j x)). Contract the open split
and both sorts of η to recover t. Thus B ≤ C implies T(B) ≤ T(C).
Composition of split pairs uses the decoders in reverse order.

If B ≤ C and C ≤ B, a solution at C implies

    T(B) ≤ T(C) ≤ C ≤ B.

Interchanging B and C gives equivalence. This needs no definitional
type equality, no converse equation on either pair and no appeal to
parametricity. In particular a necessary condition on any successful
U is that **every closed mutual retract** admit the full P computation.
The assignment of constructors can change from one carrier to another.

For a concrete family put V equal to the first reader carrier (flag true)
and W equal to the second (flag false). Let L X = Bool→X. Then

    T(Pⁿ V) ≰ Pⁿ V        and        T(Lⁿ W) ≰ Lⁿ W     for all n ≥ 0.

Indeed V and P V are mutual retracts by the first local equation and
the constant reader evaluated at the identity type and identity term.
W and L W are mutual retracts by the second equation and the constant
reader evaluated at the first Boolean selector. Both P and L preserve
split pairs by postcomposition and η. Apply them successively and
compose the resulting pairs. At positive depth the original carrier
itself is a closed proper subtree and is not a selector. C045 therefore
does not apply directly. These are distinct finite types of unbounded
size. No mixed iteration is needed or inferred from the separate pairs.

### What remains

The necessary condition is not known to be sufficient. A full recursor
at U only specifies what happens on C p. To get the proposed split,
one needs a constructor accepting an arbitrary t:T(U) with the decoder
recovering t[A] s for every s. In particular the ordinary calculation
above cannot simply be reversed. The joint carrier still has an unsafe
negative binder. The preceding fixed-constructor argument does not
exclude other choices there. No witness for arbitrary U or proof
excluding all U has been found.
