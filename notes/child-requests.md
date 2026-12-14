# How many children can use the same argument?

17-RIGID · 14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7711124737). Branch from f70cb038beb0a8133678ed0653c73e7f0bdad1c6 with [FamilyPrices](family-prices.md) and main 1693293. [Source question](../research/problem.md).

## Result

Give one request to each of three children. Now give the first
child no request, give the second two and leave the third alone.
An open split needs at least one output for the first input that is
unavailable for the second. If a handler uses only two shared
arguments in the sense below, **every** output for the first
input is still available for the second.

[Lean](../formal/FrontierResearch/ChildRequests/Result.lean) proves this
for arbitrary finite bounds. It applies to a class of programs on
every closed finite carrier. It includes the actual Church constructor
from [FamilyPrices](family-prices.md). A different typed constructor
escapes the restriction and supports iteration. One nested request
then excludes **every** typed decoder for that constructor.

The full problem remains open. [Review](../reviews/child-requests.md) · [Checks](../results/child-requests/checks.md)

## Route before formalization

1. Take the H of C100 and an arbitrary closed finite carrier T. Ask a single handler to read the first map f : B→T at k identical observations with empty input. Each child has a single request in its outermost slot and some common result. At an arrow slot use an arbitrary term request. At a universal use a type label. Use empty outer and handler type demands. Ignore the other map and the payload.
2. Alter only the grouping of two requests. Give one child no request and give another two. On the original observation there are k ones. On the altered observation there are k−2 ones, a zero and a two. Each trace for a split must be available exclusively for the original singleton. Therefore an encoder must distinguish the grouping at each k ≥ 2 in every web with the stated data.
3. In a handler let a program use f through n functions λb.(f b)[Uᵢ] or λb.(f b) vᵢ, according to the first slot of T. Choose the type or term arguments outside the individual function calls. Each can vary with the enclosing environment. Subsequent computation can use them any number of times. Try to show that for k > n the first observation can always be replaced by the second at exactly the same cost. Work in an arbitrary commutative cost monoid to include arbitrary enclosing binders. Keep addition of occurrences separate from the argument slot of each occurrence.
4. Test whether this implication survives arbitrary further computation and repeated uses, allowing the marked input in earlier phases. Seek a sufficient syntactic criterion on whole programs and apply C117 and the actual C100 open equation. Test the hypothesis at a genuine typed Church constructor. Look for a typed escape using a separate argument chosen at each invocation and check whether k distinct arguments can actually distinguish k children.
5. Keep the exclusion separate from the unrestricted lower bound. In particular, a bound on the number of written function calls does not directly give a bound on the number of different semantic arguments. Review quantifiers independently. Compile in Lean, audit all local declarations, replay in the kernel, run repository checks and reproduce on a clean revision. Push verified milestones only to the named branch and link them in the issue for the coordinator.

## A test outside the restriction

The shared-argument implication now compiles through Church. For a sharper control try

    M = ∀A.(∀X.(X→A)→H(X)→A)→A
    N = ∀Y.(∀X.(X→M)→H(X)→Y)→Y
    π t = ΛA.λg.t[A] (ΛX.λr p.g[X] (λx.(r x)[A] g) p)
    e p = ΛY.λh.h[N] π p
    ι m = ΛY.λh.m[Y] (ΛX.λr p.p[Y] (ΛB.λf u s.u (s[I] id)))
    d t = t[H(N)] (ΛX.λr.H(ι ∘ r))

Check genuine iteration via π. Check that each exposed child with any type demands and no handler requests is recovered at its exact token, for any number of children, including both distributions. Try to prove unique input cost at the chosen outputs. Test a supplied child at N demanding an outer label 0 and one call of its handler. The call asks the first map for an M token demanding label 1 and no handler. Then π should force both labels under one binder. Offer them separately and make both answer predicates empty. The child should fail at N, while everything observed through π passes at M. Test whether this excludes every decoder of e despite the positive control. Keep arbitrary other encoders at N separate.

## Statement and proof

Use the body from [C100](../research/claims/C100.md).

    P(B) = ∀Z.Z→B
    H(T) = ∀A.(∀B.(B→T)→(B→A)→P(B)→A)→A

The carrier T and both programs are closed. If e : H(T)→T and
a full recursor satisfy the open law, C100 gives a typed d : T→H(T)
with d(e p) =βη p for a variable p. We use just this implication.

In the [C117 semantics](../research/claims/C117.md) a token at
an arrow carries a multiset of input requests and a return. A token
at a universal carries a multiset of labels and a return. Write
`table e q l` for the entry at output q with input multiset l.
A trace from p to q uses [p] at q. The decoder must have a row
returning p using [q] plus auxiliary tokens available with zero
input. The open inverse supplies at least one such trace per p.
At each of these outputs the only possible multiset is [p].

Take any such web, a slot (term or type), an argument token or
label, one child return and one overall return. The two H inputs
have empty type demands, one handler with the overall return and
no use of the second map or the payload. Each use of the first map
f : B→T ignores its B argument. At the chosen slot the children
ask for the same argument once each in the first input. In the
second use k−2 single requests, one empty and one double. Each
position is a separate child, even when the tokens coincide.
[Input](../formal/FrontierResearch/ChildRequests/Input.lean)
proves the bags distinct and obtains the required trace for the
first input. Subtraction truncates at zero. The redistribution
preserves the number of children only for k ≥ 2.

### What counts as a shared argument

[Uses](../formal/FrontierResearch/ChildRequests/Syntax.lean) marks
the variable p in e p. It permits a use

    p[A] (ΛB.λf. u (λb.(f b)[U₁]) ... (λb.(f b)[Uₘ]))

or the form with term arguments vᵢ instead of Uᵢ. Fix the mode
throughout the derivation. Require m ≤ n at each such read.
The continuation u and arguments are chosen in the context with B,
before f or b. They can depend on the surrounding context. In u and
each term argument, uses of p must satisfy the same criterion. Other
variables, application, instantiation and both kinds of abstraction
compose freely. Conversion in the repository's raw βη relation is
allowed at each step. The endpoints used for an open split are typed.
This is a sufficient condition on the syntax. A written call elsewhere
can take a different argument each time it runs.

[Port](../formal/FrontierResearch/ChildRequests/Port.lean) studies
one supplied function. With k identical demands on f, the k results
of this function must be identical and the argument value must
supply k singleton requests in total. For k ≥ 2 use the same
supplies, assigning two to one call and none to another. Commutativity
preserves the total in every other cost coordinate. No deterministic
choice of a supply is assumed.

[Capacity](../formal/FrontierResearch/ChildRequests/Capacity.lean)
adds these bounds under application. Each summand of a homogeneous
multiset is homogeneous. If k exceeds the sum, some part exceeds
its own bound. Change just that part. Thus even if u uses a supplied
function many times, the list of m functions still has bound m.
[Transport](../formal/FrontierResearch/ChildRequests/Transport.lean)
lifts the implication through the entire derivation, including
repeated reads. The marked input has the same fixed cost on both
sides. Fresh binders append zero to that cost.
[Table](../formal/FrontierResearch/ChildRequests/Table.lean) assigns
one singleton cost to each use of p. At total singleton cost the
input bag must have exactly one element. For k > n every q with
the first singleton therefore works with the second. Taking k = n+2
contradicts the necessary trace. The actual
[Church encoder](../formal/FrontierResearch/ChildRequests/Church.lean)
has bound one by conversion, giving this implication for every k ≥ 2.

### A constructor outside both modes

Use the [typed terms](../formal/FrontierResearch/ChildRequests/Package.lean)
in the second plan. The iterator runs π at the supplied result and
step. Its equation holds with the step, result type and payload free.
At output q the [exact table](../formal/FrontierResearch/ChildRequests/Store.lean)
of e has input multiset l precisely when q asks for one handler,
that handler asks for some multiset j of π requests and exactly l
in its H slot, and both return the same token. Both type demands
are empty. The whole j must be available from π at zero cost.
Consequently every input has a private output by taking j empty.
This alone puts e outside both finite bounds.

Now allow any type demand on a child and no demand on its handler.
Both π and ι transmit this token unchanged. Put one identity request
on the map for each child. The [action on H](../formal/FrontierResearch/ChildRequests/Quiet.lean)
collects these requests in j. It supplies the decoder row at the
matching output, with no auxiliaries. [Recovery](../formal/FrontierResearch/ChildRequests/Recovery.lean)
handles both distributions for every k and every label, with
child return of the form `skip z`. It even allows a different type
demand on each child. These are semantic observations.

### A single failure for all decoders

Choose any distinct labels i,j and any token z. Use one child t.
It asks for i and one call of the handler. This call asks for the
map X→M once, with empty input and result m. It ignores H(X).
The token m asks for j and ignores its step. All final returns are z.
Let p be the H input reading just t as above.

Allow every answer predicate at each set of labels that does
not contain both i and j. This includes every predicate at the
empty set, as required for compound instantiation. At label j
choose the empty predicate. Then m fails M. Hence the handler
call passes at every X, because its required map fails. At i the
empty predicate now rejects t at N. [Test](../formal/FrontierResearch/ChildRequests/Test.lean)
proves that p at H(N) reads exactly t at N, so p also fails.

In π, the step must instantiate the returned M at the same type
as the outer N. If this type offers i it cannot offer j. To see
why the step cannot silently ignore its map, charge the required
map use one singleton. The expression (r x)[A] then has no result.
The function supplied to g cannot contribute that singleton.
All other sources have cost zero. [Two](../formal/FrontierResearch/ChildRequests/Two.lean)
proves the contradiction even when g ignores the function.
[Menu](../formal/FrontierResearch/ChildRequests/Menu.lean) concludes
that every π request passes as a map into M from the predicate {t}.

For any encoder output at [p], choose X = {t} at the empty label
set of the requested handler. Every map request passes. The
H(X) request also passes, since it reads t. The output thus passes
N under this policy. Any auxiliary outputs of e pass by typing
at empty input. A typed decoder recovering p even once would make
p pass, a contradiction. This argument covers every typed decoder
for e. It leaves other constructors at N open.

**Next question.** Can an arbitrary typed map N→M keep the nested
observations separate when substituted for π in this constructor?
