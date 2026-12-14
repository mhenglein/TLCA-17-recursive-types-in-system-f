# Linking a carrier match to a later argument

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7704391458) · [Proof](../formal/FrontierResearch/LinkedCalls/Result.lean) · [Checks](../results/linked-calls/checks.md) · [Review](../reviews/linked-calls.md)

**One argument after the carrier match must fail tests of unbounded size.**
This is a necessary condition with explicit alternatives for proper matches.
A checked iterator separates it from the [earlier two conditions](bound-arguments.md).
A second iterator satisfies even the new semantic condition with no nested match.
The full [problem](../research/problem.md) remains open.

## Plan before implementation

Start with a failed test of the value of the constructor applied to bottom.
Use an arbitrary closed carrier and the full open Mendler equation.
Follow a neutral function until an unsafe type application prevents the
ordinary typing argument. Pick a fresh test type after fixing the assignments
at a later application. Test just its argument with the two interpretations
from BoundArguments. In this way a polymorphic call in a sibling argument
cannot repair the failure.

For a closed result, follow arrows and quantifiers down to the binder of
the result variable. Put the single-tag test at that binder. A compound
operand ending in its own bound variable should inherit this test after
substitution. Account separately for an operand ending in a free variable,
and for proper matches in the recursor.

Check the new condition on the C032 example and on separated calls. Then
test whether the argument can be repeated on a smaller term. Keep that
question separate from the necessary condition. Use the existing checked
Form premise throughout.

## Exact statement

Work in the [source setting](../sources/diagonal.md). Let N be any finite
closed System F type. Assume the following closed typed programs and open
term and type βη equation, with Y, g and p independent.

    c : F(N) → N
    r : ∀Y.(∀X.(X→N)→(X→Y)→F(X)→Y)→N→Y
    r[Y] g (c p) =βη g[N] id (r[Y] g) p

Lean uses the two typed endpoints and the raw conversion of
`Algebra.Law`. It even permits an independent constructor input and step
body. Assume the displayed constructor, or the representative under
consideration, has a [Form](../formal/FrontierResearch/BoundArguments/Syntax.lean)
derivation. Neutral terms start with a variable and use term or type
application. Full arguments are introduced by lambda or type abstraction,
or neutral at a type variable. The oldest term variable may occur directly
at any type. The proof uses that exception only with the input set to bottom.

At f[A], read the local type ∀X.B of f. An unsafe binder has a spine
domain in B with a negative occurrence of X measured from the domain's
root. A match has nonvariable A and some legal closed assignment making A
equal to N. A proper match also has A different from N before substitution.
Trace the result of A through arrow results and universal bodies. Its
last variable is internal if bound on this path in A.

[necessary](../formal/FrontierResearch/LinkedCalls/Result.lean) gives one
or more of the following alternatives.

1. An application f x in c satisfies the semantic condition below.
2. An unsafe match in c ends in a free variable of its operand.
3. An unsafe proper match occurs in r.

The second case is necessarily proper. It disappears for N of the form
∀D.B ending in D, even if N has closed proper subtrees. For a rigid N,
every match is literal, so only the first case remains. This includes
every N with no closed proper syntactic subtree. No condition on the signs
of the carrier binders is required. The law transports to any pair of
typed convertible representatives by [change](../formal/FrontierResearch/BoundArguments/Together.lean).
The theorem applies afresh when the chosen constructor has the stated form.

## What one application witnesses

Use [the two tests](../formal/FrontierResearch/BoundArguments/Sides.lean)
P (strong) and Q (weak) around the ordinary interpretation J. A private
type i restricts just the choices at i on the weak side. The two sides
switch at each arrow input. P implies J, which implies Q. The assignment
includes types, their predicates and the values of the term variables.

At one fixed application f x there are fixed assignments, a type A of x
and a function type A→B of f. All variables pass J, and the input is bottom.
The [path](../formal/FrontierResearch/LinkedCalls/Path.lean) traces f back
through the function of each application to an unsafe occurrence h[S].
Its S equals N under this very type assignment. The function h passes J.
From h[S] through f every intermediate value fails J, and each residual
type fails the negative Probes.check. The argument x passes J but f x
fails J. The type A fails the positive Probes.check.

For every width threshold, some closed rigid i different from N and absent
from the current type assignment exceeds it. For that same i, f passes Q,
x fails P and f x fails Q. Width counts arrows on the result path. The
choice of i can change. The application, the assignment, and the path stay
fixed. This is a graph test, with arbitrary passing values available to
the enclosing binders. It does not claim that a particular reduction of
the source term visits this site.

In x one also finds a type application u[Z]. The variable Z is bound
inside x and the body of u's universal uses its bound variable positively
at least once. The head of u is a term variable bound inside x, or its
function path already contains a carrier match. These binder counts start
at zero on entry to x. This last occurrence is a syntactic witness.
The theorem does not trace every private failure to that very occurrence.

## Proof

* [Marker](../formal/FrontierResearch/LinkedCalls/Marker.lean) follows the
  result of a type, ignoring arguments until it reaches the binder of its
  final variable. At that binder the graph returns the distinguished high
  value at i and bottom at other codes. Every closed type has such a
  binder. Substitution preserves this graph when the operand's result
  variable is internal.
* [Policy](../formal/FrontierResearch/LinkedCalls/Policy.lean) at N allows
  any candidate containing w = c applied to bottom, the high value, or
  one such marker for any fresh i. Other labels have every choice. The
  private restriction at i keeps only the total candidate. Its Q test
  accepts the marker. J at N rejects each marker by taking the bottom-only
  candidate at i. If J admitted w and r had no unsafe proper match, r
  would pass too. The [exact record](../formal/FrontierResearch/ArbitraryCarrier/Cut.lean)
  would force an allowed predicate omitting w with all its closed members
  passing J. Each remaining alternative supplies a rejected closed member.
  This is where the actual first map and the recursive call both matter.
* [Apply](../formal/FrontierResearch/LinkedCalls/Apply.lean) handles a
  private type application. A wide rigid i cannot arise from a smaller
  compound operand. For a variable hitting i, monotonicity works if the
  body uses its variable only negatively. For an unsafe compound hitting
  N use the preserved marker. At a safe binder intersect two tests enlarged
  by w and by the high value. They differ by ordinary typing of c.
* [Argument](../formal/FrontierResearch/LinkedCalls/Argument.lean) proves
  that absence of the indicated local call gives P for the argument at
  every sufficiently wide private i. Outer variables retain J and local
  ones have Q. This argument assumes the second alternative is absent.
* [Failure](../formal/FrontierResearch/LinkedCalls/Failure.lean) maintains
  eventual Q at neutral heads when no witness exists. At a type
  application the preceding assignment avoids i. At f x, either J holds
  or there is a path of failures through f. If Q fails for f x at
  unbounded widths, choose each width beyond the threshold for Q of f.
  Then P fails at x. Recovery from J would work at a passing positive
  type. The argument lemma would work in the absence of a local call.
  Together these give the full witness, a contradiction.
* [Result](../formal/FrontierResearch/LinkedCalls/Result.lean) uses J for
  introductions, extending the finite bound on assigned widths. At an
  atomic result take any sufficiently wide private type. Q there is J.
  Thus absence of every alternative would put w in J, contradicting the
  policy argument.

## Two tests on actual programs

[Separate](../formal/FrontierResearch/LinkedCalls/Separate.lean) takes

    L(D) = ∀B.(∀Y.(D→Y)→Y)→B→B
    K(D) = L(D)→∀X.(X→D)→X→D
    N    = ∀D.K(D)→D.

The constructor calls h with the field `ΛB.λz b.z[B] (λd.b)`, then
instantiates the result at N. In the recursive argument the analogous
field just returns b. Lean checks both earlier sites, absence of a linked
pair, the exact iterator equation for the identity body and an inhabitant
of the full recursor type. Consequently no choice of r works with this
constructor, even allowing a separate step body.

[Control](../formal/FrontierResearch/LinkedCalls/Control.lean) uses the
[C032](../research/claims/C032.md) type. Here h[N] receives the field
`ΛB.λb x.x[B] (constant b)`. A single such field can inspect every private
marker. [Mixed](../formal/FrontierResearch/LinkedCalls/Mixed.lean) takes
one recording handler. Its answer predicate excludes precisely the record
of the actual tag, field, recursive function and bottom. At any marker
the field produces the high value on an input that should give bottom.
A candidate containing w would instead fail the recursive test. Hence
the handler passes while w fails, even with the infinite menu.

Expanding the constructor by η gives the exact checked Form. This new
constructor satisfies the iterator equation and the full semantic witness.
No argument after any matching call contains a second unsafe match.
[C033](../research/claims/C033.md) independently excludes the full
recursor. Thus a descent based on the witness alone fails.

**Next question.** Can the identity map in the full law force failure
for a test value that agrees with every constant handler yet differs
on one handler that uses its recursive argument? That would bypass the
specific single-field lookup in the second control.
