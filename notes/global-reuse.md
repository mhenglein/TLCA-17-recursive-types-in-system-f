# One closed package to fix and one to distinguish

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7725513478) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1d39ddc4d5734b685f563f0d35756cb9cbdab3c2)

**Informal result.** For the [one-map equation](global-one-map.md),
it suffices to fix one closed package and distinguish it from a
second one, both with the **same** hidden type. Equivalently, one
finite graph observation suffices. These tests require actual closed
System F programs. Existence at any finite carrier remains open.

## First try to reuse an answer

The [shared argument test](global-dispatch.md#a-necessary-shape-for-every-finite-carrier)
suggests iterating choices at many depths. But storing a table
closed under taking children can accept a cycle. On three labelled
vertices give each vertex either failure or one subset of required
children. The empty subset means success. Of 729 tables, 458 have a
set containing the root certified by this local test even though the
root is outside the least solution. Using the intersection of all
sets closed under forming parents repairs this, as in the [general
fixed point test](global-uniform.md#what-a-single-finite-type-can-say-about-the-fixed-point).

[Rebuilding](layer-recovery.md#a-first-map-need-not-stay-at-any-fixed-level)
can also recover trees at unlimited depth if it fixes the children on
**all** raw inputs. Instead give the map just one required input, bottom.
Ask whether returning that map exactly, even elsewhere, forces the
open law. First use syntax to see how little data can suffice.

## Two closed inputs

Fix any closed finite type T. Use fresh X,Y and put

    G(T) = ∀Y.(∀Z.(Z→T)→Y)→Y
    pack[B] f = ΛY.λs.s[B] f
    c : ∀X.(X→T)→T                d : T→G(T)
    O = ∀Z.Z
    a = λx:O.x[T]                 b = λx:O.x[O][T]
    p = pack[O] a                 q = pack[O] b.

For **any** closed typed c,d the following are equivalent, with
equality always explicit System F βη.

1. d (c[X] j) = pack[X] j on free X and j:X→T.
2. d (c[O] a) = p and d (c[O] b) ≠ p.
3. d (c[O] a) = p and d (c[O] b) = q.

In particular we can ask for **any** closed maps e:G(T)→T, d:T→G(T)
whose composite fixes p and separates q from p. Take c[X] j =
e (pack[X] j). Conversely take e w = w[T] c. These transformations
are inverse on the displayed calls. There is no claim on a free w.

By the [translation with an extra argument](global-one-map.md#sufficiency)
this is a sufficient test for the full [recursor question](../research/problem.md)
under the working convention. A solution at the positive body G gives
these programs by [specialization](global-one-map.md#necessity).
The result concerns exactly these inputs. Even many closed examples
chosen otherwise need not force the law.

### Why the first test leaves only two possibilities

Consider **any** term u:G(T) in just X,j. Apply it at fresh Y and
s:∀Z.(Z→T)→Y. Write N for the [β-normal η-short form](diagonal-argument.md#normal-forms)
of u[Y] s. Its head must be s. A call of j needs an argument of type X.
There is no normal term of that atomic type here. The head s can only
end in Y, and a head j would require a strictly smaller such argument.
Thus N = s[B] f with f:B→T, where B can mention X and Y.

Specialize X to O and j to a. On short normal forms this substitution
has a particularly simple implementation.

* At a spine starting with j and at least one argument, replace
  j r by r′[T] and keep the remaining eliminations, specialized too.
  Here r′ is the specialized r. The original r:X was neutral. Its
  head remains neutral by induction, since a bare j has type X→T.
* A bare j becomes λx:O.x[T]. Other heads keep their spines. Use
  capture-free substitution in all the annotations and type arguments.

The result is still β-normal. There is no application left on the new
lambda at a bare j. It is also η-short. The new lambda cannot shorten.
At any old binder, a new final elimination [T] cannot apply to its
bound type variable since T is closed. An old final argument can
specialize to the bound variable only if already that variable.
This holds for either sort, since no replacement produces a bare
variable. Free occurrences of the bound name in the preceding part
survive. In particular replacing j r keeps r. Hence a new η contraction
there would already have been available. This argument works inside
arbitrary higher-order arguments, with bound names chosen fresh.

If the first test holds, then B[O/X] = O and f specializes to a in
short form. Either B = X or B = O. Indeed a proper insertion of O into
a type has strictly greater size than O, and Y is still free.

* A bare j for f requires B = X and gives the open law.
* Otherwise f must be λx:B.v, since only a bare j can turn a neutral
  into a lambda. For v to become x[T], either it was j x, which
  would make f an η redex, or its last elimination was already
  a type application to x. In the latter case B = O since x:X
  cannot be instantiated. Its operand C satisfies C[O/X] = T.
  Already x[C] : C had to have type T before substitution, so C = T.
  This gives the constant p.

Thus u is identically pack[X] j or identically p. The two normal forms
a and b differ by an application even when T contains O. This proves
all three implications by substitution and the dichotomy. The second
test could instead check any distinct closed package, for example with
a different hidden type. The first test alone allows d constantly p
and c constant at a closed inhabitant of T, for example the polymorphic
identity at ∀A.A→A.

## One finite graph observation

Use [numerical tags](tag-test.md#a-model-with-type-arguments). Write
[u] for the principal graph generated by a token u. In a token write
(u → v) for an arrow with the **singleton** requirement u and result v,
and (∗ → v) for an empty requirement. Write o for ground, with [o] the
greatest graph. Give each type introduction and each term head below
its own distinct [private key](../formal/FrontierResearch/Tags/Witness.lean) k.
For a term head with key k put

    M(k) = o → (∗ → k).

The end test of a graph at M(k) supplies greatest then bottom and
asks for k. For each occurrence in a type build a token P recursively.

    P(variable occurrence) = M(fresh key)
    P(A→B)                 = P(A) → P(B)
    P(∀Z.B)                = fresh key → P(B).

Use different keys even at two occurrences of the same type variable.
For j put r = P(X→T). Reserve three more keys b₀,y₀,h. Supply

    X ↦ [b₀]      Y ↦ [y₀]      j ↦ [r]
    s ↦ [b₀ → (r → M(h))].

**One bit.** M(h) belongs to the graph of u[Y] s at this assignment
iff u = pack[X] j. This includes u = d (c[X] j).
All demands are finite and chosen from T before seeing the programs.
Moreover [r] sends bottom to bottom. Give b₀ the sole candidate
{bottom}, y₀ the sole candidate of all closed graphs, and all other
tags including bottom every candidate. These are legal typed inputs
for this test. Thus even a law restricted to maps returning bottom
on the sole required input suffices, provided the returned map is
observed as a whole graph. Checking its value on bottom alone would
miss the observation.

### Proof of the bit test

Use [soundness on raw graphs](../formal/FrontierResearch/Tags/Conversion.lean)
to work with β-normal, η-long terms. Expand the target s[X] j at
its type Y. Its head s has a type argument X and the long expansion
of j. For a variable v of type A the expansion introduces the result
spine of A, then applies v to exactly those fresh variables, expanding
each term argument at its own type. Each term variable heads one node.
Each type argument is a variable. This is a finite tree by descent
to the domains in A. The fresh keys in P name exactly the type
introductions and the heads at the ends of the spines.

When testing a long argument at P(A), each leading abstraction supplies
the principal graph of its singleton demand by [abstraction](../formal/FrontierResearch/Tags/Meaning.lean).
It then tests the body at the remaining token. So each newly introduced
term variable receives a token with one singleton requirement per
expected argument, ending in its own M(k). Each type variable receives
its private tag. The head variables j,s already have that form.

Here is the induction that rules out extra paths to success. Allow
bottom as well as the displayed kinds of assignments. Call a closed
graph proper if it lacks o. Every normal term has proper value in
these environments. For an abstraction apply it to bottom. Its body
has proper value by induction on syntax, whereas greatest applied
to bottom would stay greatest. For a neutral spine, every term
operand has proper value by induction. Type operands are proper too
since compounds give bottom. For a principal head with slots a₁,…,aₙ,
after i applications at graphs w₁,…,wᵢ the entire value is

    [aᵢ₊₁ → … → aₙ → M(k)]   if i ≤ n and each aⱼ ∈ wⱼ for j ≤ i,
    bottom                  otherwise.

Indeed [supply and miss](../formal/FrontierResearch/Tags/Witness.lean)
give equality of graphs for a singleton slot even when a supplied
argument is not principal. After slot n, [M(k)] requires o, absent
from any proper operand. All residuals are proper by their nonempty
first requirement. A bottom head stays bottom. This proves the induction
also for operands that do not match the target.

At a terminal test M(k) the only way to pass is the specified head
with **exactly** its expected number of eliminations.

* Overshooting by one supplies a proper argument to [M] and gives bottom.
* If one slot remains, greatest fills it and bottom kills [M]. If
  more remain, bottom misses the next singleton. Both fail the end test.
* At exact length, a missing requirement gives bottom. Otherwise
  the end test reads just the head's own private key, which must be k.

In particular, although entailment ignores duplicate requirements,
the tested values here are residuals of the specified principal heads
or bottom. They are not arbitrary tokens entailing the answer.
The same head fixes the next elimination sort by typing. A type slot
must use the expected variable since only its tag has the required key.
After each such match the argument types still agree. At a term slot
repeat the argument on the corresponding strictly smaller long subtree,
using the supplied assignments for its introductions. This forces the
entire target up to bound names. Conversely the target passes by direct
application. No completeness theorem for arbitrary graph equalities
is being assumed.

## A finite interface between two searches

Fix T and the keys as above. Write t(z,v) for the raw graph of c
at tag z and map v. Write D(w) for d applied to w, then [y₀] and
the displayed graph of s. For a finite list H write [H] for the union
of the principal graphs of its members. The open equation has a
solution at T iff some H meets both conditions.

1. Some closed typed c has H ⊆ t([b₀],[r]).
2. Some closed typed d has M(h) ∈ D([H]).

Here the inclusion means membership of each listed token. Indeed
[application](../formal/FrontierResearch/Tags/Meaning.lean) is monotone.
The two conditions therefore give the bit test. Conversely a solution
hits the bit, and the first application of d in that hit uses some
finite list from t([b₀],[r]). The remaining two applications keep
their witnesses if just that list is supplied. Thus the searches may
choose the two programs independently for a given H.

Every successful H then obeys, for **all** closed graphs z,v,

    H ⊆ t(z,v)   iff   b₀ ∈ z and r ∈ v.

Right to left is monotonicity. Left to right follows from condition
2 and the open conversion on arbitrary raw inputs. The result must
be s applied to z and v, which only passes on those two demands.
So H cannot be empty. No bound on its size or reduction to a single
token is assumed.

## Tests and gap

Run `python3.12 -B experiments/global-feedback/reuse.py`.
[The script](../experiments/global-feedback/reuse.py) evaluates graph
applications independently of the repository's syntactic normalizer.
The closed inputs and graph test agree with open conversion in the
following bounded checks. All 201 closed types of size at most seven
(counting variables, arrows and quantifiers) give 402 successes among
1,471 variants. Of 1,446 Boolean trees of depth at most three, only
the ordered call on the two arguments succeeds. Sharing a head key
accepts a swap and sharing a type key accepts a duplicated type argument.
Two closed program pairs fail in opposite ways on a and a constant
map. These checks support the informal proofs. They do not enumerate
all programs or test the existence of H.

The open step is to factor through **the same** T while preserving the
first package and distinguishing the second, or to rule out every such
factorization. The tests do not bound T, c or d.
