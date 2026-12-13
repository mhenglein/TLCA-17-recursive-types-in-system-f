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
