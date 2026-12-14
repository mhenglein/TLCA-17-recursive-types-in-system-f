# Can one function answer both requests?

14 December 2026 · 17-ARBITRARY · A126 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7706006650) · proof base 9259a95c37e540fed0fb805946eae41fb67a883f

## Route before implementation

Test the two alternatives in [C121](address-prices.md) by requiring a relation across **all pairs** of demands of the same function. Use two webs w,v. Choose a relation R on their term tokens and a relation L on type labels. Require

    R(roll(D,p),roll(E,q)) iff (all pairs of D,E are related) implies R(p,q).

Impose this for both slots, using R between term demands and L between type demands. A bag on one side can be empty. No reflexivity, symmetry, transitivity or typing is required. Prove the fundamental property for interpreting the same raw term in related environments. At an abstraction offer exactly the demanded sets to the two sides, checking every cross pair. At a compound type argument the tags on both sides are empty.

Given **any two traces of the same programs**, seek equivalence between R of the inputs and R of the outputs. For the reverse direction use the two decoder table entries. Every cross pair involving at least one zero-cost auxiliary request is related by applying the fundamental property to the encoder. The two input bags on this comparison have at least one empty side. This must also work when the traces are identical.

### Falsification on the forest

Construct R on the C120 forest by reading both spines in parallel, advancing each until both are stationary. In particular take a relation that is false at all terminal pairs, with L relating only a chosen label k to itself. Check that any term token compared with a leaf gives false. Term and type equations must both hold even when one member of a pair is stationary.

The source node has outer label k, a single handler with label u different from k, and a final leaf. Its self-comparison should fail since the handler compares vacuously. On the proposed output with empty type demand consider the first request, taking a token with label i different from k and returning an arbitrary address a. The second request takes a token with label k and returns a leaf. These two inputs are related since i cannot match k. But a cannot be related to the final leaf. Thus this one cross pair should already force self-comparison of the whole output to pass, regardless of other demands. If sound this excludes every intermediate address in the two proposals, without independence or syntax restrictions on a.

### The general obstacle

Can extra term structure on both result tokens avoid this argument? Seek a condition at every slot on the result spine, allowing arbitrary additional type and term slots. Check whether a two-request trace with a more complicated final address is possible at all. The long-term aim is a restriction on arbitrary representations. The two actual recovery programs must satisfy the new test on their own types.

## Result

[C122](../research/claims/C122.md) gives the proposed comparison including the auxiliary requests. It excludes **every** intermediate address in the diagram with a leaf on the second return. Two structured returns together withstand every such comparison. The distinction applies before any assumption about the types of the programs.

### Compare two traces

A [reading](../formal/FrontierResearch/PairedTraces/Pairs.lean) uses arbitrary webs, possibly different, with the two laws in the plan. In a related pair of environments, all pairs of offers at each variable must be related. Costs in this condition are unrestricted. The [fundamental property](../formal/FrontierResearch/PairedTraces/Raw.lean) is induction on a single raw term run on both sides. The application rule combines the comparison on the function with the relatedness of every pair in the demands paid for by the argument. In the reverse step at an abstraction the complete bags can be offered at zero. At type application the type operand is the same on both sides. Only a variable can supply a nonempty bag.

If the inputs to two traces of e,d compare, apply this result to e at both singletons. Conversely suppose the distinguished outputs compare. Apply the same result to d at the two whole bags. A member of either bag is distinguished or has an encoder entry at the empty bag. In every comparison involving the latter use e again. Its own two demand bags have at least one empty side, hence all pairs there compare. The argument needs existence of the auxiliary entries even if there are repeated requests. This proves equivalence for two arbitrary traces. The [applications to splits](../formal/FrontierResearch/PairedTraces/Result.lean) take the injection of C117 once, before choosing the other web, reading or second trace. Both recovery examples pass on their own splits.

### Read one trace twice

Use the C120 forest. [Read](../formal/FrontierResearch/PairedTraces/Read.lean) the term slots together until the left index is stationary and then the type slots in the same way. A stationary left slot has no demands, so no pair remains to check there. The right index can move. Its movement in that slot no longer affects the answer. To interchange a type step and a term step exchange two implication premises. The terminal test on the primitive names and the relation between type labels are arbitrary.

Take the constantly false terminal test and let only k compare with k. A leaf on the left never compares. At the input N(p) of C120 take outer label k, handler label u different from k, outer result a leaf y and arbitrary handler result x and child p. N(p) fails comparison with itself. Indeed the outer labels match, the handler compares vacuously, and the leaves fail. This failure is preserved at every result reached by projecting either slot any number of times. At every such point all [term demands](../formal/FrontierResearch/PairedTraces/Spine.lean) must compare with each other and every type demand must be k.

In particular consider two requests at any one of those term slots of a proposed output. Each request has a single input guarded by a single type label. If either label differs from k, the two inputs compare vacuously. Hence the returns must compare. [This excludes](../formal/FrontierResearch/PairedTraces/Block.lean) a leaf return on either side. It also excludes two returns obtained by sending a leaf and an arbitrary token through traces of the same pair of auxiliary programs. In C121 this rules out both proposals, and indeed any first return whatsoever, since the second is a leaf. The last result of the output itself need not be a leaf.

### What two projections can do

Write [a]b for one term demand a with result b, and _b for an empty term demand with result b. Define

    A(p) = [ _([p]p) ]p
    B(y) = [ [y] (_y) ]y.

At the output of the diagram return A(p) on input p and B(y) on input N(A(p)). The final result is B(y), and the outer type bag is empty.

For each of A and B alone the [comparison](../formal/FrontierResearch/PairedTraces/Fields.lean) reduces to the original comparison. The additional implication premise has the form P → P. Across A and B, the two empty slots are at different positions. The comparison of the selector demands reduces to the comparison of p with y. Thus the comparison of the returns is always true, in **both directions**. Across two instances of the whole diagram the four pairs of requests reduce to just one nontrivial condition. Write S for the comparison of N(p) with N′(p′), and Y for that of the two outer results. The [output comparison](../formal/FrontierResearch/PairedTraces/Compare.lean) is

    (S → Y) → Y.

It is equivalent to S because S has the form of two implications ending in Y. Given the two premises to establish S, supply the function evaluating its argument on those premises. This works on arbitrary webs, for arbitrary layer bags and child tokens. The two instances can undergo independent C120 maps.

The images of A(p) and B(y) remain distinct since a projection of their selector demands gives the empty bag and a singleton. For p the initial token of C120 and singleton layer labels, the [prior unary tests](../formal/FrontierResearch/PairedTraces/Survive.lean) also agree after every map. Each of A and B preserves its own raw price set by the identity (P ⊸ P) ⊸ P = P, and the typed tests use distinctness.

### An ordinary check with raw programs

Write N as above. Let π₁,π₂ be the ordinary projections λa b.a and λa b.b. Take any closed type O. For a term map m write

    M(m,z) = ΛC.λq.z[C] (ΛX.λj r v.q[X] (λt.m(j t)) r v).

With types on term binders suppressed consider the raw terms

    E z = ΛB.λh.h (M(h,z))
    G a = λl.l (M(λb.b π₂,a)) a
    D c = c[O] G π₁.

Then D(E z) reduces to M(λb.b π₂,M(G,z)), hence to z by βη. The first projection chooses the transformed outer layer. The second projection selects the unchanged child. On the displayed diagram G uses its argument at N(A(p)) through the first branch and at p through the second. The demands for its selector are exactly [y] (_y) and _([p]p) respectively. This is an ordinary raw calculation. The Lean field comparison does not require these programs.

The critical missing typing in E is h applied directly to the child. With J = ∀Y.(H(Y)→Y)→Y the child has type J, whereas h expects H(B). An **individual initial token** can traverse a typed replacement. Put I = ∀Z.Z→Z, let id be its identity inhabitant, and use

    L_B n = ΛC.λq:S(B,C). n[C] (λw:H(C). w[C] (ΛX.λj r v.j (v[I] id))).

Here S(B,C) is the handler of H(B) at C. The term L_B maps J to H(B). Replace m in M(m,z) in E by λn.h(L_B n). At the initial token with empty term demand the new fold argument is unused and the variable type argument C passes the original type demand. This calculation gives no identity on a child with an arbitrary demand on its fold argument. Nor does it type D at J→H(J).

Can arbitrarily many nested, independently demanded handlers pass through the same typed programs? Any argument from the earlier retained observations must account for the two projections, even when the programs are fixed. The original problem is open.
