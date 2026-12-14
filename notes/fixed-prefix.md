# The earlier inputs stay fixed

14 December 2026 · 17-AV · [Issue 83](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/83)

**Theorem.** Fix the [same constructor Cₘ and reply context](cofinal.md#the-exact-setting), with P X = ∀Z.Z→X. Suppose a typed closed R satisfies the full open equation

    R[Y] s (Cₘ p) =βη s[N] id (R[Y] s) p.

For every [admissible lower sample](../formal/FrontierResearch/Layered/Admission.lean) W, there must be a single choice of

* descriptions d,B for the first two types A,B and their lower tags, and
* passing lower values of k,l,g,f,h,p with **p = ⊥**,

such that for **every** t with d ≠ t⁺, one can extend this choice to a passing environment for ΓD where D has description t⁺ and tag 1, and m has graph value W. Here t names S and t⁺ names S→trees. The remaining description and tag for Z and the values n,z,a,b,l' may depend on t. The order of quantifiers in this statement allows the earlier inputs to depend on W. A sample is a closed nonbottom graph value passing the lower H D test for every such D.

In [the previous condition](reply-arguments.md#a-necessary-condition-for-any-reply), only d had to stay fixed. The new result concerns lower graph values. It does not assert that the open variable p in System F has a bottom term. It gives a necessary condition only.

## Where to choose t

Fix W before entering the [two-level test](reply-functions.md#passing-the-actual-constructor). The [upper policy](layered.md#the-upper-test) uses this W in place of read, with the output of Cₘ on two bottom inputs in place of w. Assume the condition fails for W. Every passing choice of earlier inputs with p = ⊥ then admits a legal t at which **no** passing extension gives W. Show that the constructor output passes the upper test with this W.

The upper predicate for K B = ∀X.(X→B)→P X→B quantifies over **all** permitted choices at X. In particular, for the fixed structural type N, tag 0 and lower description N, an already passing upper k satisfies the implication

    for every t, if the actual view j passes from {⊥, probe(t)} to B
    and the actual input passes P at {⊥, probe(t)},
    then the actual k[N] j p passes B.

Here the corresponding lower arguments must also pass. Lower typing gives this for j and lower p is bottom. In the upper test p is also bottom. The policy permits every one of these predicates, since each contains a probe. The conclusion of the implication is **identical for every t**. The graph application uses the lower tag 0, structural code N and the actual lower and upper term arguments. It does not receive the predicate or t.

The actual view j and both bottom inputs stay fixed. Only the predicate and its proof vary with t. Thus one instance of the implication suffices for a given k. Only the proof that the view passes uses the chosen t. We build neither a new policy nor a graph function that chooses t from earlier arguments. The distinction is between proving that an arbitrary k belongs to a universal type and using the hypothesis that this k already belongs to it. See [the clauses for arrows and universal types](../formal/FrontierResearch/Layered/Policy.lean) and [their use at k](../formal/FrontierResearch/Layered/Exclusion.lean).

1. Start with the lower input ⊥. At the outer handler and its package, receive A,h and then B,f,g,l. At the field receive k. All these lower values pass by the arrow tests. The lower p is still ⊥.
2. Only now is the hidden predicate for the call at k[N] needed. Choose the failing t for this prefix. Use the admitted predicate consisting of bottom and the probe for t. If the direct call hit this probe, the private tag and the injectivity of its stamp would force d = t⁺. Hence it returns bottom. Neither the sample, the world nor the earlier choices change.
3. The view introduces n. In its indirect request the reader introduces Z,z. The query introduces D,a,b,l'. At the only exceptional test, D has description t⁺ and tag 1. Write ζ,s for the earlier environments. The new ones are D :: Z :: ζ for tags and l' :: b :: a :: z :: n :: s for values. Each :: pushes one entry and preserves the previous tail. Hence ζ'(i+2) = ζ(i) and s'(i+5) = s(i) for every i, including the unused tail. Thus the assumed miss applies exactly here. The lower reply differs from W, as required by the response test. All other cases use the previous admission proof unchanged.
4. The output therefore passes. By [admission](../formal/FrontierResearch/Layered/Admission.lean) the policy now respects arbitrary type instances. Each probe fails the upper N test at its own stamp on the lower W and upper bottom. Thus a permitted predicate at N contained in the upper N test on closed values must contain the output. The [exclusion criterion](../formal/FrontierResearch/Layered/Criterion.lean) contradicts the open law by [testing the identity and the recursive call](layered.md#use-the-open-equation). Classical negation yields the order of choices above.

See [the two shifts](../formal/FrontierResearch/Layered/View.lean) and [the resulting theorem](../formal/FrontierResearch/FixedPrefix/Forced.lean). Forgetting the shared inputs recovers the earlier condition.

For the [tree sample F](reply-finite.md#one-handler-for-every-finite-set), this single h must fail the restricted H A test of [one fresh tag](cofinal.md) at every sufficiently large tag. Indeed choose the extension at t = d, allowed by syntactic size. There are at most four tags on its free type variables. Beyond all four, transfer of h would force F to pass, a contradiction. The H A test on h uses only the first description d. This argument fixes one bound from one extension. It does not need a bound on the tags chosen for Z in every extension.

## When the input hides the handler

There is a syntactic consequence. Allow h anywhere inside an argument to a spine headed by p, a sequence of term applications and type instantiations starting at p. Require every free occurrence of h to be inside such an argument. Then **no R satisfies the law**. The same holds up to conversion to a typed reply with this property.

At p = ⊥ every such spine denotes ⊥, regardless of the arguments. Replacing h by ⊥ therefore leaves the value unchanged. This follows by induction on terms, shifting both indices under each term binder. [One fresh tag](cofinal.md) now excludes equality to F. This contradicts the required extension already at t = d. See [the syntactic test](../formal/FrontierResearch/FixedPrefix/Masked.lean).

### A reply outside the earlier certificate

For a reply u and a fresh binder q write

    gate(u) = (p[Z] z)[H D] (λq:Q(H D). u).

Take the [pointwise reply](reply-finite.md#the-limit-and-the-combined-argument) and replace its p by ΛY.λy:Y.n. Use this term for u. The resulting [typed example](../formal/FrontierResearch/FixedPrefix/Example.lean) still gives recovery and iteration on open inputs. It meets the new syntactic test.

To see why the [earlier certificate](cofinal.md#scope-and-sharpness) cannot establish this case, take the old copying environment at A = S = trees. It had n = p = ⊥. Keep n and give p the constant reader returning V, where V at every type applies the supplied handler to ⊥. This passes because bottom passes every argument test. Inside u the replacement reader still denotes ⊥, so u still copies F. Outside u the gate returns u. Thus this gated reply copies F at one legal target, which rules out the earlier certificate. With the forced input p = ⊥ it can never copy F.

### Separating the two tests for one sample

Here is a [second example](../formal/FrontierResearch/FixedPrefix/Separation.lean). Use the sample W(q) = q[1] id id ⊥. It passes H D at every D by choosing D itself at tag 1. For a nonbottom test, take the closed point generated by the ground token and let the package return that point after its tag and three term inputs. W returns the point on this package.

Take u(q) = q[D] id id l'. For every d,t use D at tag 1, give p the same constant reader returning V, and set all other term inputs to ⊥. The lower interpretation supplies exactly tag 1 for q[D], with no separate structural code. Thus q[D] and q[1] act identically on every lower graph package. Then gate(u) copies W. It therefore passes the old condition for this W even if we ask for every d,t. But whenever p = ⊥, gate(u) is ⊥. So it fails the new condition for the **same W**. We have not shown that any reply passes the old condition simultaneously for all samples.

This leaves open the use of h outside such arguments. In particular, can the same h and the other fixed inputs support copies of F as S varies? Only the reply position of Cₘ varies here. Other constructors and the [original problem](../research/problem.md) remain open.
