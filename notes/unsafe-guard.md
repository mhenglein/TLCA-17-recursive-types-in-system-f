# An increasing chain of typed constructor outputs defeats exact closure

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · base deff940ad87dfbfa9c63485da4499af9533a0584 · ordinary proof, no Lean check

## Target and proposed route

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about Mendler recursive types. Use the [source comparison](../sources/diagonal.md) and [C031](../research/claims/C031.md). For a positive source body F and a finite closed carrier N the test seeks closed explicit System F programs

    c : F(N) → N
    r : ∀Y.(∀X.(X→N)→(X→Y)→F(X)→Y)→N→Y
    r[Y] g (c p) =βη g[N] id_N (r[Y] g) p

with the last equation in the open context of Y, g and p, using raw term and type βη. A uniform exclusion should allow every such pair and unrestricted type applications. The result below refutes a proof method. It assumes no equation and provides no pair satisfying it.

Try to solve simultaneous exact equations at N and all detached closed proper subtrees. Then type c and r in the same policy, derive membership of w = c bottom, and apply the [self-child test](../formal/FrontierResearch/ProperSubtree/Law.lean). This bypasses transfer across unsafe binders. The obstruction occurs when trying to solve the equations by requiring closure under increasing unions, even just at N.

## What exactness would buy

Use [structural codes](../formal/FrontierResearch/Diagonal/Code.lean) and the [C039 semantics](proper-subtree.md). Work on entailment-closed token sets. Candidates contain bottom (the empty set). Arrows test every closed passing input. Universals test every closed type tag and every candidate allowed there, applying the value to the tag code. Write J(T) for the resulting interpretation of a closed type in one fixed policy.

Let S consist of N and all its detached closed proper subtrees. At each T in S allow only Q(T), with Q(T) = J(T) on closed values. Elsewhere allow all candidates. These are simultaneous equations, not definitions by induction.

Every actual instance is then admitted. For a pattern A with a closed assignment yielding T in S, each used free variable fills either the whole tree or a detached closed subtree of T, hence a member of S. Its assigned predicate agrees with the interpretation of that filling. Induction on A gives equality on closed values. Applications of closed functions to closed inputs are closed, so both sides of each arrow use identical tests. Under a binder extend both environments by the same arbitrary allowed tag and predicate. Bound variables stay fixed and inserted closed types ignore the extension. For example, in ∀D.∀B.(Z→D)→B→Z with Z filled by I = ∀X.X→X, the same exact I predicate works at both signs. Replacing Z by a surrounding D through closed assignment is impossible. Outside S admission is automatic.

Thus ordinary typing gives w in Q(N) before testing the step. At tag N the recursive argument passes on w directly. At a fresh result tag outside finite S choose the accessibility predicate. The probe returns bottom on failure and grows the recursive output on success. The identity fires, so the equation forces an accessible value equal to its own growth. This conditional argument uses no safety test and needs no assumption about w to establish typing. Existence of the predicates is the missing premise.

## Obstruction independent of all other policy choices

More generally take **any** policy admitting the [accessibility candidate](../formal/FrontierResearch/Diagonal/Test.lean) at one closed tag R. No closure assumptions on the other candidates are needed. Write G for the closed semantic abstraction of grow, which makes a marked node with constant child. Its finite dependence and closedness follow from the pack and constant abstractions used in that file. G preserves accessibility by builds.

Put b₀ = bottom and bₙ₊₁ = G bₙ. These closed values increase by monotonicity. Their union b is closed and G b = b. Indeed each output token uses only finitely many input tokens, all present together at some stage. The reverse inclusion follows by monotonicity and b₀ empty. Thus b fails accessibility by noFix, although every bₙ passes. Equivalently the [edge](../formal/FrontierResearch/Height/Tree.lean) from b to itself uses index zero and bottom.

For **any** well-scoped K(D) with no other free variables take

    N = ∀D.(D→D)→K(D)→D.

For F(X) = X use the closed constructors, one per natural n,

    cₙ = λp:N. ΛD. λh:D→D. λk:K(D). hⁿ (p[D] h k).

Here h⁰ z = z and hⁿ⁺¹ z = h (hⁿ z). The sole type application in the body uses the bound variable D. Let wₙ be the semantic application of cₙ to bottom. At raw arguments t,h,k its abstraction body is hⁿ bottom because bottom applied to anything is bottom. In particular the sequence increases **as token sets**, not only on passing tests. For every raw h the iterates increase from bottom by monotonicity of application. Each nested [absD](../formal/FrontierResearch/Tags/Meaning.lean) preserves pointwise inclusion by evaluating at the hull of the token domain. Closedness follows from the model interpretation of terms.

Each wₙ passes J(N) directly. For every allowed candidate A at any D, a passing closed h preserves A on closed inputs, so hⁿ bottom belongs to A. No property of k is needed. But w = ⋃ₙ wₙ fails J(N). Test at R with accessibility, h = G and k = bottom, which passes K(R) by structural induction. Application at fixed inputs commutes with unions since each output token uses a single function token. Hence w[R] G bottom = b.

Consequently **no increasing-union-closed predicate can lie between {wₙ | n ≥ 0} and J(N)**. This holds separately for each policy, even one chosen after inspecting a program. In particular no exact solution with chain closure at N exists. A simultaneous lower and upper construction also fails if its lower bound contains this chain, is chain closed and sits inside J(N), or if a chain-closed upper bound containing J(N) must eventually equal it. The argument does not require all outputs of a single constructor to form this chain.

## Controls and limits

- K(D) = D gives Church numerals. The unsafe binder here is the outer positive one. This already defeats chain closure at a numeral component under the same fresh test, even though C031 excludes this carrier by another route.
- Take K(D) = ∀X.(X→X)→X→D→X. Its binder is negative in N and unsafe because the first domain X→X uses X negatively. There is no detached closed proper subtree. At D false, K(D) is true (it has the term ΛX.λf:X→X.λx:X.λd:D.x), so N is propositionally false. The recursor type is inhabited for F(X) = X by ΛY.λg:Step(Y).λp:N.p[Y] (λy:Y.y) (ΛX.λf:X→X.λx:X.λd:Y.x), where Step(Y) is the displayed handler type. No computation is claimed. This checks a genuine unsafe negative occurrence, although the chain ignores k.
- K(D) = I tests a detached identity. The failure at N leaves the exact identity result of C039 intact. At I the free-tag behavior on a fixed input x is confined to bottom or x under unrestricted free tests. Here the endofunction input permits arbitrarily many iterations.
- Restricting every free candidate to increasing-union-closed sets loses accessibility itself. More generally a chain-closed result containing bottom and preserved by G contains b, so it cannot reject every fixed point of G.

The proof rules out this closure requirement even for a chain of typed outputs. It does not rule out exact predicates without it, a requirement containing only one chosen w, or a different self-child test. No uniform exclusion follows. The next question is whether approximation can recover only values whose cuts all pass, without taking limits of arbitrary increasing chains. Such a proof must distinguish the union above from the approximants it actually uses.

## Follow-up on 13 December 2026 - exactness fails even without limits

Here is a stronger obstruction and a separate chosen-constructor theorem. Keep the model and the original quantifiers above. For the obstruction let

    N = ∀X.X→∀D.(D→D)→K(X,D)→D

for any System F type K with free variables among X,D. Allow accessibility at some fresh tag R. Suppose the **only** allowed candidate at N is Q, equal to J(N) on closed values. The argument also works with several allowed candidates if all agree with J(N) there. Require at least one such candidate. Other tags are unrestricted in the sense that the proof makes no further assumptions on their policies.

Construct the closed semantic value f by nested semantic abstraction over t,x,s,h,k with body

    if t contains key(N) then h (x[code(N)] x [s] h k) else bottom.

Here brackets in the body denote semantic application to the displayed value. This is a positive gate on each output token, not a test for absence. The gate needs one token of t. The remaining expression uses projections, constants and finitely many applications, including duplication of x. Finite supports combine by finite union as in [finAp](../formal/FrontierResearch/Tags/Meaning.lean). The output is closed on closed inputs, so repeated closedAbs and eval give a closed value with the displayed behavior. This is a semantic witness, not a typed System F term.

At exact tags other than N the output is bottom by [hit](../formal/FrontierResearch/Diagonal/Code.lean). At N take any closed x passing Q. Then x passes J(N), so x[N] x passes the remaining universal at this same choice of Q. For any allowed D candidate A, passing h and passing k at K(Q,A), the inner result belongs to A. Applying h preserves A. Thus f passes J(N), hence Q. Now f[N] f [R] G bottom is accessible, and by evaluation equals its own growth. This contradicts noFix. Bottom passes K regardless of variance. No chain or closure condition was used.

The obstruction also applies to K(X,D) = D, where the suffix is the numeral type. It relies on testing the same semantic x as a carrier and an argument. If the guard instead permits predicates containing a chosen w, one cannot infer that an arbitrary such x passes J(N). The next proof exploits that distinction.

## Chosen membership from a direct spine argument

**Ordinary theorem.** Let N be finite and closed. Follow universal bodies and arrow results to the final variable. Call this path the spine. Assume

1. N has no proper subtree closed on its own.
2. Some arrow domain on the spine is a single variable X bound earlier on the spine.
3. At every universal ∀B.S off the spine occurring positively in N, every occurrence it binds is positive in S, counting from the root of S. Absence is allowed. Negative universals have no restriction.

Then for every closed typed constructor c the policy below admits w = c bottom in J(N). For every closed typed r of the required type, the open law fails. Neither program has an instantiation restriction. The proof also works for an independent constructor input since only bottom is supplied. The sign in condition 3 is **positive in S**. Compare the negative sign in [C032](../research/claims/C032.md).

### Policies and probes

Let m count all spine universals. Choose m+1 distinct private closed tags i, different from N and wider than every type argument in c and r, of the form ∀Z.Z→…→Z as in [Supply](../formal/FrontierResearch/Probes/Supply.lean). Each has no detached closed proper subtree. A nonvariable type argument becoming such a tag by closed substitution would have to be literal. Indeed every replaced free occurrence below the root inserts a detached closed proper subtree, even under binders. Width excludes the literal. The same reasoning for N allows only a literal N or a variable. This is where condition 1 enters.

Write H for the greatest value. Fix a closed nonempty e different from H, for example code(I), with observation a = key(I). It lacks ground since ground entails every token and distinct type keys are incomparable. For each private i take the semantic probe vᵢ which abstracts the spine inputs and returns H just when the tag supplied at the selected X binder contains key(i) and the selected direct X argument contains a. Otherwise it returns bottom. These are nested abstractions of a two-token gate, closed and finitely supported as above. The tag and the argument refer to fixed positions, with binders renamed apart.

In the large policy at N allow all candidates containing w or at least one vᵢ. At every other tag allow all candidates. Small policy i keeps that identical guard at N and replaces the tests at i by the sole candidate {bottom}. All other tests stay unchanged. The definition uses the raw denotation w, with no membership premise.

In small policy i, vᵢ passes N. At the selected binder either the tag misses key(i), or the selected argument must be bottom. Thus every complete passing spine returns bottom. Consequently the actual interpretation of literal N is allowed by the guard in this small policy, independently of w. At a variable the assigned candidate is already allowed, at private tags compound matches are impossible, and all remaining compound tags are free. The ordinary [typing induction](../formal/FrontierResearch/Diagonal/Typing.lean) with actual interpretations therefore types c in this policy. Applying to bottom puts w in every small interpretation of N.

### Transfer of this membership

Fix any full spine test in the large policy, including **all** m tag choices, candidates and passing closed term arguments. Pick i unused by these m choices. For the displayed family both X and D can select private tags, so use three, not two. The spine candidates remain legal in small policy i.

For fixed common variable assignments, prove by structural induction off the spine that at positive positions small membership implies large membership, and at negative positions large membership implies small membership. Variables agree. At arrows use the reversed implication on inputs and the forward one on outputs. At negative universals every small test is already a large test, so apply induction at the same candidate. At positive universals common tests work identically. For a missing large test at i with candidate A, first use the small test at i with {bottom}. Apply induction to its body at that same assignment. In the large interpretation enlarge {bottom} to A using condition 3 and [variance](../formal/FrontierResearch/Diagonal/Receiver.lean). The tag code never changes. The induction permits arbitrary shared assignments, even ones that would not be legal choices at the outer binders.

Every spine domain is negative, so all supplied arguments pass in the chosen small test. Its final candidate and semantic output are unchanged. This proves w passes the large interpretation. Choosing i before fixing the whole spine would leave a gap. Internal quantifiers need no bound on their number of tests.

### Recursor and open conversion

Now literal N is allowed by w itself. The same compound check types r in the large policy. Take R distinct from all private tags and N, with accessibility as result candidate. For each i define a fixed observation of a value y by applying y along the spine. At the selected binder use tag i and candidate {bottom,e}. At every other spine binder use R and {bottom}. Supply e at the selected argument and bottom at all other term inputs. These are passing tests. Observe ground at the end. The final candidate is either {bottom,e} or {bottom}, so no passing y at N shows ground. But vᵢ shows it.

Use the [finite step](../formal/FrontierResearch/Probes/Step.lean) with the following changed observations. Fire when the step tag contains key(N) and for every i the observation above succeeds on j vᵢ. Return grow(u w) on firing and bottom otherwise, ignoring the layer. Each observation uses finitely many fixed applications and one token, so the same finite-support and closedness argument applies. At a passing step input, firing forces tag N. Its domain predicate cannot contain any vᵢ since j maps that predicate into J(N). It must contain w, so u w is accessible and the step passes.

Thus r[R] step w is accessible. Interpret the raw open βη equation with p = bottom and this step as g, exactly as in [Call.self](../formal/FrontierResearch/Probes/Call.lean). The identity shows every requested observation, and the literal carrier code fires. The accessible result equals its own growth, a contradiction.

### Extension to a function argument

Condition 2 can be weakened. Some spine domain U need only **end** at an X bound earlier on the main spine. Follow arrow results and universal bodies within U to read its end. To observe its supplied value, apply it down this inner spine with bottom at each arrow and a fixed free tag R with {bottom} at each universal. In small policy i at X tag i the result must be bottom. Replace the direct token test by the same test on this result. Conversely in the large observation with X candidate {bottom,e}, supply at U the constant nested abstraction returning e after all its inner inputs. It passes U for every choice of those inputs since the result is the outer X. This changes neither the main spine count nor transfer. Fixed applications preserve finite dependence. For example replacing the first X domain in the shared control below by X→X removes the direct variable domain and preserves the other hypotheses. This extension concerns membership and exclusion only.

### Shared control and boundary

Take the displayed N with

    K(X,D) = ∀Z.(Z→Z)→Z→(∀B.Z→B)→X→D→Z.

Every proper subtree has an external variable when detached. In particular X remains free in the suffix beginning at ∀D. The negative Z binder is unsafe because of Z→Z. The positive B binder returns B and uses it only positively. The outer X is a direct argument. Thus exactness is impossible here, yet chosen membership holds for every c. At F(X)=X take c = id and, ignoring the step, use

    r = ΛY.λg:Step(Y).λp:N.
          p[I] i₀ [Y] (λy:Y.y)
            (ΛZ.λs:Z→Z.λz:Z.λb:∀B.Z→B.λx:I.λd:Y.z)

where i₀ denotes the inhabitant ΛA.λa:A.a of I, not the function I→I. Both program types are inhabited. The theorem excludes all pairs. With K = D instead, the detached numeral suffix violates condition 1, so only the exactness obstruction above applies here.

To test the sign restriction, replace ∀B.Z→B by ∀B.B→B. At private i use a function returning H on observation a and bottom otherwise. It preserves {bottom} and fails on {bottom,e}. Gate it to tag i and return bottom at other tags. This passes the small universal and fails the large one. The example also introduces a detached subtree. To isolate the sign alone use ∀B.B→Z→B with the same function ignoring Z, testing Z at bottom. This retains condition 1 and still invalidates the transfer implication.

These are ordinary arguments pending independent review. No uniform result follows for arbitrary N. The direct argument, polarity and detached-subtree conditions are additional restrictions only on the chosen-membership theorem. The next gap is a mixed positive binder without the small-to-large implication, or a carrier with no spine domain ending at an outer variable.
