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

## Mixed positive binders - a cycle test and a typed limit

13 December 2026 · follow-up to [#54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · ordinary arguments. Keep the closed programs, unrestricted explicit type applications and raw open law stated at the start. The question here is membership of the particular w = c bottom. We change the guard. The earlier guard actually fails for typed c, as proved below.

### Result for a mixed family

Keep the no-detached-closed-proper-subtree condition. Replace the earlier direct argument and polarity conditions by the following.

1. Some main spine domain is D→D for a variable D bound earlier on that spine.
2. At each positive off-spine ∀B.S, every domain on the spine of S is either the single variable B or has only negative occurrences of B counted from that domain's root. Absence is allowed. Apply this condition also at nested positive off-spine universals. Negative universals remain unrestricted.

Then w passes the large policy below for **every** typed c. Thus no pair realizes the open law. The second condition allows mixed binders such as ∀B.B→Z→B, arbitrarily many direct B arguments, and arguments like B→Z. It is the direct-variable clause of [C033](../research/claims/C033.md). Here the distinguishing input on the main spine is a single endomorphism. No quantified handler ending at the outer answer is required.

Choose an integer l at least two, greater than the largest number of direct B arguments in any one checked S (use zero for an empty list). Let E consist of l distinct closed type codes e₀,…,eₗ₋₁ with respective keys a₀,…,aₗ₋₁. Indices are cyclic. Each code has just its own key among these keys and none has ground. For nonempty U ⊆ E put P(U) = {bottom} ∪ U. These are predicates on values. In particular P(E) is not the pointwise join of the codes.

Use the m+1 private tags from the previous proof for m main spine universals. At each private tag allow exactly all P(U) in the large policy. In small policy i omit just P(E) at i. **Do not include the bottom-only candidate there.** At N in all policies require w or at least one probe vᵢ. Every other tag is free. The private tags cannot be compound instances in either program by the same width and detached-subtree argument. A fresh result tag R is still free.

Probe vᵢ abstracts the main spine and returns H exactly when D's tag shows the key of i and the selected argument h shows every edge

    aⱼ₊₁ belongs to h eⱼ    for all j.

Otherwise it returns bottom. This finite conjunction uses the same positive observations as [Joins.Observe](../formal/FrontierResearch/Joins/Observe.lean). In small policy i a passing h at that tag preserves some P(U) with U nonempty and proper. If every edge fires, each eⱼ in U forces eⱼ₊₁ in U. Starting at any member gives all E, impossible. Thus vᵢ passes N there. As before, literal N is allowed because of this probe, not by a hypothesis on w. Type c to obtain small membership of w.

In the large test use the closed semantic function rot sending x to the union of the codes eⱼ₊₁ for which x contains aⱼ. Each token has a one-token witness in x, and the output is closed. Hence semantic abstraction works. It maps bottom to bottom and each eⱼ exactly to eⱼ₊₁. It preserves P(E) and passes every edge. This also explains the exclusion of the bottom-only test in the small policy. At that test rot itself would pass. For the observation of y at N, take D at i with P(E), h = rot, all other spine binders at R with {bottom}, and all other term inputs bottom. The final variable rejects ground even if it is D. Probe vᵢ gives ground.

### Why an arbitrary mixed reader in this class transfers

Fix all large spine choices and choose an unused private i. Use the previous simultaneous induction at both signs, with just the positive universal case changed. At a missing large test for ∀B.S use the following two steps in this order.

1. For each nonempty proper U, apply body induction to the small test P(U) at i. This gives the body in the **large** policy at the same P(U), on the very same semantic value. The off-spine induction descends strictly into S. No change to any other assignment is needed.
2. Fix a complete large spine test of S with B assigned P(E). Collect the nonbottom values at its direct B arguments. They form a proper subset of E by the choice of l. If empty, add any one code. This gives a nonempty proper U. All direct arguments pass P(U). Every other domain admits its original input after shrinking B by negative variance. Inner spine binders retain their chosen tags and predicates, with names fresh for B. Use step 1 at this U. The output passes the original final predicate, since that predicate either stays fixed or increases from P(U) to P(E).

This proves the missing test on every input. In particular the mixed case ∀B.B→Z→B needs just two colors. No bound on how often a program calls the reader occurs here. The rest of the proof is unchanged. All large main inputs pass in the chosen small test, giving w in the large interpretation. Now type r. The observation of j vᵢ above for every i gives [separation](../formal/FrontierResearch/Joins/Criterion.lean), the identity fires, and the raw law forces an accessible self-child.

The domain D→D can more generally be any U ending in D with a direct D argument on its own spine. Extract h x by applying that argument position to x, the other term inputs to bottom and the inner type inputs to R with {bottom}. A passing U preserves the needed predicate under this extraction. Conversely return rot of the designated input after abstracting the whole inner spine. This realizes the large observation. The binder D must be external to U.

### Example decided by changing the guard

Use

    N = ∀X.X→∀D.(D→D)→K(X,D)→D
    K(X,D) = ∀Z.(Z→Z)→Z→J(Z)→X→D→Z
    J(Z) = ∀B.B→Z→B.

This is the earlier mixed transfer failure with the extra Z input. No proper subtree is closed on its own. Z is unsafe at negative sign, and B has both signs in its body. The new theorem applies with three private tags and two colors. The constructor identity and the step-ignoring reader in the previous control are still typed at F(X)=X after updating the annotation of the unused J argument. The exactness contradiction also applies. The following counterexample shows why changing the guard is substantive.

### Typed failure of the first guard

Write k₀(A,B) for the closed-in-terms projection at K(A,B) returning its Z seed. Write id_B for the identity on B. The following are ordinary typed System F terms at the example, with F(X)=X. Expand every abbreviation at its indicated type.

    succ : N→N
    succ n = ΛX.λx:X.ΛD.λh:D→D.λk:K(X,D). h (n[X] x [D] h k)

    read : J(N)
    read = ΛB.λb:B.λn:N. n[B] b [B] id_B k₀(B,B)

    c : N→N
    c p = ΛX.λx:X.ΛD.λh:D→D.λk:K(X,D).
            (k[N] succ p read x (p[X] x [D] h k))[X] x [D] h k

Here and below w means the denotation of this c at bottom. In the earlier direct-X guard each vᵢ returns H on X tag i with argument e, independently of the remaining inputs. At i the old large policy allows {bottom,e}. Thus read[i] e vᵢ shows ground. The following single semantic input k* at K suffices for failure. For tag t, function s, seed z, reader d and remaining inputs, return

    s w    if t shows key(N) and every d[i] e vᵢ shows ground,
    bottom otherwise.

The seed and remaining inputs are ignored. This is a closed semantic abstraction by finite conjunction and application to fixed closed w. Its use of w is noncircular. The closed program c has already been interpreted, and k* is only a test input. To verify k* at any passing inputs, firing forces Z tag N. The assigned predicate cannot contain any vᵢ. Otherwise d[i] e vᵢ must belong to {bottom,e}, contradicting ground. Thus it contains w by the guard and s w passes. Silence always passes.

Test w with X at R and {bottom}, x = bottom, D at R and accessibility, h = G and k = k*. The actual read fires every test. Evaluation of c gives

    y = w[R] bottom [R] G k*
      = (succ w)[R] bottom [R] G k*
      = grow(y).

So w fails the old large policy. The same typed c works for every finite list of the old private probes. For the cycle policy at this very N, the positive theorem instead proves w passes.

### A stronger mixed reader defeats all guards observed with bottom at K

Change only J to

    J(Z) = ∀A.A→∀B.(B→B)→Z→B.

Again N has no detached closed proper subtree. The domain B→B now violates the new condition. Use the same succ and c with the new annotations and

    read = ΛA.λa:A.ΛB.λh:B→B.λn:N. n[A] a [B] h k₀(A,B).

Assume the policy has a free R as before and at N requires w or one of finitely many closed probes vᵢ. For each probe assume some allowed A and B tests with closed passing a and h respectively at A and B→B, such that

    vᵢ[A] a [B] h bottom

shows a token forbidden in the chosen B predicate. The tags, candidates, arguments and token can differ per probe. This includes both the direct-X and cycle guards, taking ground as the forbidden token. The remaining policy choices are arbitrary.

Replace the check on d in k* by requiring each d[A] a [B] h vᵢ to show its specified token. Exactly the same argument types this semantic input because d must preserve the specified B test whenever vᵢ belongs to the Z predicate. The actual read passes every observation by monotonicity: k₀(A,B) is above bottom. Thus the same equation y = grow(y) refutes membership. In fact the argument works whenever the observations already succeed with k₀(A,B) in the last slot.

This obstruction concerns a class of guards and a chosen typed constructor. It gives no recursor satisfying the open equation. It does not cover a guard whose separation requires a different passing K argument and disappears at k₀. The full removal of the polarity restriction remains open. A next test is to distinguish such a K argument from every input the typed reader can supply.

### Even arbitrary K observations can obstruct the spare-tag transfer

Here is a separate semantic limit for the last, stronger J. It closes a loophole for the transfer method, without assuming that a typed reader can supply every K input. Let L be the large policy and Sᵢ a nonempty finite family of small policies. All have a common free tag R. Assume for each i the following data.

- A closed probe vᵢ passes N in Sᵢ.
- In L it has a failing test at tags Aᵢ,Bᵢ with allowed candidates Pᵢ,Qᵢ respectively. The closed inputs aᵢ,hᵢ,kᵢ pass Pᵢ, Qᵢ→Qᵢ and K(Pᵢ,Qᵢ) in L. The output vᵢ[Aᵢ] aᵢ [Bᵢ] hᵢ kᵢ shows some token tᵢ absent from every member of Qᵢ. There is no restriction on kᵢ beyond passing.
- Every Sᵢ candidate at Aᵢ is contained in Pᵢ and every Sᵢ candidate at Bᵢ is contained in Qᵢ, on closed values.

The last condition is a restriction on the attempted repair. It holds, for example, when both observed tags are private with full color sets in the large observation and only subpalettes permitted at those tags in the small policy. It need not hold at a free observed tag.

**Conclusion.** There is a single main spine test with both tags R and all inputs passing in L whose K input fails in *every* Sᵢ at that same assignment. Thus choosing a spare index after seeing all the inputs cannot prove transfer here.

First, for each i construct a closed function fᵢ of the first four K slots (Z tag, endomorphism, seed, reader) which passes

    T = ∀Z.(Z→Z)→Z→J(Z)→Z

in L and fails it in Sᵢ. The type T is used only as a semantic test. It is not added to the carrier.

**Case 1.** If kᵢ fails K(Pᵢ,Qᵢ) in Sᵢ, fix closed witnesses x ∈ Pᵢ and b ∈ Qᵢ from that failure at its last two argument positions. Put fᵢ[t] s z d = kᵢ[t] s z d x b. The same fixed x,b are legal for the large test. The failing prefix witnesses the small failure. Here Pᵢ,Qᵢ are just an assignment to free variables in K. They need not be allowed as small choices at Aᵢ,Bᵢ.

**Case 2.** Otherwise kᵢ passes K(Pᵢ,Qᵢ) in Sᵢ. At Z tag R with candidate {bottom,vᵢ}, the following semantic d passes J(Z) in Sᵢ. On tags Aᵢ,Bᵢ return

    d[Aᵢ] a [Bᵢ] h n = n[Aᵢ] a [Bᵢ] h kᵢ

and return bottom on all other tag pairs. Use positive key gates as above. For n = bottom this returns bottom. For n = vᵢ, use small membership of vᵢ at the actual candidates chosen there. The fixed kᵢ still passes because X,D occur only negatively in K, as its last two domains. Equivalently, the smaller candidates only reduce the inputs on which kᵢ is tested. This is the only use of the containment condition.

Define fᵢ[t] s z d' to return H when d'[Aᵢ] aᵢ [Bᵢ] hᵢ z shows tᵢ, and bottom otherwise. At every passing large prefix the seed z is in the chosen Z candidate, so the reader output belongs to Qᵢ and the gate cannot fire. In Sᵢ take R, {bottom,vᵢ}, identity endomorphism, seed vᵢ and the d just constructed. Then the test fires. H is outside {bottom,vᵢ} because vᵢ passes N in Sᵢ whereas H fails N by testing both main binders at R with {bottom} and all term inputs bottom. This proves the small failure.

Finally choose distinct codes uᵢ with incomparable keys. In one main test take X at R with candidate {bottom} ∪ {uᵢ}, D at R with {bottom}, x and h both bottom. For the last input k use

    k[t] s z d x' b = union of fᵢ[t] s z d over keys of uᵢ seen in x'.

This is a closed semantic abstraction. The union is finite and each token is justified by a key and one output token. At a passing x' at most one branch contributes. Thus k passes in L without assuming any candidate is closed under unions. In each Sᵢ use the failing prefix of fᵢ with x' = uᵢ and b = bottom to refute k. The inner x' is supplied when testing membership of the function k, independently of the outer x. Both main tags were free throughout.

This is a failure of the universal input-transfer assertion. It does not show a typed constructor fails at this new combined input. The previous typed counterexample and this semantic obstruction have different scopes. To go beyond both one could allow incomparable small candidates at the observed tags or prove membership directly without transferring arbitrary K inputs.

## The stronger reader - two incomparable enlargements suffice

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · ordinary proof, pending independent review. This resolves the stronger-reader membership question above by changing the policies. The obstructions to the old policies still hold.

### Statement and route

Fix the following closed carrier, with arrows associating to the right.

    J(Z)   = ∀A.A→∀B.(B→B)→Z→B
    K(X,D) = ∀Z.(Z→Z)→Z→J(Z)→X→D→Z
    N      = ∀X.X→∀D.(D→D)→K(X,D)→D.

For every closed explicitly typed System F constructor c : F(N)→N, the value w = c bottom belongs to the large interpretation of N defined below. This works for every choice of sufficiently wide private tags, so one can choose them after fixing both programs. In fact membership only requires a closed input type for c. For every source body F of [C031](../research/claims/C031.md) there are no closed typed c and r satisfying the full open law at this N. This is for raw term and type βη conversion, with no restrictions on program instantiation. The theorem is about this carrier, not all mixed binders.

The idea is to remove a three-element predicate P at one private tag while retaining two different enlargements of P and the bottom-only predicate. J can recover the missing test. In contrast, K sees a difference because its last X input can be varied while its Z output predicate stays fixed. A probe can require replies which are consistent on P but inconsistent on **either** enlargement. This is the step missing from the cycle argument.

### Four independent keys

Use the [filter model](../formal/FrontierResearch/Model.lean), writing ≤ for inclusion, 0 for bottom and H for the greatest value. Semantic values used as arguments are entailment-closed. A candidate here is a predicate containing 0, with no downward-closure condition on the predicate. Write [a] for the closed point generated by token a in the next display only. Take keys α₀, α₁, β₀, β₁ of four distinct closed types. By [apart and hit](../formal/FrontierResearch/Diagonal/Code.lean), none of these keys entails another. Define

    u₀ = [β₀]                    u₁ = [β₁]
    p₀ = u₀ ∪ u₁ ∪ [α₀]          p₁ = u₀ ∪ u₁ ∪ [α₁]
    P  = {0,p₀,p₁}               E = {0}
    P₀ = P ∪ {u₀}                P₁ = P ∪ {u₁}.

The unions in the first two lines are unions of token sets. The last two lines define predicates by listing whole values. Both u's are below both p's. The p's are incomparable, as are the u's. Only pⱼ in P shows αⱼ. The only member of P below both p's is 0. P₀ and P₁ intersect in P.

Two elementary facts will be used with the **same** semantic function at different candidates. For closed f, application x ↦ f x is monotone since any finite list of requirements met by x is met by every larger input.

1. If h maps P into P, it preserves E or it preserves both P₀ and P₁. Indeed if h 0 = 0 use E. Otherwise h 0 is one of the two maximal elements of P, so h p₀ = h p₁ = h 0. Each h uⱼ lies between h 0 and h p₀, hence equals h 0.
2. Require of a semantic function f the four observations

       α₀ in f p₀,    α₁ in f p₁,    β₀ in f u₀,    β₀ in f u₁.       (∗)

   No f mapping either Pⱼ into P meets (∗). The first two facts force the exact outputs p₀ and p₁. The output on uⱼ must then be in P below both, so is 0. In contrast the following f maps P into P and meets (∗). On raw x, take the union of p₀ if x shows α₀, p₁ if x shows α₁, and u₀ if x shows β₀ or β₁. The empty union is 0. This gives respectively 0,u₀,u₀,p₀,p₁ on 0,u₀,u₁,p₀,p₁. Call this function b.

The first fact recovers the reader's endomorphism test. The second concerns a map **into P**, not an endomorphism of Pⱼ. This distinction requires a separate tag with fixed output predicate.

### Policies and the closed probes

Choose four pairwise distinct private closed tags i₀,i₁,i₂,T using [Supply](../formal/FrontierResearch/Probes/Supply.lean). Take their spine widths greater than those of N and all type arguments in c,r. Take R = other N from [Policy](../formal/FrontierResearch/Diagonal/Policy.lean), distinct from all of these, increasing the width bound if needed. It will allow every candidate. Write i for any of the first three tags.

Use the following observations on a supplied handler k. Define fₖ(x) = k[T] 0 0 0 x 0, supplying the zero endomorphism, zero seed, zero reader and final zero D input. Define the probe vᵢ by abstracting all the main spine inputs t,x,s,h,k. It returns H if t shows key(i), x shows α₀ and fₖ meets (∗). It returns 0 otherwise. Here t and s are the semantic type arguments for X and D. There is no test on s or h.

These are closed semantic values. Each output token in b has a one-token input witness. Its output is closed because each contributing point or union is closed. Each probe condition is a finite conjunction of positive token observations on projections or applications to fixed closed values. The finite supports combine by union, using [finAp and absD](../formal/FrontierResearch/Tags/Meaning.lean). In particular abstracting an inner argument evaluates the body at the fixed hull of the queried token's domain and tests its codomain token, preserving finite dependence on the other arguments. Thus repeated closedAbs and eval give the displayed behavior on closed inputs. This also applies to the fixed handler and step below. No equality or absence test on raw values is required.

The large policy L allows the following candidates.

| Tag | Allowed predicates |
| --- | --- |
| Each i | E, P₀, P₁, P |
| T | P alone |
| N | Every candidate containing w or at least one of the three vᵢ |
| Other tags | All candidates |

Small policy Sᵢ removes only P at i. In particular it keeps P at T and the entire guard at N unchanged. The raw denotation w is defined independently of the policies.

### Typing the constructor without assuming membership

Probe vᵢ passes N under Sᵢ. Only the exact X tag i can fire the type test. There E cannot supply an x showing α₀. If X has predicate Pⱼ, take any passing k. At Z tag T with predicate P, all four fixed zero inputs in fₖ pass by [basic](../formal/FrontierResearch/Diagonal/Policy.lean). Consequently fₖ maps Pⱼ into P. Fact 2 prevents firing. Thus every passing spine gives 0, which belongs to the final D predicate.

For clarity, the site check for [Diagonal.typing](../formal/FrontierResearch/Diagonal/Typing.lean) is as follows. No proper subtree of N is closed when detached. The D suffix still contains X, K contains X and D, and both quantified parts of J still contain Z. Arrow subtrees and variables below these retain an external variable as well. Each private tag has the same no-component property by construction. If a nonvariable type argument fills to any of these five tags, a used free variable would insert a detached closed proper subtree, also below binders. Capture-avoiding filling precludes that. Thus the argument must be literal. Width excludes all four private literals. A literal N is admitted because its actual interpretation contains vᵢ. A variable already has an allowed predicate, and all remaining tags are free. Equivalently, forbid the four private literal sites in the typing lemma. No such site occurs. This check covers all actual compound arguments, including impredicative ones.

Apply that induction to c under Sᵢ and supply bottom. This gives w in the Sᵢ interpretation of N for each i. Only membership of vᵢ was used to admit N.

### Recovering the missing reader test

For any fixed candidate C assigned to Z, every closed d passing J(Z) under Sᵢ passes it under L. Fix a large test d[A] a [B] h z with its actual assigned predicates, with z in C. Here A,B denote the chosen closed tags.

At A keep the assigned predicate if available. If it is the missing P at i, choose P₀ instead. The same a still passes. A occurs nowhere else in the body. At B keep its predicate if available, which proves the result in this case. Otherwise B is i and h preserves P.

- If h 0 = 0, use E at B. The reply must be 0.
- Otherwise use both P₀ and P₁ at B. By fact 1 the same h passes at both. The identical reply lies in their intersection P.

The semantic arguments are the same at every test. Only predicates change. In particular A and B may have the same tag i. Their two quantifiers choose predicates independently. This establishes small-to-large reader membership for every C, including guarded candidates at N.

For **fixed** predicates of X,D, every k passing K in L now passes K in Sᵢ. Each small Z choice is a large choice, its endomorphism and seed tests agree, and the small reader passes in L by the preceding paragraph. The remaining X and D inputs keep their predicates and the output predicate is unchanged.

Finally take any large spine test of w at N. Choose one of the three i different from both X and D tags. Those two tag and candidate choices remain legal in Sᵢ. The x and h tests agree, and its k passes there by the previous paragraph. Small membership of w gives the result in the unchanged D predicate. This proves the claimed large membership.

### Separating the probes and excluding the open law

For X at i with P and D at R with E, use the closed handler

    k*[t] s z d x y = b(x) if t shows key(T), and 0 otherwise.

This passes K in L. At T the only possible output predicate is P and x belongs to P. Elsewhere bottom passes. Now fₖ* = b on closed inputs. The observation

    ground in y[i] p₀ [R] 0 k*

fails for every y passing N in L because the final predicate is E. It succeeds on vᵢ by fact 2. All supplied arguments pass, including the zero endomorphism at E.

Large membership of w admits literal N in the same typing argument for r. At result tag R choose accessibility. Use the [finite observation criterion](../formal/FrontierResearch/Joins/Criterion.lean) with the conjunction of the three observations on y = j vᵢ, one at each i. The step fires on tag N and this conjunction, returning grow(u w) and ignoring the layer. On silence it returns 0. At a passing input, firing prevents any vᵢ from belonging to the hidden candidate because j would send it into the large interpretation of N. The guard therefore supplies w, so u w is accessible. This types the step. The identity passes every observation. Hence the interpretation of the raw open equation at p = bottom makes r[R] step w accessible and equal to its own growth, contrary to [noFix](../formal/FrontierResearch/Diagonal/Test.lean).

### Falsification and checks

- At the seed projection k₀ the fixed zero seed gives fₖ₀ constantly 0. All three probes are silent there. The old typed counterexample cannot read the required observations. The membership proof includes that same constructor.
- Both P₀ and P₁ contain a value outside P. Thus the earlier containment hypothesis at the observed X tag fails. In the attempted semantic reader with k* hard-coded, k* fails K at either enlargement since b(uⱼ) = u₀ is outside P. The new argument transfers large K membership at **unchanged** X,D predicates, never from X=P to X=Pⱼ.
- Using two unrestricted upward cones in place of the two maximal points would allow a common upper input. An output predicate with a common upper reply could then permit a constant reply satisfying all positive tests. The construction needs the two incomparable maxima and the lack of a common upper in P. Removing the common lower markers would also lose the monotonicity contradiction.
- A finite check of the four distinguished keys follows. It is a control on the local implications, not the proof for arbitrary semantic values. Python 3.9.6 on the parent revision 6569a72, no dependencies or random choices. Bits 1,2,4,8 represent β₀,β₁,α₀,α₁. Enumerate all monotone output tables on 0,u₀,u₁,p₀,p₁ in the four-bit projection that send P into P. For every such table the intersection of preserved small predicates is contained in P. None satisfying (∗) maps either enlargement into P.

```python
from itertools import product
# Project to four incomparable keys, ordered by inclusion.
b,u,v,a,d=0,1,2,4,8
p,q=u|v|a,u|v|d
D=(b,u,v,p,q)
P={b,p,q}
small=[{b},P|{u},P|{v}]
def mono(f):
    return all(f[x]&f[y]==f[x] for x,y in product(D,repeat=2) if x&y==x)
def gate(f):
    return bool(f[p]&a and f[q]&d and f[u]&u and f[v]&u)
def preserves(f,s):
    return {f[x] for x in s}<=s
hcount=0
gates=0
assert all(any(x in s for s in small) for x in P)
for ys in product(P,range(16),range(16),P,P):
    f=dict(zip(D,ys))
    if not mono(f):continue
    hcount+=1
    valid=[s for s in small if preserves(f,s)]
    assert valid and set.intersection(*valid)<=P
    if gate(f):
        gates+=1
        assert not any(p in s and {f[x] for x in s}<=P for s in small)
def k(x):
    return (p if x&a else b)|(q if x&d else b)|(u if x&(u|v) else b)
assert all(k(x)&k(y)==k(x) for x,y in product(range(16),repeat=2) if x&y==x)
f={x:k(x) for x in D}
assert gate(f) and preserves(f,P)
print(hcount,gates,[f[x] for x in D])
```

Output was `167 4 [0, 1, 1, 7, 11]`. Thus four of the 167 tables meet (∗), including the specified witness. No finite-model sufficiency claim is needed. The proof above uses monotonicity for every closed semantic function and constructs the required witnesses explicitly.

This proof does not yield a policy for arbitrary positive binders. In particular, if the reader also took a direct B seed, the E test in the strict case could lose that seed. The next question is whether the missing reader test can still be recovered with such an extra argument.

## The extra B seed - four enlargements retain every seed

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · ordinary proof, pending independent review. This answers the question at the end of the preceding section.

### Statement

Take the closed carrier

    J(Z)   = ∀A.A→∀B.(B→B)→B→Z→B
    K(X,D) = ∀Z.(Z→Z)→Z→J(Z)→X→D→Z
    N      = ∀X.X→∀D.(D→D)→K(X,D)→D.

For every closed explicitly typed System F constructor c : F(N)→N, the new large policy below admits w = c bottom at N. Consequently **no closed typed c,r satisfy the full open law at this N** for any source body F in [C031](../research/claims/C031.md). Type applications are unrestricted. The equation is raw open term and type βη conversion. As before the membership proof works with any closed constructor input type. The same argument allows any finite number of direct B seeds following the single B→B argument.

### Why the previous small tests fail

Keep the preceding four keys, lower markers u₀,u₁ and incomparable maxima p₀,p₁. Thus uⱼ is the point for βⱼ and pⱼ is the union of both markers and the point for αⱼ. Write 0 for bottom, H for the greatest value, P = {0,p₀,p₁}, Pⱼ = P ∪ {uⱼ}, and E = {0}. Recall the test on a semantic function f

    α₀ in f p₀,    α₁ in f p₁,    β₀ in f u₀,    β₀ in f u₁.       (∗)

For the old small policy at i with just E,P₀,P₁ there, consider the semantic reader d[A] a [B] h b z returning u₀ when B shows key(i), b shows α₀ and h meets (∗). Otherwise return 0. This is a finite positive gate. It passes all old small tests, independently of the Z predicate. At E the seed b cannot trigger it. At P₀ the output u₀ is allowed. At P₁ the first two observations force h p₀ = p₀ and h p₁ = p₁. By monotonicity h u₁ must then be 0 or u₁, neither showing β₀.

At the added large test B = i with P, use seed p₀, the preceding function b(x) as h, and bottom for the A and Z inputs with any legal assignments. This h preserves P and meets (∗). The answer u₀ is outside P. Thus the old reader implication itself fails. This semantic example alone says nothing about a typed constructor.

### Recovering the seeded reader

Order values by inclusion. Use two additional predicates on closed values

    L = {x | x ≤ p₀ or x ≤ p₁}
    U = {0} ∪ {x | p₀ ≤ x or p₁ ≤ x}.

Here L denotes the lower predicate only. Call the policies large and small in this section. At each of the three private tags i the large policy allows P₀,P₁,L,U,P. Small policy i removes only P there. At the separate private tag T both policies still allow only P. The guard at N is unchanged in form, requiring w or one of the three probes defined below. All remaining tags are free. In particular E is no longer needed at i. **Every small option there contains all of P.**

We have P₀ ∩ P₁ = P and L ∩ U = P. Indeed a nonzero value in the second intersection lies between two of the maxima. Incomparability forces them to be the same.

Suppose h maps P into P. At least one of these two pairs is preserved by h.

- If h p₀ = 0 or h p₁ = 0, both lower markers map to 0 because each lies below both maxima. Hence h preserves P₀ and P₁.
- Otherwise each maximum maps to a maximum. An input below a maximum maps below its image, so h preserves L. An input above a maximum maps above its image, and h 0 belongs to P. Thus h preserves U as well.

This split includes the case h 0 = 0 with both maximum images nonzero, where E would have lost a nonzero seed.

Fix any Z predicate and a reader passing under small policy i. Test it at arbitrary large inputs d[A] a [B] h b z. At a missing A test use P₀, which contains a. A has no other occurrence in the remaining type. Keep every available B test. If the missing B test is requested, choose the preserved pair just proved. The **same seed b** belongs to both predicates, as do all seeds in the version with several. Use precisely the same tags, h and term inputs at both tests. The unique semantic reply belongs to their intersection P. This works also for A and B both tagged i because the two choices of predicates are independent. Thus small membership at J implies large membership for every Z predicate.

### Why the probe still passes in the smaller policy

For k define fₖ(x) = k[T] 0 0 0 x 0. The added seed is internal to the reader type. Its whole reader argument here is still bottom, which passes by [basic](../formal/FrontierResearch/Diagonal/Policy.lean). Let vᵢ[t] x [s] h k return H when t shows key(i), x shows α₀ and fₖ meets (∗), and 0 otherwise. As above these are closed semantic abstractions by finite positive observations and [finAp, closedAbs and eval](../formal/FrontierResearch/Tags/Meaning.lean).

At X tag i, a passing k maps the chosen X predicate into the **fixed P** under fₖ. If (∗) holds, fₖ p₀ = p₀ and fₖ p₁ = p₁. This is impossible at all four small choices.

- Each of P₀,P₁,L contains at least one lower marker. Its image must lie in P below both maxima, hence must be 0, missing β₀.
- U contains H. Its image would have to be a member of P above both maxima. There is none.

At other X tags the tag gate fails. Thus vᵢ passes N in small policy i. The x observation is now optional, but retaining it gives the same probe as before.

Conversely at X tag i with P, use the same k* returning b(x) at T and 0 elsewhere, where b(x) unions pⱼ for each observed αⱼ and also u₀ if either β key is present. It ignores the entire reader argument and the two remaining Z inputs. It passes since b maps P into P, and fₖ* meets (∗). At the free result tag R with E for D the observation of ground in y[i] p₀ [R] 0 k* therefore separates vᵢ from every large member y of N.

### From the reader to the chosen constructor and the open law

Choose three private tags and T by [Supply](../formal/FrontierResearch/Probes/Supply.lean) after fixing both programs, just as above. The extra B leaves Z free in both quantified parts of J and adds no detached closed subtree. The [typing](../formal/FrontierResearch/Diagonal/Typing.lean) check therefore still admits every actual instance. A variable has its assigned predicate. A compound fill to a private tag or N must be literal because a replaced variable would insert a detached closed proper subtree. Width excludes private literals. For literal N in small policy i use the proved vᵢ membership. This types c and yields small membership of w in all three policies.

At fixed X,D predicates, every large K input passes in small policy i. Each small Z choice is available in the large policy, and each small J argument passes there by the seeded reader proof. All remaining arguments and the result predicate agree. For a large N spine test choose i different from its X and D tags. Both choices stay legal, so the same inputs pass in this small policy and w gives the required result. This proves large membership without assuming it at any constructor instance.

Now literal N is admitted by w in the large policy, so type r. Choose accessibility at R. Use [the step criterion](../formal/FrontierResearch/Joins/Criterion.lean) testing the carrier tag and the three observations on j vᵢ. If all fire, the hidden candidate contains no vᵢ since j must send each member into N. It therefore contains w and the step can grow the accessible recursive result on w. Otherwise it returns bottom. Identity fires all tests. Interpreting the raw law at p = bottom gives r[R] step w equal to its own growth, contradicting [noFix](../formal/FrontierResearch/Diagonal/Test.lean).

### Finite check and limit

This control checks only the marker implications. Python 3.9.6, no packages or randomness, parent 8555d6a. Use the same four-bit projection as above. For the two order predicates, check every four-bit output comparable in the required direction to a maximum image. No enumeration of all semantic functions is assumed.

```python
from itertools import product
# Bits 1,2 are the lower keys. Bits 4,8 identify the maxima.
u,v,p,q=1,2,7,11
D=(0,u,v,p,q)
W=range(16)
P={0,p,q}
P0,P1=P|{u},P|{v}
def le(x,y): return x&y==x
lo={x for x in W if le(x,p) or le(x,q)}
hi={0}|{x for x in W if le(p,x) or le(q,x)}
assert P0&P1==lo&hi==P
def gate(f):
    return bool(f[p]&4 and f[q]&8 and f[u]&1 and f[v]&1)
counts=[0,0,0]
for ys in product(P,W,W,P,P):
    f=dict(zip(D,ys))
    if not all(le(f[x],f[y]) for x,y in product(D,repeat=2) if le(x,y)):
        continue
    if f[p] and f[q]:
        counts[0]+=1
        # Any output lying below or above the specified image.
        for t in (p,q):
            assert all(y in lo for y in W if le(y,f[t]))
            assert all(y in hi for y in W if le(f[t],y))
    else:
        counts[1]+=1
        assert f[u]==f[v]==0
    if gate(f):
        counts[2]+=1
        assert f[u] not in P and f[v] not in P
        assert not any(le(f[p],y) and le(f[q],y) for y in P)
        assert not all(f[x] in P1 for x in P1)
print(counts)
```

The output was `[162, 5, 4]`. Among 167 monotone tables preserving P, 162 sent both maxima to nonzero values and five sent at least one to zero. Four met (∗). The lower and upper contradictions were checked for every one of those four. The ordinary proof uses the full inclusion order, independently of this projection.

The preserved pair is chosen for **one** endomorphism. Extra direct seeds do not affect it. With two independent endomorphisms the pairs need not agree, so this does not establish that extension or the general problem.

## Two independent endomorphisms - equality on pairs of coordinates

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · ordinary proof pending independent review.

### Result

Take

    J(Z)   = ∀A.A→∀B.(B→B)→(B→B)→B→Z→B
    K(X,D) = ∀Z.(Z→Z)→Z→J(Z)→X→D→Z
    N      = ∀X.X→∀D.(D→D)→K(X,D)→D.

For every closed typed constructor c, the diagonal triple of w = c bottom passes the large interpretation of N below. Hence no closed typed c,r satisfy the [full open Mendler law](../research/claims/C031.md) at this carrier for any source body F. The equation uses raw term and type βη, with unrestricted explicit System F instantiation. The same proof allows **any finite list of independent B→B arguments and direct B seeds** between ∀B and Z→B, in any order. Membership only needs a closed constructor input type.

The change is to use three copies of the semantic model. Instead of finding two enlargements separately for each function, require equality in positions 1,2 in one enlargement and 1,3 in the other. Every function preserving full equality preserves both of these weaker equalities. At the end we need accessibility in just one position.

### Why the old one-copy implication fails

Here only, use P,P₀,P₁,L,U, the keys, and test (∗) from the extra-seed proof. At the old small policy i, consider a semantic reader d[A] a [B] h g b z. Require key(i) in the B tag, α₀ in the seed b, (∗) for h, and β₀ in g H. When these requirements hold, emit u₀. Additionally emit all of p₀ if they hold and g H shows either α key. Take the union of the emissions, empty if silent. These are finite positive tests with closed outputs.

The possible replies 0,u₀,p₀ all pass P₀ and L. At P₁, (∗) is impossible as in the preceding reader counterexample. At U, the input H is legal, so if g H shows β₀ it lies above a maximum and shows an α key. Any active reply is then p₀. Thus d passes the old small reader test. At the large test with B tag i and candidate P, use seed p₀ and the earlier function b(x) satisfying (∗) as h. Let g return u₀ if its input shows both α keys and 0 otherwise. It maps P to 0 and H to u₀. Take the other term inputs bottom. The reply is u₀ outside P. This refutes the old transfer implication, not membership under a different policy.

### Three-copy interpretation and site check

Use triples of closed values, application in each coordinate separately, and a **single** closed type tag at each quantifier, supplied by its structural code in all three coordinates. Write δx = (x,x,x) and 0 for bottom. A candidate is any predicate on triples containing δ0. An arrow tests all closed input triples in its domain. A universal tests every allowed tag and candidate. These are the clauses of [Rows.Relation](../formal/FrontierResearch/Rows/Relation.lean) with three indices. All interpretations contain δ0 by induction. No closure under projections, unions or increasing limits is required.

For precision, use the original programs with the unmodified structural codes of [Diagonal](../formal/FrontierResearch/Diagonal/Code.lean). The following typing argument combines the pointwise term induction of [Rows.Typing](../formal/FrontierResearch/Rows/Typing.lean) with the actual instance check of [Diagonal.Typing](../formal/FrontierResearch/Diagonal/Typing.lean). It does not use the finite tag replacement of Rows.Typing.

- Assign a common closed tag and an allowed triple predicate to each type variable. Assign each term variable a triple passing its type. Evaluate independently in the three resulting environments. Variables and applications follow directly. At a term abstraction extend the environments by the three entries of the same test triple. At a type abstraction extend all type environments by the same tag and use the same candidate assignment. The freshness rule keeps term assumptions valid. Evaluation of both abstractions follows coordinatewise from eval.
- At a type application, the actual interpreted predicate of the argument must be allowed at its filled tag. The type substitution identity for triples follows by induction on the body, extending the same assignment at a universal and using the same arrow tests on both sides. The filled tag computation is unchanged.
- Choose four distinct private tags i₀,i₁,i₂,T from [Supply](../formal/FrontierResearch/Probes/Supply.lean), wider than N, the free result tag R = other N, and every syntactic type argument of the two fixed programs. Each private tag and N has no detached closed proper subtree. In particular the two quantified suffixes of J still depend on Z, K depends on X,D and the D suffix depends on X. A compound filling to a private tag or N must be literal, since substituting any used free variable would insert a detached closed proper subtree even below a binder. Width excludes the private literals. Variables already have allowed predicates. All remaining tags except N are free. Thus it suffices to admit the actual interpretation of literal N. Since N is closed it is independent of the assignment.

For a closed program the resulting value is its diagonal triple. Soundness of the open equation is ordinary [raw soundness](../formal/FrontierResearch/Diagonal/Sound.lean) in each coordinate. In particular this construction never tests equality of coordinates inside an individual semantic program.

### Policies and the common pair

Choose two distinct closed type codes e₀,e₁ with respective keys a₀,a₁. Put C = {0,e₀,e₁}. Within C only eⱼ shows aⱼ. Define

    Δ    = {δx | x ∈ C}
    E₁₂  = {(x,x,y) | x,y ∈ C}
    E₁₃  = {(x,y,x) | x,y ∈ C}
    M    = {δ0}.

The two incomparable enlargements intersect in Δ. If a triple h maps Δ to Δ, on each x in C its three functions return the same element of C. Thus there is one map C→C describing all three restrictions. Acting on any triple in C³ preserves any pair of equal positions. In particular h maps E₁₂ to E₁₂ and E₁₃ to E₁₃. This argument applies independently to **both** endomorphisms without any commutation or agreement between them.

The large policy allows the following candidates. Small policy i removes only Δ at the indicated i.

| Common tag | Allowed predicates |
| --- | --- |
| Each i among i₀,i₁,i₂ | Δ, E₁₂, E₁₃ |
| T | Δ alone |
| N | Every candidate containing δw or some δvᵢ |
| All others | All candidates |

Here w is the raw constructor denotation applied to 0. The following vᵢ is a single semantic function used in each coordinate. At t,x,s,h,k in that order, it returns H precisely when all these observations hold, and 0 otherwise.

    t shows key(i),
    k[T] 0 0 0 e₀ 0 shows a₀,   k[T] 0 0 0 e₁ 0 shows a₁.

It ignores x, s and h. The handler arguments preceding eⱼ are the zero endomorphism, zero seed and zero reader. The last argument is zero at D. Each gate is a finite conjunction of positive token tests at fixed closed inputs. Repeated [finAp, closedAbs and eval](../formal/FrontierResearch/Tags/Meaning.lean) give closed abstractions as before.

### The probe and constructor pass the small tests

Test δvᵢ in small policy i. Unless X has tag i all entries are zero. Otherwise X has predicate E₁₂ or E₁₃. The D test is arbitrary. For a passing handler triple k, define the three functions

    fⱼ(y) = kⱼ[T] 0 0 0 y 0       (j = 1,2,3).

Together they send the X predicate into Δ, since at T the output predicate is fixed and all the other inputs are bottom triples. In particular each fⱼ takes values in C on C, and all three functions agree there, by testing diagonal inputs.

If even one probe fired, its fⱼ would fix e₀ and e₁ by the key tests. By agreement all three would fix both values. In E₁₂ test (e₀,e₀,e₁), and in E₁₃ test (e₀,e₁,e₀). Its image would be that same nonconstant triple, contradicting Δ. Therefore all three probes are silent. The result δ0 belongs to every D predicate.

This proves that the actual small interpretation of N is allowed via δvᵢ. The site check now types c in each small policy. Supplying δ0 gives δw in all three small interpretations, without a premise about w.

### Transfer with two endomorphisms

Fix any Z predicate. Given a small reader and a large reader test, if the A candidate is the missing Δ, use E₁₂ instead. The input a remains valid and A does not occur again. If the B candidate is missing, test at both E₁₂ and E₁₃. By the common-pair calculation **each** supplied endomorphism preserves **both** predicates, and the seed belongs to both. The same reply therefore belongs to their intersection Δ. Available choices need no change. Even if A and B have the same tag the predicates are chosen independently. This proves small-to-large membership at J.

For fixed X,D predicates a large K input consequently passes in the small policy. Every small Z choice is available in the large one, the reader passes there by transfer, and the other input tests are unchanged. Given a large N spine test choose i different from both its X and D tags. All its inputs pass in small policy i. Small membership of δw proves the result in the unchanged D predicate. This supplies the missing large membership and allows typing r.

### Separation without communication between coordinates

At X tag i with Δ and free D tag R with M, supply δ0 for x,h. Use the diagonal of the closed handler

    k*[t] s z d x y = x if t shows key(T), and 0 otherwise.

It passes since at T it sends Δ to Δ and elsewhere gives bottom. For one semantic value y write Oᵢ(y) for the ground observation on y[i] 0 [R] 0 k*. No triple passing N can satisfy Oᵢ even at its first position, since the test output belongs to M. But Oᵢ(vᵢ) holds, since k* returns each eⱼ on the corresponding input.

At R choose the candidate of triples with **an accessible first entry**, using [Diagonal.answer](../formal/FrontierResearch/Diagonal/Test.lean) as in [Rows.Criterion](../formal/FrontierResearch/Rows/Criterion.lean). Use the same closed step in each coordinate. It takes the hidden tag t, map j, recursive function u and layer. It ignores the layer and returns grow(u w) if t shows key(N) and Oᵢ(j vᵢ) holds for each i. Otherwise it returns 0. This is the finite positive step of [Joins.Observe](../formal/FrontierResearch/Joins/Observe.lean), with the local observations just defined.

If the first coordinate is silent, its 0 is accessible. Otherwise the common tag is N. For each i the triple j applied to δvᵢ satisfies Oᵢ at its first position. Thus δvᵢ cannot belong to the hidden candidate because j maps that candidate into N. The guard forces δw into it. Hence u applied to δw has an accessible first entry. That entry stays accessible under grow. No coordinate reads another one.

Thus r[R] step w has an accessible first entry in its diagonal triple. In the open law take p = 0 and g = step at R. Identity fires every observation. In each coordinate [the raw computation](../formal/FrontierResearch/Joins/Criterion.lean) identifies that result with its own growth. At the accessible entry this contradicts noFix. This proves the exclusion.

### Finite check and scope

Python 3.9.6, no randomness or dependencies, parent a3c2de7. This control enumerates all triples of functions C→C, represented by their three outputs, and the cases where the first coordinate meets both key tests. It checks the common-pair implication and the obstruction at each mixed tuple. The proof above separately justifies the restriction to C and the accessibility argument.

```python
from itertools import product
C = range(3)                  # 0, e0, e1
triples = list(product(C, repeat=3))
diag = {x for x in triples if x[0] == x[1] == x[2]}
pairs = [{x for x in triples if x[0] == x[j]} for j in (1,2)]
assert pairs[0] & pairs[1] == diag
def preserves(f, X, Y):
    return all(tuple(g[t] for g,t in zip(f,x)) in Y for x in X)
def fires(g):
    return g[1] == 1 and g[2] == 2
count = marked = 0
for f in product(triples, repeat=3):  # each component is a table on C
    if not preserves(f,diag,diag):
        continue
    count += 1
    assert all(preserves(f,X,X) for X in pairs)
    if fires(f[0]):
        assert all(map(fires,f))
        marked += 1
        assert not any(preserves(f,X,diag) for X in pairs)
print(count,marked)
```

Output was `27 3`. Of 19,683 triples of tables, 27 preserve Δ. Three of those meet both key tests in the first coordinate, hence in all coordinates. None of the three sends either enlargement into Δ.

No uniform exclusion for arbitrary N follows. The common-pair step uses the precise reader input types. The handler test also uses an X input and an independently fixed output predicate. The triple argument is an ordinary proof. It has not been formalized here.

## Arbitrary simple inputs over B - four copies remove the singleton

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · ordinary carrier proof with a [Lean check of the simple-type lemma](../formal/FrontierResearch/UnsafeGuard/Blocks.lean).

### Statement

Take any finite list S₁,…,Sₙ, possibly empty, from the grammar S ::= B | S→S. Use

    J(Z)   = ∀A.A→∀B.S₁→…→Sₙ→Z→B
    K(X,D) = ∀Z.(Z→Z)→Z→J(Z)→X→D→Z
    N      = ∀X.X→∀D.(D→D)→K(X,D)→D.

For every closed typed c : F(N)→N, the diagonal of c bottom passes the large four-copy interpretation below. Hence no closed typed c,r satisfy [C031's full open law](../research/claims/C031.md) at this N for any source body F. Program instantiations remain unrestricted, including open and impredicative ones. The equality is raw open term and type βη. The grammar restricts the reader arguments only. The proof gives no bound on their order.

### The first higher-order example still works with three copies

Use the preceding C, Δ and E₁₂. Suppose a triple of functionals F passes (B→B)→B at Δ. Take any input (g₁,g₂,g₃) passing B→B at E₁₂. Testing on (x,x,x) shows g₁,g₂ agree on C and all three map C into C. Thus (g₁,g₂,g₂) and (g₃,g₃,g₃) pass B→B at Δ. The first test gives equality of F₁ g₁ and F₂ g₂ in C. The second gives F₃ g₃ in C. This is exactly the required E₁₂ output. Exchange positions 2 and 3 for E₁₃. This works even when g₁ and g₂ differ off C.

### Why the same three-copy implication breaks one order later

Here is a counterexample to the **input inclusion** from Δ to E₁₂ at ((B→B)→B)→B. It concerns semantic values and this particular proof method. It is not a typed counterexample to the open-law exclusion.

Use e₀ and e₁ from two distinct closed universally quantified types. There exists a nonempty closed token set u strictly below e₀. Indeed the key of e₀ has the form arr [token 2] b. Use the point of arr [token 2, ground] b. The old key entails the new one by [Ent.arrow](../formal/FrontierResearch/Model.lean). The converse would force token 2 to entail ground by view, contradicting [noGround](../formal/FrontierResearch/Tags/Witness.lean). Thus u is outside C by incomparability of the two keys.

Let I be semantic identity and let P(x) be the union of each eⱼ whose key aⱼ occurs in x, for j = 0,1. They agree on C. At H, identity returns H but P returns e₀ ∪ e₁, which lacks ground. Define two semantic functionals by positive observations.

- h(g) returns e₀ if g H shows ground, and 0 otherwise.
- F(k) emits u if k I shows a₀, and emits e₀ if k P shows a₀. Take the union of emissions, empty if silent.

All are closed semantic abstractions by the same finite-support argument as the probes. If (k₁,k₂,k₃) passes (B→B)→B at Δ, every triple choosing I or P independently passes B→B at Δ. Testing the all-I triple and changing one coordinate at a time shows all six kⱼ I and kⱼ P are the same value in C. Consequently the diagonal of F passes the third-order type at Δ. Its three replies are all 0 or all e₀.

But (0,0,h) passes (B→B)→B at E₁₂, since h always returns a member of C and the first two outputs are 0. On this input the diagonal of F returns (0,0,u) since h(I) = e₀ and h(P) = 0. This fails E₁₂. The unpaired position only needed unary membership, which permitted h to distinguish I from P.

### The four-copy lemma

Use four positions in a two-by-two square. At B let Δ require all four values equal in C. Let Rows require equality within each row and Cols equality within each column, with all entries in C. Each has two blocks of size two. Interpret arrows by testing **all** passing tuples and applying coordinatewise as in [Rows.Relation](../formal/FrontierResearch/Rows/Relation.lean). For a simple type S, write S(Q) for this interpretation with B assigned Q. Then

    S(Δ) = S(Rows) ∩ S(Cols).

This equality is about the interpreted sets. At an arrow it does not follow from monotonicity in B.

Define a binary relation ≈ at each type on the set of closed semantic values. At B it is equality in C. At U→V, f ≈ g means f x ≈ g y at V whenever x ≈ y at U. The relations are symmetric and transitive by induction. For transitivity at arrows, from x ≈ y obtain y ≈ y by symmetry and transitivity at U, then compare f x to g y to k y. A value need not be related to itself.

For any partition with no singleton, a tuple passes at S exactly when its entries are related at S within every block, including each entry with itself. Prove this by induction on S.

- At B it is the definition.
- At U→V, if the functions are related within blocks, apply them to any passing U tuple. Induction supplies related input pairs, hence related outputs, hence membership at V.
- Conversely take a passing function tuple and distinct positions i,j in one block. Given x ≈ y at U, put x at i and y everywhere else. All input pairs are related, including the repeated values, by symmetry and transitivity. This input passes by induction. Applying the functions and using induction at V gives fᵢ x ≈ fⱼ y. Thus fᵢ ≈ fⱼ. To get fᵢ ≈ fᵢ use a **different** j in its block and symmetry and transitivity at the arrow type. This is where a singleton would break the proof.

Apply the characterization to the one-block, row and column partitions. Full agreement implies both partial agreements. Conversely any two positions are linked by one row step and one column step via the intersection of the first position's row and the second position's column. Transitivity gives full agreement.

The Lean theorem [F17.UnsafeGuard.four](../formal/FrontierResearch/UnsafeGuard/Blocks.lean) proves this for an arbitrary type of values, arbitrary total application and any base predicate. Instantiate its value type by the subtype of closed filter values. Application on this subtype is total by [closedAp](../formal/FrontierResearch/Tags/Meaning.lean). The base predicate is membership in C. Its holds clause at arrows is exactly the test on closed tuples. No definability, extensional equality of semantic functions, or bound on type size is assumed.

### Applying the lemma to the carrier

Repeat the three-copy construction with four positions, replacing E₁₂,E₁₃ by Rows,Cols and using the four-entry diagonal throughout. The full argument is as follows.

1. Use common structural tags in every position and pointwise application. Choose the three spare tags and T wider than both programs' type arguments and N, keeping R free. Each added Sⱼ is a tree of arrows over B, so every subtree of Sⱼ has B free when detached. The quantified parts of J still use Z even for the empty list. Hence the no-detached-closed-proper-subtree check and the literal-instance argument above are unchanged. The simultaneous typing induction uses the same assignments at all four positions and independent term environments. Raw soundness holds in each one.
2. At each spare tag allow Δ, Rows and Cols. At T allow Δ alone. At N require the diagonal of w = c bottom or of one of the same probes vᵢ. All other tags are free. In small policy i remove only Δ at i. The local probe vᵢ tests the X tag for i and the two keys on k[T] 0 0 0 eⱼ 0 for j = 0,1. The zero reader passes for every list. At T the four functions of the X argument must send the selected row or column predicate into Δ. On diagonal inputs they agree on C. Firing even once would fix both e₀ and e₁ everywhere. The input constant e₀ on one block and e₁ on the other would then have nonconstant output, impossible. Thus the probe passes N, admitting literal N before typing c. This gives the diagonal of w in every small interpretation.
3. For a fixed Z predicate take a small reader and any large test. At a missing A test use Rows, which contains Δ. At a missing B test every supplied argument belongs to Sⱼ(Δ). The lemma places that very tuple in both Sⱼ(Rows) and Sⱼ(Cols). These are simple types over B alone, so they have no internal policy dependence. Test the same reader on the entire list first with Rows and then with Cols. The same reply belongs to their intersection Δ. Available tests stay unchanged. This proves small-to-large reader membership. Consequently every large K input passes in the small policy at fixed X,D assignments, exactly as before. Choosing a spare i unused by the two main tags puts the diagonal of w in the large interpretation, now admitting literal N for r.
4. For separation take X at i with Δ, D at R with the bottom-only predicate, and the diagonal handler returning its X input at T and bottom elsewhere. It passes, and each vᵢ fires at its own test. No passing N tuple shows ground at that test in the first position. At R use the result candidate requiring accessibility there. The same local step tests tag N and all observations of j vᵢ. If it fires in the first position, the hidden candidate cannot contain any diagonal probe and must contain the diagonal of w. This makes the recursive result accessible there. Silence gives bottom. Identity fires, and the open equation at p = bottom makes the first accessible entry equal to its own growth. [noFix](../formal/FrontierResearch/Diagonal/Test.lean) contradicts this.

The carrier argument and the three-position counterexample are ordinary proofs pending review. The scoped machine check covers the simple-type equality. From formal/ run `lean -j1 FrontierResearch/UnsafeGuard/Blocks.lean` with Lean 4.33.1. The theorem's axiom readback lists propext, Classical.choice and Quot.sound. There is no change to the root imports or axiom inventory.

The grammar excludes extra variables and quantified inputs. For example at B→Z with Z independently assigned the full diagonal on C, the diagonal identity maps Δ into Z but fails to map Rows into Z. Thus extending this particular input inclusion to arbitrary extra variables requires a new argument.
