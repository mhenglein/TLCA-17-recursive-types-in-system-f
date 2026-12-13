# The reader ∀Z.(I→Z)→Z at both signs

13 December 2026 · 17-selector-reader · [issue 61](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/61) · [verification](../results/selector-reader/verification.md)

**The full open rule fails when I and B are the only allowed closed proper subtrees and the negative binders are safe.** This includes an inhabited carrier with B at both signs and closed terms of both required program types. The same model validates the open reader retractions and the shared pairing from [issue 62](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/62). The proof uses the full equation at its final step.

## Exact claim

Use the [project question](../research/problem.md), the [source comparison](../sources/components.md) and [C031](../research/claims/C031.md). Put

```text
I = ∀X.X→X
B = ∀Z.(I→Z)→Z
```

Let D be a closed System F type. Inspect every proper subtree of D, also inside closed children. If a subtree is closed when detached, require literal equality to I or B, up to bound names. Either can appear at either sign any finite number of times. D itself is exempt. Start positive and flip at each arrow domain. For every negative ∀X.T follow the results of arrows and the bodies of quantifiers in T. In each domain along this path the occurrences of X must be positive relative to that domain. Zero occurrences are allowed.

There are no closed terms satisfying both typings and the equation

```text
c : F(D) → D
r : ∀Y.(∀X.(X→D)→(X→Y)→F(X)→Y)→D→Y
r[Y] g (c p) =βη g[D] id_D (r[Y] g) p.
```

The result type Y, step g and input p stay free. The map back is the identity and the recursive argument is the same r[Y] g. The test uses term and type βη conversion with unrestricted impredicative instantiation. [SelectorReader.noRule](../formal/FrontierResearch/SelectorReader/Law.lean) allows the constructor input and step body to be specified independently. The displayed version specializes those parameters so the equation has its intended typing.

## A new inhabited test

Use the carrier family of [issue 59](selector-arrows.md) with its first missing component. Write

```text
U(A) = B → A
P(T) = ∀Z.Z → T
M    = ∀A.((P(U(A) → U(A)) → A) → A)
G(X) = ∀Z.Z → (X → Z) → Z.
```

The two copies of U(A) place B and its child I at both signs. All intervening types use A when detached. For every test R on signs and detached types, [Carrier.signs](../formal/FrontierResearch/SelectorReader/Carrier.lean) proves

```text
covers(R,+,M) ↔ (R(+,B) ∧ R(+,I)) ∧ (R(−,B) ∧ R(−,I)).
```

No tree of selectors and arrows parses B. Its outermost quantifier binds the result of an arrow whose input is itself an arrow. Lean rules out coverage of M by that grammar, by a positive-only list, by one exact type and by the bare, returning, Mendler iterator shape and fibre body tests in the repository. These are statements about the named predicates. They do not assert priority over every possible method.

The [test programs](../formal/FrontierResearch/SelectorReader/Programs.lean) are

```text
seed      = ΛA.λh. h (ΛZ.λz:Z.λu:U(A).u)
c p       = p[M] seed (λm:M.m)
r[Y] g m  = g[Y] (λ_:Y.m) (λy:Y.y) zero_Y
zero_Y    = ΛZ.λz:Z.λs:Y→Z.z.
```

Lean checks seed : M, c : G(M)→M and r at the displayed recursor type for G. The constructor maps zero to seed and an open successor of m to m. The exclusion quantifies over **every** typed pair on M. It does not depend on these particular programs failing. Using G avoids the empty-recursion-type issue for P at an inhabited carrier.

[Control](../formal/FrontierResearch/SelectorReader/Control.lean) tests actual type applications at ∀Z.(X→Z)→Z and at a pattern for M containing this compound hole. With X filled by I, their tags are B and M. It also checks a whole variable assigned B. The same sites pass before and after the guard, even for a receiver rejected by the earlier syntactic test. As a negative control, the small candidate is good but forbidden at B. Let ident = ΛX.λx:X.x. The typed term ΛZ.λf:I→Z.f ident has a visible token that small rejects.

## Why the earlier method stops

For a free type tag Z, the unrestricted candidate containing bottom and exactly the outputs of a function x on the I inputs is a legal test in the old model. It forces a B value applied to x to give bottom or an actual output. The finite choice argument for selectors supplies no bound on that image. Closing the image under increasing unions leaves a missing implication back to membership in the original candidate. I did not use such an implication or assume that every image is closed. This is a gap in that route, without a general impossibility claim.

The repair changes the class of reducibility candidates. It must therefore prove substitution and typing again. It also needs a different guard and answer candidate. The following is the ordinary argument corresponding to the Lean files.

## Observable values and candidates

Use the repository's [token model](../formal/FrontierResearch/Model.lean). A value is a predicate on finite tokens. A closed value contains all consequences of its tokens. Bottom is empty. A token is ground or an arrow from a finite list of requests to another token. Application f x contains b when f contains an arrow to b with every request in x. Write point(a) for all consequences of a and hull(S) for the consequences of tokens in S. Abstraction evaluates a function at the hull of an arrow's requests and checks its result token, with ground treated as an arrow from no requests to ground. Functions used under abstraction have finite support for each successful observation.

1. [Code](../formal/FrontierResearch/SelectorReader/Code.lean) starts from the structural keys of Diagonal. Write H(t) for the arrow from the one request ground to the [old key](../formal/FrontierResearch/Diagonal/Code.lean) of t. The new key K(t) is the arrow from the one request H(t) to ground. A type tag is point(K(t)). It carries K(s) exactly for s = t, and carries H(s) for every s. Define tick as the point of the arrow from the one request ground to ground. It carries every H(s) and no visible token.
2. [Visible](../formal/FrontierResearch/SelectorReader/Visible.lean) calls a value clean when it has no key. A legal input is closed and either clean or an exact tag. No legal input contains ground. Ground is visible. An arrow is visible if its result is visible and some one legal input meets the entire request list. In particular all keys are visible. Write x ≼ y for inclusion on visible tokens. Application to the same legal input preserves ≼. Ordinary token inclusion implies ≼.
3. A candidate contains bottom. It is good if it is downward closed for ≼ and its closed members are clean. The principal predicate of z is x ≼ z. It is good for clean z. Small is the principal predicate of bottom. Even tick passes small. A policy specifies candidates per type tag. Call a policy sound if all admitted candidates are good and some closed type tag has an admitted candidate.
4. [Policy](../formal/FrontierResearch/SelectorReader/Policy.lean) interprets an arrow by testing all closed inputs passing its domain. A universal tests every closed type tag with every admitted candidate there. Variables use the assigned candidates. At a sound policy with good assignments the interpretation is good at every type. For an arrow, evaluate at tick, which passes every good domain by downward closure. For a universal use an active tag. Either input supplies all H(s). A raw key in the function would thus produce ground in a clean closed result, impossible.
5. On compound types, raw matching keeps bound variables literal and reads free variables by their keys. It combines the matches structurally. A variable at the root returns its environment value. [Matching](../formal/FrontierResearch/SelectorReader/Sub.lean) respects type substitution even with arbitrary closed **raw** environments. These can supply conflicting keys. The [conversion proof](../formal/FrontierResearch/SelectorReader/Sound.lean) therefore applies to open βη without requiring a typing assumption on the environment. For [typing](../formal/FrontierResearch/SelectorReader/Typing.lean) use exact tags and agreeing candidate assignments. At each instantiation the policy must admit the interpretation of the entire actual type expression at its filled tag. This obligation is called accepts. The rest of the typing induction is uniform, with no restriction on the instantiation rule.

## Simultaneous bounds

[Bounds](../formal/FrontierResearch/SelectorReader/Bounds.lean) uses two families A,C indexed by the two slots I,B. Let act(f,t,x) = f (code t) x. For slot I the input test In(P,R,x) means R(x). For B it means R(x y) for every closed y passing P. Define F(A,C) at either slot by the following tests, always for closed clean x.

* At every closed t distinct from I,B and every good q, require In(C(I),q,x) to imply q(act(f,t,x)).
* At t = j for j in {I,B}, require In(C(I),A(j),x) to imply C(j)(act(f,j,x)).

F reverses inclusion in A and preserves it in C. The I domain in the B test occurs under two reversals. A predicate is complete here if it contains every value whose visible tokens each occur in some member. It contains bottom, is downward closed and contains the union of its closed members. This union is closed and is their greatest member for ordinary inclusion.

If C is complete in each slot then so is F(A,C). Each visible result token uses a visible token of f, because its two arguments are legal. For a selected tag use completeness at the output. For a free tag first retest with a principal candidate. At I take its generator to be x. At B take

```text
z = x (largest C(I)).
```

The original input test implies q(z), hence z is clean. Every allowed y is included in that greatest input, so x y ≼ z. Thus x passes the principal test. Every contributing member of F(A,C) sends x below z. Their visible contributions still lie below z, and downward closure gives q of the result. The arbitrary q itself need not be complete.

Take L as the pointwise intersection of A and U the pointwise union of C over all pairs satisfying

```text
A complete,   F(C,A) ⊆ A,   C ⊆ F(A,C).
```

The pair (L,U) satisfies the same bounds by variance. Applying the two operators once gives another such pair. Extremality gives L = F(U,L) and U = F(L,U). To see completeness of U, enlarge U to values covered token by token by U. This enlargement is complete. The lower bound is preserved by variance and the upper one by preservation of completeness. Extremality includes the enlargement in U. Swapping L and U is now allowed, so L ⊆ U.

## Recovery and literal types

[Cuts](../formal/FrontierResearch/SelectorReader/Cuts.lean) uses one projection sequence for all tags and both slots. The zeroth projection contains every token if its input has ground and none otherwise. At depth m+1 use the abstraction x ↦ cutₘ(f (cutₘ x)). On closed values the projections are closed, below the input by token inclusion, and increasing. A token is recovered by its syntax size. In the arrow case all requests and the output token are smaller. Their induction hypotheses recover the input hull requests and then the output. The increasing union equals the original value, even on invisible tokens.

[Recovery](../formal/FrontierResearch/SelectorReader/Recovery.lean) proves simultaneously that cutₘ sends each closed U member into L at the same slot. A closed U member cannot carry a key. Test at a free tag with small and bottom. A key would produce ground at the tag and hence ground after that input. At depth zero the projection is therefore bottom. At depth one the two applications also give bottom, since the tag cuts to bottom and f applied to bottom cannot contain ground by the same free test.

For depth m+2 the output at t,x lies below cutₘ(act(f,t,cutₘ x)). This uses monotonicity and the fact that cutting the tag can only remove tokens. Use the induction hypotheses at every depth up to m to move inputs across the two interval tests. For B at m = 0, a clean input cuts to bottom. For m = j+1 a closed U input y at I first becomes cutⱼ y in L. Applying x and cutting the output sends a selected U result into L. For a free output q use downward closure instead. Now use the U test on f and project its output once more. Completeness recovers L on all closed U members. The reverse inclusion is already available. All inputs and the relevant function outputs in the tests are closed, so this gives the exact equation L = F(L,L) on **all** values.

Admit precisely the good candidates pointwise equal to L at I and B. At other tags admit all good candidates. [Literals](../formal/FrontierResearch/SelectorReader/Literals.lean) first identifies L(I) with the ordinary interpretation of I using the fixed point equation. It then identifies L(B) by interpreting I→Z under the extended assignment, using independence of the closed type I. The clean input premise follows from goodness of the domain interpretation.

To check an actual type expression filled to either tag, compare it with the literal recursively. At a substituted variable use the agreement of the assigned candidate with the literal. The arrow domain reverses the comparison, and the result preserves it. Under a binder use the same fresh candidate on both sides. Every closed hole below either literal is covered. This gives both directions, including for an entire variable. For all other tags goodness of the interpretation suffices.

## Guard and contradiction

For D distinct from I,B choose two different closed tags a,b outside D,I,B. [Traps](../formal/FrontierResearch/SelectorReader/Traps.lean) defines a token at each result type, parameterized by a tag t.

* A variable requests the key of I and returns ground.
* An arrow requests nothing and continues at its result.
* A universal requests the key of t and continues in its body.

The two point values at D are clean. They have no common visible token. Following arrow results in a closed D must reach a universal before a free variable. At that universal a common visible token would provide a single legal input with both keys. Any passing value at D rejects its corresponding token when small is admitted at t. Feed bottom at arrows and t with small at universals. The terminal variable would have a visible observation in small.

Take w = c bottom in the model. At D require the candidate to contain w or one of those two point values. [Guard](../formal/FrontierResearch/SelectorReader/Guard.lean) recovers each lost test at a safe negative binder by adjoining first one principal predicate and separately the other to the original candidate. Both enlargements are good. Their intersection is the original candidate since anything below both points is already in small. Safety lets the original arrow-domain arguments pass in both enlarged tests. The positive direction simply restricts the tests. This gives both directions at I and B and transports the same increasing recovery sequence across the guard. At the positive root D it carries the constructor result w into the guarded interpretation. For substitution to D, a whole variable has its own guard. A compound pattern accepts w by comparison at proper subtrees. This discharges accepts for the guarded policy, so typing applies to r at every instance.

The [answer candidate](../formal/FrontierResearch/SelectorReader/Answer.lean) contains clean x missing at least one observation of the form “apply x to m copies of the B tag, then to the I tag, and observe ground”. It is good. Define grow(x) to answer every observation on receipt of the I key and to return x on receipt of the B key, taking the union if both keys occur in a raw input. It is clean, has the observation at zero and shifts the remaining observations by one. It preserves the candidate and has no fixed point in it.

Choose the result tag a with this answer candidate. The [step](../formal/FrontierResearch/SelectorReader/Probe.lean) returns bottom unless its type argument carries the D key and the map back transmits each of the two tokens on its corresponding point. On success it returns grow(u w), where u is the recursive argument. These tests need finite support. A passing map back cannot transmit a token on an accepted point, by rejection at D. Thus success forces the input candidate to contain w. Typing puts the result of r on this step and w in the answer candidate.

Finally evaluate the open equation with p interpreted by bottom. The D tag and identity map trigger both tests. The recursive argument and w are unchanged. The equation forces x = grow(x) for exactly that result x, a contradiction. For D itself equal to I or B the [earlier theorem](../formal/FrontierResearch/SelectorArrows/Law.lean) already applies, since all proper closed subtrees are selectors.

## Positive control and limit

At the [#62 handoff](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/06a0c594e79279835f78377ca7c423e0c83d6181/formal/FrontierResearch/FiniteSpecialisation), the two reader types have respective carriers T. Both have closed maps C and D′ with D′ (C f) =βη f for a free reader f. [Pairing](../formal/FrontierResearch/SelectorReader/Pairing.lean) takes just the typings and this open equation for the Boolean reader. It proves the two projections and their validity in the new model. With Bool = ∀Z.Z→Z→Z and the usual first and second selectors,

```text
Pair x y = C (λb:Bool. b[T] x y)
Left t   = D′ t true
Right t  = D′ t false
Left (Pair x y)  =βη x
Right (Pair x y) =βη y.
```

[Reader62](../experiments/selector-reader/Reader62.lean) checks the actual #62 programs separately. Thus a single closed pairing and both projections exist for that T with arbitrary open x,y. Soundness works in every valid raw environment, even when the two variable values have no typing hypotheses. Both reader pairs pass before and after guarding M. The quantified reader carrier meets the new exclusion hypotheses. The Boolean carrier has a detached Bool outside this scope. The finite-selector result used in #62 excludes full recursion on both.

That revision also has a separate joint example. Its constructor supports recovery and the iterator equation without the map back. The model validates both by open soundness. The joint carrier fails negative safety. The present theorem does not exclude that carrier. These are positive controls only. No separate fixed-constructor argument is used here.

There is a further consequence of [the target theorem in #62](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/06a0c594e79279835f78377ca7c423e0c83d6181/formal/FrontierResearch/FiniteSpecialisation/AtTarget.lean). Put

```text
T(U) = ∀A.(∀X.(X→U)→(X→A)→P(X)→A)→A.
```

For any closed U meeting our two hypotheses, there cannot be closed e : T(U)→U and d : U→T(U) with d (e x) =βη x for free x : T(U). The imported theorem constructs both programs and the full rule **at U** from these assumptions. Apply noRule to that target. The separate check Reader62.target proves this consequence. Safety is required at U, with no such assumption on T(U). The earlier open reader retraction has source P(U) and does not supply this stronger hypothesis.

**Scope left open.** This adds B and its inner I as a separate case. It gives no general theorem mixing B with all the components of #59. In particular, try replacing I by Bool inside B. The current two slots do not handle its two arguments. A free binary selector test can use the union of two principal predicates, but that union need not have a greatest member. Can a replacement for the greatest input support the same reader bound and the two guard tests? Negative binders outside the stated safety condition and unrestricted TLCA #17 remain open.
