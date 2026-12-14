# Which observations stay together at one binder?

14 December 2026 · 17-ARBITRARY · A127 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7706633838) · base ea778ba03f310be08e0e8d6a594907af61d6b36a

## Route before implementation

In C119 a single tariff measures the signed total of all the occurrences it prices. What if two occurrences of the **same** bound variable at different tokens have to stay together? Splitting them between two quantifiers can preserve every such total. Seek an invariant forcing their joint observation by a single binder somewhere in every target type.

Use the C117 web and actual program trace. Costs are integers. Require all term price sets to be upward closed. At empty type demand every such assignment is allowed, including arbitrary empty and universal sets. This restriction requires its own proof of closure for compound instantiation. At every nonempty type demand offer a default pair charging the type labels zero and allowing every term token at prices at least zero. Offer a second pair with chosen label prices and chosen minimum term prices. Optionally restrict the second pair to some labels. At an arrow, residuals shift by subtraction of the total shift on the domain. At a binder with both choices, the two shifts combine by maximum since all the sets are upward closed. At an unrestricted binder reindex its prices by translation. Check what becomes of the freedom to choose a different translation at each such binder.

For any source whose default test is the interval from zero up, the trace should require equality with the resulting target expression for all second tariffs. This includes all sources with every visited binder guarded. Look for a necessary occurrence by varying two term prices in opposite directions, then test the sign and multiplicity by varying label prices. Characterize what this implies for a carrier T out of an H(T) split with no restrictions on the representation. In particular, can unrelated quantifiers or repeated smaller observations replace one test with both prices? Check examples where the sums agree for all fixed prices, both recovery splits, and the newer selector control. If an unrestricted quantifier can defeat the obstruction, determine exactly what additional information must be preserved to constrain nesting.

## Result

[C123](../research/claims/C123.md) gives an exact conservation law at arbitrary types and a simultaneous requirement at **every** proposed representation of H. On the Church carrier it rules out the entire two-request pattern of C122 for a child which actually demands its fold. It allows that pattern on the initial examples.

### What is counted

Take a C117 token at a closed type. Descend through universal bodies and arrow results. At an arrow also descend into the domain once for each requested token, with multiplicity. Each entry to a domain reverses sign. A site is a visited universal with its current token. A single binder in the type may give many sites.

For a site with nonempty type demand K, write m for the size of K. Give every label i a price L(i) and every term token z a price P(z). Use arbitrary integers. For the variable introduced at this site alone, sum P(z) over its occurrences in the visited body. Give each occurrence its sign **from the body**, ignoring the sign of the site itself. Subtract the sum of the label prices in K. Call the resulting linear form D. In particular a variable bound by a nested binder makes no contribution to D.

The **profile** is D/m, considered as a function of both tariffs. The count at a given profile is the sum of m over its sites, with the **site signs** from the whole type. Empty demands add nothing. A site with m = 2 may replace two sites at m = 1. Opposite signs cancel. Equality of profiles requires equality on every price assignment, so it tests the whole signed vector of token multiplicities at one binder and the normalized bag of type labels together.

### Price sets

Use [upward closed sets](../formal/FrontierResearch/BinderPrices/Upper.lean) of integers as the prices at each term token, including the empty set and all integers. At an arrow a price r must give price r+s at the result for every supply of the demand at total price s. At an empty type demand quantify over every such term assignment. With a nonempty demand offer just the following choices.

* Every label costs zero. Every term price must be at least zero.
* Each label i costs L(i). Each term token z requires a price of at least P(z).

The variable assignment of a type argument is admissible directly. The interpretation of every compound type is upward closed by induction, including every nested universal with its own choice. The empty tag on compound operands therefore suffices for arbitrary instantiation. [Typing](../formal/FrontierResearch/BinderPrices/Transport.lean) then transports each price through a table entry. The encoder gives one direction. The decoder gives the reverse because each extra request has a zero-cost supply from the encoder with empty input, as in C119.

Set both tariffs to zero for the base test. Say the token is rigid here if its prices in this test are exactly the nonnegative integers. All tokens with nonempty type demands at every visited binder are [rigid](../formal/FrontierResearch/BinderPrices/Rigid.lean). Indeed every visited domain bag can be supplied at zero and at no negative price. An empty domain bag only has price zero. A trace of a typed split carries rigidity as well as all prices, so one can reuse its output even if some new type demands are empty.

### Recovering the count

For a rigid token, the new threshold is the sum over the sites of

    sign of the site × max(0, D).

For the [translation induction](../formal/FrontierResearch/BinderPrices/Shift.lean) allow arbitrary free variables translating their price sets by a fixed integer at each token. Include the signed sum of these shifts in the total, down to each visit at a variable. An arrow subtracts the shifts of all requested domain tokens. At an empty universal use the same assignments on both sides. At a nonempty universal the price translation for the first choice ignores this binder's own variable. The second choice adds D to that translation. Intersecting two translates of the same upward closed set takes the larger shift, even for empty or universal price sets. This proves the formula without having to assign a finite threshold to intermediate sets.

To isolate a proposed profile A/d with integer linear A and positive integer d, [choose an integer tariff](../formal/FrontierResearch/BinderPrices/Separate.lean) g simultaneously separating it from every different profile on either side. For each site the relevant difference is d D(g) − m A(g). To add a new nonzero form to an already separated finite list, take a large multiple of the old direction plus a direction where the new form is nonzero. Every previous nonzero value dominates the perturbation. The new one either dominates it too or is the perturbation alone.

Let f charge every label −1 and every term zero. Thus D(f) = m. Evaluate thresholds at

    n (d g − A(g) f) + i f,     i = −1, 0, 1,

where n exceeds all the masses on both sides. Form the second difference, adding the endpoints and subtracting twice the middle. A different profile has linear or zero contribution over these three points. An equal profile contributes exactly its signed mass. This gives [count equality](../formal/FrontierResearch/BinderPrices/Difference.lean) for each profile, from price equality for one fixed trace. [Every concrete nonempty site](../formal/FrontierResearch/BinderPrices/Witness.lean) gives a permitted profile by taking d = m. The Lean field denomPred stores d−1. A positive count forces a positive occurrence of that profile. A negative count forces a negative one.

### Same total, different grouping

Here is a direct arithmetic check. Take two types, both starting with ∀A.∀B, whose bodies are

    A→A→A→B→A     and     A→A→B→A→A.

The two type demands are the same singleton k. The four term demands are singleton y, singleton x, singleton x, empty, with final result y. Each Boolean test passes since the first demand already requires y at A. Every single fixed schedule gives the same signed total. Yet the first type gives the two local forms −2P(x)−L(k) and −L(k). The second gives −P(x)−L(k) twice. Set P(x) = 1 and L(k) = −1. Taking positive parts gives thresholds one and zero. Thus a split cannot carry this particular token to itself. The types can exchange the last two arguments by a genuine isomorphism. This is an ordinary calculation showing why the choice of tariff matters.

### Every carrier at H

Use the source N(p) of C120. Write k,u for the two label singletons and x,y for the handler and outer results. The selected first map has empty input demand and returns the old token p. For **any** closed T, visiting this token at H(T) [adds](../formal/FrontierResearch/BinderPrices/Layer.lean) one positive profile and one negative one to the counts at T on p.

    positive      P(y) − P(x) − L(k)
    negative      −L(u)

The first map skips its argument. Thus the variable bound at u has no visits. Closedness of T prevents its old observations from changing the local forms. The signs down to p reverse twice.

Take the injection given by the actual split. At any rigid p the new layer is rigid, so the [same injection](../formal/FrontierResearch/BinderPrices/Sequence.lean) can be applied again and the count increments added for an arbitrary finite list. In Lean the tail of the list is performed first. Start at T by skipping every domain on the result path and giving each encountered universal a singleton demand. This gives nonnegative counts. If x differs from y, assigning one to y alone distinguishes the positive profile from every bare negative profile regardless of the labels. Consequently **one output** for the whole list must [contain a positive site](../formal/FrontierResearch/BinderPrices/Retain.lean) for every such entry. At that site the label demand consists entirely of copies of k. The signed multiplicities of y and x at that binder must be m and −m, with all others zero. These consequences follow by varying one price at a time. Intervening layers can repeat labels and coincide on their other data.

The [full H law](../formal/FrontierResearch/BinderPrices/Results.lean) supplies the required split by C100. The Joint and Binary programs satisfy count preservation for their own open splits. No use is made of a reverse conversion or an assumption on how the constructor calls its input.

### A child that uses its handler

Take J = ∀Y.(H(Y)→Y)→Y. One positive site realizing P(y) − P(x) − L(k) with x ≠ y can use the outer Y binder if its demand is nonempty. Otherwise it must occur in a requested input at H(Y). There only the outer binder of H can work. X in the handler is a negative site, and the remaining positive binder of ∀Z.Z→X only has negative occurrences of Z. Pricing y alone excludes that last possibility. At one site different k cannot both fit, by pricing one label alone. Thus for n distinct labels from the sequence one needs [at least n locations](../formal/FrontierResearch/BinderPrices/Capacity.lean). Count one possible nonempty outer site and one location per demanded H input, **including multiplicity**. One request for the fold can have many such inputs.

For an explicit obstruction choose x ≠ y, pairwise distinct k,i,l and arbitrary u. At H(Y) make a shallow token at l with outer result y and one handler at u returning x and demanding none of its three arguments. At J form a [child](../formal/FrontierResearch/BinderPrices/Demand.lean) with label i and result y requesting a fold which takes that shallow token and returns x. Use this child under N with labels k,u and results x,y. All guards are nonempty. The label i contributes a positive pair since the shallow token uses no Y. The label l contributes another, and k contributes the third. The other contributions are bare negatives at u.

Therefore **no trace** of a typed open split can give the C122 output with empty type demand and two singleton-input requests, even if **both inputs, both returns and the final result** are arbitrary. It has just two locations. This is [the three-label theorem](../formal/FrontierResearch/BinderPrices/Three.lean). For the earlier initial child that skips its fold, [every profile count agrees](../formal/FrontierResearch/BinderPrices/Control.lean) in the original C120 diagram, including the structured returns. Agreement of counts alone supplies no program.

### A limit on nesting

The following ordinary control came from independent review. Put I = ∀Z.Z→Z. Use the empty type demand with a single term input equal to the result at I. For every permitted upward assignment, zero pays for this identity. Choosing the nonnegative prices forces a nonnegative price for it. So its threshold is zero and it has no counted sites. For a closed C compare the H layer with a token of

    (∀B.C→I)→∀A.A→A.

Demand one argument, at label u, requiring p at C and returning that identity token. Use k for the right binder with input x and result y. This has exactly the counts of N(p), including those at p. For a rigid p the two thresholds at zero tariffs agree and hence so do all the two-schedule tests. Here the positive and negative binders are in separate branches. There is no claimed split between these types.

The result proves simultaneous retention in one token of an arbitrary type. It does not establish nesting of the sites or bound the sizes of the bags an actual term can request. Can one force dependence of a later private choice on the same earlier choice in a way that cannot be distributed over separate inputs? TLCA 17 remains open.
