# Must an intermediate address carry the whole previous observation?

14 December 2026 · 17-ARBITRARY · A125 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7705637604) · proof base 678e167a3225b80b659d4e4c5d77ef0f4d401e39

## Route before implementation

The [structured address in C120](trace-relabeling.md#what-survives-the-identification) resists all the mapped comparisons with the interpretation stopping at type variables. Try reading the actual raw trees all the way down. Use any commutative cost monoid. Assign term and label tokens sets of costs, with a restriction on term tokens. At each term slot the set is the residual of the result set by the prices supplying the demands. Require the same at each type slot, with supplies from the label prices. This is simultaneous at both slots. Each primitive head of the forest should have arbitrary independent prices because the slots commute and nonstationary decompositions decrease. Verify both equations and the freedom at the leaves. Then every closed lambda term should produce only tokens accepting cost zero, since even type application at a compound uses an empty input relation. Each C117 trace would transport the **entire** raw answer, independently of typing.

### A decisive comparison

Use the two-demand diagram of C120 at arbitrary tokens, with no assumption that the initial token is a leaf. Let C be its raw price set and A the one chosen for the intermediate address. Give all the new label demands price zero alone. Use distinct fresh outer term observations with arbitrary prices X and Y and the latter token also as the final address. Write ⊸ as in C119 and + for pointwise sum. The desired equality forced by the trace would be

    F(C) = ((C ⊸ A) + (F(A) ⊸ Y)) ⊸ Y
    F(B) = (B ⊸ X) ⊸ Y.

For X = C take Y = (C ⊸ A) + (A ⊸ C). Each u in C ⊸ A itself belongs to F(A). Hence zero belongs to the right side. On the left side zero in C ⊸ C would force zero in Y. Thus the two comparisons must have costs u,v with u+v=0. Over a monoid where a sum of zero has only zero summands, C = A. Seek a way to remove this last restriction by pulling back prices along a surjective homomorphism from the free bag monoid. Check that residuals by whole bags of prices commute with this change. Pulling back the empty sum may introduce extra costs at zero, so prove the step at the level of implications.

Use this to challenge the actual extra-slot proposal for all programs, including different choices of the labels. Test possible repair by making the address contain the original observation under an extra identity application. Check whether arbitrarily long sequences continue to work. The target remains every representation for one fixed positive body. A raw calculation on a diagram alone is insufficient.

## Result

[C121](../research/claims/C121.md) proves the conditional price identity and excludes the extra-slot address in C120 even for raw traces, with no hypothesis of typing or a split. It also gives two new ways to pass all the tests used in this comparison. Only one of these must agree with the old observation.

### Reading past the variable

A [reading](../formal/FrontierResearch/AddressPrices/Meaning.lean) assigns each term token and each type label a set of prices in a commutative monoid. At a term slot the set at the rolled token must be D ⊸ Z where D consists of all sums obtained by paying for each term demand and Z is the set at the result. Require this also at the type slot with the type demands. These are two equations for the same token. They require no typing or assignment of type variables.

For any raw term, supply environments offering only permitted prices. Application adds prices as in the two equations. At a binder offer the entire permitted relation, using the β equation of the C117 interpretation. A compound type argument has the empty relation so it always obeys its price requirement. Thus every table entry of a program in empty environments permits zero by naturality. Given a trace (p,q), the singleton demand of e proves inclusion from p to q. Every auxiliary request of d is free at price zero because it has a table entry of e with empty demand. The reverse inclusion follows. The open law is used for existence of traces in a split. This comparison holds on any given trace. It also works after all C120 maps. The [application](../formal/FrontierResearch/AddressPrices/Results.lean) checks the full H law and both actual recovery splits.

[Existence on the forest](../formal/FrontierResearch/AddressPrices/Forest.lean) uses decreasing term indices. When the term slot is stationary, read the remaining type slots along their decreasing indices until reaching a stationary empty one, where the price is given by the primitive name. The empty slot equation is the identity. The two slots commute because the type index is separate and

    A ⊸ (B ⊸ C) = B ⊸ (A ⊸ C).

Thus every assignment to the primitive names and type labels gives a reading, called canonical below. This construction includes freedom at every leaf. [Support](../formal/FrontierResearch/AddressPrices/Support.lean) gives a finite bound for each fixed token. Agreement of both assignments below the bound suffices for equality of that token's price set. The bound works in all cost monoids.

### Forcing agreement

Take the two requests of C120 with p now an arbitrary previous token, a an arbitrary address, two new term leaves x,y and the final address y. Give the two new singleton type demands k,u price zero alone. Let C,A,X,Y be the respective price sets at p,a,x,y. Then [the equality](../formal/FrontierResearch/AddressPrices/Diagram.lean) is exactly the one displayed in the plan. Require x ≠ y and that the sets at p and a be unaffected by varying the four new entries of the two assignments. This is the `freeFor` hypothesis. It holds for all sufficiently large indices once p,a are fixed. The two label indices need not differ.

Set X and Y as in the plan. Since u + (A ⊸ C) ⊆ Y for each u in C ⊸ A, u belongs to F(A). Thus every sum of such a u and a member of F(A) ⊸ Y belongs to Y. The right side accepts zero. The [calculation](../formal/FrontierResearch/AddressPrices/Probe.lean) gives zero in the sum defining Y, since zero belongs to C ⊸ C. This proves C = A when a sum of zero forces both summands to vanish.

For any monoid take the homomorphism adding the entries of a finite bag of prices. It is surjective by singletons. [Pulling back](../formal/FrontierResearch/AddressPrices/Pullback.lean) each price set along it commutes with a residual by a whole bag of demands. For one direction, project each supply. For the other, lift each listed price separately and add. This gives **some** preimage of the original price, enough for the implication. It would be false that every prescribed preimage can supply the bag, even the empty one. By [induction](../formal/FrontierResearch/AddressPrices/Lift.lean) the canonical readings at p and a over bags are the corresponding inverse images. The zero sum argument applies to bags. Project back using surjectivity. This proves [equality for every canonical reading](../formal/FrontierResearch/AddressPrices/Fresh.lean) under the stated independence and trace hypotheses.

### Failure of the earlier address

Use just one price, allow every type label and give every primitive name the empty price set. Write Z for the initial token with label i, no term demand and leaf z. It has empty price set. The address z→z, meaning one demand for z with result z, accepts zero. The new pair on Z fails, as its handler accepts. The same pair on the address passes, since its handler fails. Thus the second request in the output with a leaf as final address cannot be supplied, and the output passes. This [rules out](../formal/FrontierResearch/AddressPrices/Results.lean) the C120 extra-slot diagram with **any** indices and any programs. The result does not need the freshness hypothesis.

### Two repairs to the tests

Write store(t) for the token demanding t→t once and returning t. This has price set (D ⊸ D) ⊸ D = D whenever D is the price set of t. Every map of webs leaves a singleton term demand here, separating it from a leaf. Now admit arbitrary prices K and U for the new label demands. The new step on C has the price set

    G(C) = K ⊸ ((U ⊸ (C ⊸ X)) ⊸ Y).

The two-request token has set ((C ⊸ A) + (G(A) ⊸ Y)) ⊸ Y. The [forward inclusion](../formal/FrontierResearch/AddressPrices/Choice.lean) follows as in C120 by transporting a shift through two reversals. Two choices for A give equality.

1. Take store(p). Then A = C, so the first request can use zero. For any k in K and h in U ⊸ (C ⊸ X), the second can use k+h. This proves the reverse inclusion.
2. Take store of the new leaf x prefixed by the type demand u. Then A = U ⊸ X. The old observation need not occur at all in this address. Now U ⊸ (C ⊸ X) = C ⊸ A supplies the first request. For k in K the second can use k, since U ⊸ (A ⊸ X) = A ⊸ A contains zero.

For any web map, pull a reading back by evaluating term images and pricing a type label by the whole supply of its image bag. This is again a [reading](../formal/FrontierResearch/AddressPrices/Repairs.lean). With p the initial Z and the final address y a leaf, [both alternatives](../formal/FrontierResearch/AddressPrices/Results.lean) therefore pass the raw comparison as well as the C120 grades and charged menus under every map. When x and z are different, prices at x and z can separate the second address from Z. This falsifies inferring the price identity from the individual tests alone in the absence of independence.

There is no actual program in either repair. Can two observations be compared jointly so that all requests made of the **same** argument are tested against each other? TLCA 17 is open.
