# Can one token carry the entire test?

14 December 2026 · 17-ARBITRARY · A121 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7703342253) · base 48b1cebbb370bc1db624799e8968a86848aaefdf

## Route before implementation

[C116](../research/claims/C116.md) extracts a finite list and one token from that list that copies an arbitrary input observation exactly. The membership test uses the whole list. Revisit [A014](../research/approaches/A014.md) with exact multiplicities. Count contributions of the input to the composite, allowing arbitrarily many auxiliary demands on the encoded value.

First work at one coordinate. This is a **different model**, so even a successful proof will not imply that the list of C116 can be shortened in its original interpretation. Recover a row variant if a useful obstruction depends on earlier coordinates.

### Terms

Choose a set D of term tokens, a set L of type argument tokens and bijections

    (finite multisets of D) × D ≅ D
    (finite multisets of L) × D ≅ D.

A token at an arrow is a finite multiset of demands on the argument and one result token. Use the other bijection at a universal binder. For any commutative monoid R of costs, an interpretation associates a set of costs to each token. A use of a variable takes the specified token at its prescribed cost from the environment. To apply a function, add the cost of one function token and the costs of providing the requested arguments, with repeats counted. Interpret each type variable by its supplied assignment. Interpret every compound type argument by the empty set of tokens.

To abstract a term or type parameter, extend the cost monoid by the product with the free commutative monoid on the appropriate tokens. Lift the old environment at zero extra cost, charging one singleton at each use of the new variable. The resulting coefficient at a given multiset of demands is the cost assigned to the corresponding function token. Check the two η rules directly. For β, prove naturality along relations on cost monoids preserving zero and sums exactly by relational composition. The relation evaluating a formal multiset against an actual argument is one such relation. Check capture-avoiding substitutions at both sorts and open congruence. A model with no token sets satisfying the displayed bijections would be vacuous, so require an explicit nonempty instance.

### Typed tests

At trivial cost interpret a type by a set of term tokens. A function token belongs if supplying it entirely from the domain forces its result into the codomain. At a universal take the same implication simultaneously for every pair of type argument and permitted predicate. The empty type argument must admit every predicate, including those of arbitrary compound types. Check the fundamental theorem for System F, particularly abstracted functions and type instantiation.

### Exact occurrence

Fix e,d closed splitting S into T on a variable. Interpret the free input to the composite at costs in the free commutative monoid on D, charging a singleton per use. By the open inverse, output p is supplied at cost exactly [p]. In the multiset requested by the decoder, exactly one token q supplied by e must use this resource. Every other request is supplied without using the input. These latter tokens should belong to T for every interpretation by typing at the empty input. The same decoder token therefore forces q ∈ T to imply p ∈ S. The resource-[p] supply in e gives the converse. Try also to show that the **only** way for e to supply q uses precisely [p], by feeding the same decoder with any alternative supply and using the open law again.

If so there is a token injection preserving all these tests simultaneously. Check the specializations at H and the two genuine recovery examples. Test invariants of the actual bijections, for example assigning additive weights to tokens so that the weight of a result equals that of the function plus those of the arguments. Determine whether any such invariant prevents transport of every H(T) token for all finite T. No bound on the number of auxiliary calls may be assumed.

### Additional test at the implementation stage

The exact-use argument has a useful numerical consequence. Put signed integer weights on tokens. The weight at a rolled slot must be the weight of its result minus the sum of the weights of its bag, whether this is a term or a type slot. A closed term can then produce only tokens of weight zero. Prove this by extending a cost homomorphism R→ℤ by the weight of the fresh bag under either abstraction. The token carrying a single occurrence must have the same weight as the original one.

For an inhabited instance take term tokens ℤ×ℕ with weight given by projection and nominal type tokens ℕ with an arbitrary chosen weight function. Use a bijection between bags paired with naturals and the naturals to store the bag and the result's second coordinate. Subtraction gives the first coordinate. Test whether a nonzero weight can distinguish membership when it occurs inside an otherwise complicated token. A limit to check is that a general weight-preserving injection of token sets need not arise from a typed map.

## Result

[C117](../research/claims/C117.md) establishes the single-token transport theorem in this interpretation. There is one injection per web. Every policy and every compatible grading on that web work with the same injection. This concerns the exact resources model. The row model of C116 still has only the earlier list result.

### Reading the interpretation

A [web](../formal/FrontierResearch/ExactResources/Application.lean) has sets D and L and the two displayed bijections. Use any commutative monoid R as costs. A value over D is a relation between D and R. A [bag](../formal/FrontierResearch/ExactResources/Bags.lean) is a finite list modulo permutation alone. A [supply](../formal/FrontierResearch/ExactResources/Gather.lean) of the bag at cost r consists of one occurrence from the value for each member, with costs adding to r. For a function token encoding (k,q), a use at cost i and a supply of k at cost j produce q at i+j. Type application uses L for the bag. Variables read the supplied relations. Complex type arguments have empty relations.

Under abstraction over A, either D or L, use R × Bag(A). Lift all earlier values with empty extra bag. For each token a of the new variable give just the cost (0,[a]). The [coefficient of (k,q)](../formal/FrontierResearch/ExactResources/Meaning.lean) at r is given by the body's coefficient of q at (r,k). The inverse slot laws give η for both sorts. For β take a [change of costs](../formal/FrontierResearch/ExactResources/Relation.lean) relating (r,k) to r+s for every supply of k by the actual argument at s. The bag sum lemma makes this preserve zero and sums exactly, in the sense of relational composition. Naturality of interpretation holds by induction, extending a change with the identity relation on any new bag. Evaluation therefore removes the extra coordinate from earlier variables and replaces the fresh variable by its actual value. The [conversion proof](../formal/FrontierResearch/ExactResources/Conversion.lean) checks both weakenings and both substitutions at arbitrary depth. The equality holds for open terms.

A [policy](../formal/FrontierResearch/ExactResources/Types.lean) specifies allowed pairs of a subset of L and a predicate on D. With the empty subset it must allow all predicates. Interpret a type variable by its assigned predicate. At U→V, a token encoding (k,q) passes if permission for every member of k at U implies permission for q at V. At ∀A.U the analogous implication must hold for every allowed pair, using the first component to check the bag and the second as the new predicate. The [typing proof](../formal/FrontierResearch/ExactResources/Typing.lean) handles arbitrary cost monoids and arbitrary instances. At abstraction one can offer all the allowed tokens of an argument at cost zero.

### Where the single token comes from

For a closed program e write E(q,k) for the presence of the function token encoding (k,q) at zero cost. Closed programs interpreted in the empty environment have only cost zero. This follows from naturality along the change mapping everything to zero. Use as input the relation charging the singleton [p] for every token p. Supplying any bag k now costs precisely k. Thus applying e to the input [gives E itself](../formal/FrontierResearch/ExactResources/Programs.lean) as a relation with costs in Bag(D).

Suppose d(e x) = x on the free variable, with e:S→T and d:T→S closed. Fix p. The composite has p at cost [p], and at no other cost. Its derivation uses one function token of d and a bag of requests to E. Since bags add without cancellation, just **one occurrence** in the bag costs [p]. Let q be that requested token. We have

    E(q,[p]),
    D₀(p,[q]+k),
    a supply of k by E at zero cost,

where D₀ denotes the corresponding table of d. The [occurrence argument](../formal/FrontierResearch/ExactResources/One.lean) allows k of arbitrary size and arbitrary repetitions. If E(q,r) for any r, the very same decoder request and zero-cost supply would give p at cost r. Hence r = [p]. In particular the auxiliary supply cannot contain another q. On every input relation with bag costs, the output at q is exactly the input at p, cost by cost.

For any policy, if p passes at S then q passes at T by typing of e. Conversely all occurrences in k are supplied without using any input to e. They pass at T by typing since their input demands are empty. If q also passes at T, the displayed decoder request proves passage of p at S. No extra membership tests remain. Choosing one such q per p gives an injection, since the singleton bag determined by q recovers p. The choice uses no policies and has no asserted algorithm.

### Signed weights and nonvacuity

A [grading](../formal/FrontierResearch/ExactResources/Weight.lean) assigns integers to both sorts of tokens, with weight of the function token plus total weight of the bag equal to weight of the result. Given a homomorphism on costs to the integers, require each occurrence of an environment value to have its token's weight. Both applications preserve this. At either abstraction extend the homomorphism by adding the bag weight at the new coordinate. The lifted and fresh variables then obey the requirement. With no environment entries and the zero homomorphism, every produced token has weight zero. In particular E(q,[p]) implies equal weights of q and p. The injection works simultaneously for every compatible grading of the same web.

For [the instance](../formal/FrontierResearch/ExactResources/Instance.lean) let D = ℤ×ℕ with the first coordinate as weight. Take L = ℕ with arbitrary assigned weights. Finite bags of either set have an injection into ℕ by choosing representatives and [coding lists](../formal/FrontierResearch/ExactResources/Count.lean). For an injection f of pairs (bag,natural number) into ℕ, move all nonempty-bag pairs via f, as well as each (empty,f(x)) when x is moved. Leave all other empty-bag pairs at their original natural numbers. The two parts are disjoint and cover ℕ, giving a bijection. Store the bag and the result's natural coordinate this way. Use the result's integer minus the bag weight for the remaining coordinate. This gives the required two slots. Every integer occurs.

### Application and limit

At every proposed full definition of H use [the decoder of C100](../formal/FrontierResearch/CarrierAmplification/Full.lean). Thus any closed carrier T must have this injection from H(T) tests to T tests with the actual constructor as e. [Joint and Binary](../formal/FrontierResearch/ExactResources/Results.lean) also have the injections at their respective recovery bodies. The theorem uses no hypothesis on iteration and no bound on the number of auxiliary demands.

This does not yet show a token profile of H(T) that T cannot express. In particular the unrestricted empty-tag predicates can make independent choices at many tokens. The next question is whether fewer such choices suffice for typing and prevent the transport by a single actual token. The original problem remains open.
