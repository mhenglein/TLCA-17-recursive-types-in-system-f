# Recovering universal binders from order

13 December 2026 · 17-AF · [issue 32](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/32) · A032 · codex/tlca-17-axes · main 81c998deae54d9c0382dbdb2c66ecbd30b845de2

## Exact target

If any two System F types A,B in the same type context have closed-in-terms maps inverse on open variables in both directions, then the counts of universal binders on their result spines agree. Use unrestricted explicit type instantiation and raw term and type βη. Take A=P(T) and B=T to distinguish the two for every finite T. This is an independent formal proof of an implication of known isomorphism results. Test precisely which steps require both equations.

## Plan before implementation

In the [filter model](../formal/FrontierResearch/Model.lean) compare values closed under token entailment by inclusion. Write H for all tokens, ⊥ for none. A token is an infinite list of finite requirements, one per argument position, eventually empty. The ground token requests nothing. A requirement of the ground token in position i gives the special token qᵢ, with no other requests. Write Qᵢ for the consequences of qᵢ. Let Eᵢ contain all tokens making a nonempty request at i.

1. Use binary meet-primality of a nonempty proper closed value U. If the intersection of two closed values is inside U, one of the two is inside U. An order isomorphism carries these primes to primes. For Qᵢ and Eᵢ, merge two failing tokens by concatenating their finite requests at each position. Failure persists and the merged token follows from each of the two. This proves primality by contraposition. Qᵢ asks for some request at i entailing ground. Eᵢ asks for any request there.
2. If U is prime and a token t belongs to U, some position j with a nonempty request in t has qⱼ in U. Split the token between the first position and the tail. Its principal value is the intersection of the two principal values. Keep a part in U by primality. Stop at a nonempty single request position. An all-empty list would put ground in U.
3. Thus Qᵢ are exactly the minimal primes by incomparability. Eᵢ is the greatest prime with only Qᵢ among its minimal primes. Any order isomorphism permutes both sequences by the same permutation. No use of preservation of arbitrary unions of values is needed.
4. Use only tag bottom with every unary candidate containing bottom. Assign each free variable the same candidate containing only bottom and Q₀. Show that Eᵢ passes the test at T exactly when position i along its spine is a universal binder. Application discards one earlier position. At position i the value returns bottom if given bottom and H otherwise. A universal receives bottom. For a term argument one can choose a nonempty passing value at every possible input type, by structural induction with this fixed assignment. H fails at every result type. Beyond the end of the spine Eᵢ is neither bottom nor Q₀.
5. Interpret the two maps with tags bottom. The open equations hold at arbitrary raw closed inputs, giving a monotone isomorphism. Typing implies that passing values go to passing values. The corresponding positions therefore match all spine binders, in both directions. Count them by the existing count function. P(T) adds one binder.
6. Use the constant embedding in the opposite direction in [C001](../research/claims/C001.md) and the [source specialization](../research/claims/C002.md). If a local embedding existed, there would be mutual retractions but no isomorphism, just as required by the route in TLCA 21. Never appeal to its open conjecture. A stronger implication for a one-sided split needs an independent proof.

## Tests

Include repeated or vacuous binders, arrow positions, positions after the final variable, all closed vacuous types and open type parameters. Test a nonidentity isomorphism and an actual split with unequal counts. Check whether the encoder of a split must preserve minimal or maximal primes. Avoid deducing nonexistence of any split from nonisomorphism. Compare with primary sources on the known classification, review independently, use a clean build with exact audits, kernel replay and one-command reproduction, verify links, PDF, hashes and CI.
