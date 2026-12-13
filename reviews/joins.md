# Review of the handler tests

13 December 2026 · [issue 39](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/39) · [proof 0f65b92](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0f65b924aa08e186d476ffeb7b6fe37c4c9ea969) · [results](../results/joins.md)

## First reading without Lean

The first reader started with Problem 17 and the paper. They objected to the type of x[B] on pages 48 and 51, to the classification of J's binder on page 49 and to the direction of transfer on page 50. The following checks resolve each point.

- In q the variable x has type N = ∀D.V(D)→D. Hence x[B] has type V(B)→B and accepts the displayed d. It is not itself a handler. The same specialization at the answer tag explains the semantic application to h.
- From N there are two arrow domains before reaching ∀B in J. They are V(D) and J(X). Counting from V alone would reverse the sign. The paper now gives the path explicitly.
- Take any outer tag and candidate in the large test, and a passing handler there. Keep that pair in the smaller test at the other tag. Only the handler needs to move from large to small. Apply w, which passes the smaller test, to the same pair and handler. The result belongs to the unchanged candidate, as required in the large test. This is the last paragraph of Section 50 and the step formalized in [transfer](../formal/FrontierResearch/Joins/Transfer.lean).

The reader withdrew those objections after reparsing N and independently gave the calculation with h. There was no remaining substantive objection from this reading. The revision parenthesizes the result arrow, states the two signs and the transfer direction, and expands the last equation.

## Source and definition reader

A separate reviewer compared the problem and source notes with [the seven formal statements](../formal/FrontierResearch.lean). They verified the raw βη law and its soundness direction, both program types, freshness against both widths, the final bound variable under substitutions, the semantic handler, the finite observation and the two uses of the step. For the old mixed carrier, check 3 holds and there is no proper closed subtree. Exclusion permits arbitrary a and f for the constructor argument and step body. Specialize them to F(N) and F(X) in the source types.

The reviewer flagged the initial wording of Theorem 29. The combined export uses the generated list of length m+1 for each natural m. The large-test failure is exported separately for every list. The paper and claim now state the exact length result. The [checks](../results/joins.md) distinguish the further consequence of two more general lemmas. No all-pairs exclusion is claimed for the carrier with P(B).

## Attempts to break or extend transfer

An independent attack initially used the test of [C032](../research/claims/C032.md), which admitted only total at the distinguished tag. A constant function does not give that objection here. The smaller test also admits Q with one answer removed. After rechecking, the reader confirmed the following orbit argument at the Church body. This is a semantic example outside Theorem 28.

Take m distinct answers a₀,…,aₘ₋₁ and a private tag T. At ∀B.(B→B)→B→B let z[t] f b return H if t shows T's key and each fʲ b shows the key of aⱼ for 0 ≤ j < m. Otherwise return bottom. This uses a finite conjunction of positive observations. In the smaller test, a removed code cannot appear anywhere in the orbit of a passing function on a passing input. Thus z passes. In the larger test use Q and start with the first code. Choose f to send each marked code to the next, cyclically. Explicitly, return the union of the next codes for all detected keys, empty if none. This is a positive finite construction with the required action on Q. It makes z return H, which fails Q. This disproves unrestricted recovery. [C018](../research/claims/C018.md) concerns a different assumption on the number of rows and does not itself establish this example.

The reader also suggested extending this attack to a typed constructor using a constant handler returning f b. That proposal fails. With identity and bottom, no answer key would be observed. The [checked constructor](../formal/FrontierResearch/Joins/Relay.lean) instead requires P(B) and forwards the type and the last argument. This does not show failure for a closed Church argument.

A separate reader proposed using a smaller family of candidate predicates for the recursor and taking fixed points at proper closed subtrees. We did not accept the general transfer step. Reducing the family can enlarge the set of passing arrow inputs, which can make the arrow test harder. Polarity of a binder's variable differs from polarity of the binder itself. Restricting a tagged predicate independently can also prevent instantiating an open type expression at that tag. A monotone fixed point construction would need proofs of those comparisons and of compatibility with instantiation. None is assumed here. The [proper-pattern failure](../formal/FrontierResearch/Diagonal/Pattern.lean) remains relevant.

The reviews and attacks were internal. No external acceptance or solution of Problem 17 is claimed.
