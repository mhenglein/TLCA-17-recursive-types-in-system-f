# What must a single transported observation repeat?

14 December 2026 · 17-ARBITRARY · A122 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7703978636) · base 12119b16035c83c14ec1aa5165fa61bed04b3903

## Route before implementation

Use [C117](../research/claims/C117.md) with term tokens equipped with a natural number called the head. Rolling either kind of slot preserves the head of the result. This can be done by pairing a natural number with each of countably many indices and using the counting construction of C117 on the indices.

Select an arbitrary set of active heads. Require **every** predicate offered at a universal to hold at all tokens whose heads are inactive. At the empty type argument allow every predicate with this property. Also allow one private argument with one such predicate, fixed for the test. With a suitable choice of that argument, each type slot with nonempty demands can see just that predicate. Check that every compound interpretation again admits every inactive head, even if the arguments demanded by the token are active. Then the C117 proofs of typing and transport should apply with the new restriction.

### The family of observations

Start at any closed T with a token testing a single bit at a chosen head. At a universal force a private argument. At arrows use no demands. Build a token at H(T) whose answer for the same private predicate satisfies

    answer at fresh head a  or  (no answer at fresh head b and the old test).

Require one handler, using the first map and no other arguments. At this handler make no use of its type parameter. The first map has no demands on its argument. The two new heads occur at the result and the handler's result. Apply the *same* injection obtained from the alleged H split to return to T. Repeat with two further fresh heads each time. The injection depends on the web and programs but should be independent of which heads are active.

Give every active head the answer false, except for a bit at head zero. Vary just this bit. After k rounds, the bit must affect the result when all 2k+1 heads are active. Deactivate any one of them, forcing every occurrence of that head to be true even in the unrestricted choices of predicates, and the dependence must disappear. This tests the same token under all deletions.

### Proposed obstruction and its risk

At a token of T follow the result components at both kinds of binders. Each demanded token at an arrow is a separate subtree. Consider the head at the end of each such path, including the initial result. If active heads never repeat on separate branches, the unrestricted predicates in scope at a universal should be choosable independently on each branch. Test this carefully. One possible proof simplifies their positive and negative uses separately. Another is to keep just the branch on which the bit changes, deactivating all side demands. An inactive demand always succeeds. Check the choices of the universal on both sides, especially if the formula originally had a true answer using an alternative failed premise.

If the dependence always survives with at most d(T)+1 heads on one branch, the transported token must repeat active heads once 2k exceeds d(T). Seek a stronger statement locating actual sharing between different occurrences of a binder, or forcing a bound on how many labels must be repeated. A raw observation with repeated heads is possible. In particular in λx.λh.h x with the projection y ↦ y id, even a token used once can appear three times in the intermediate token. Test this with actual programs before inferring any freshness claim from singleton demand. The aim remains the exclusion of all representations. A repetition requirement without a contradiction is only a necessary condition.

## Result

[C118](../research/claims/C118.md) proves the sharing condition, including the proposed continuation control. It also proves the dependence result for **every** choice of the active set on the same web. The test names at a new stage are new in the formula. The proof never assumes that the earlier intermediate token lacks those names.

### A restricted family closed under instantiation

In [Menu](../formal/FrontierResearch/MarkedObservations/Menu.lean), the name of a token is unchanged on taking its result in either slot. A menu gives a set S of active names and a private predicate B true on every token with inactive name. At the empty tag admit every predicate with this property. At the full tag admit B alone. These two tags differ since there is a distinguished type token. A bag with a member forces the latter choice. The result condition on names proves closure by induction on types. At a token with inactive name the answer on the result side is already true, independently of any demands. This gives [typing](../formal/FrontierResearch/MarkedObservations/Typing.lean) for arbitrary instantiation. In the argument of C117 only typing changes. For a given trace the other decoder requests still pass at T by typing e at the empty input. The same injection transports all these menus in both directions.

### A test of all intervening markers

Write bᵢ for B on one fixed token named i. For any closed T form p₀ by following its result, using a singleton type demand at each universal and no term demands. Finish with the chosen token named 0. This gives the answer b₀. Write f for a selector of traces of the alleged split H(T) ≤ T. In [Probe](../formal/FrontierResearch/MarkedObservations/Probe.lean) the next token pₙ₊₁ is f applied to a token of H(T). It guards both quantifiers, demands one handler, and in that handler demands just one first map. The map takes no input and returns pₙ. Its answer is therefore the old answer. The handler and outer result are the next two chosen tokens. Under *every* menu the answers satisfy

    a₀ = b₀
    aₙ₊₁ = (aₙ → b₂ₙ₊₁) → b₂ₙ₊₂.

[Bit](../formal/FrontierResearch/MarkedObservations/Bit.lean) sets B true at inactive names and false at active names, with a switch at name 0 when active. The answer changes when the switch moves precisely if S contains every name from 0 through 2n. At an induction step a change survives exactly when both new answers are false. There is no finite search or bound on the number of rounds.

### The upper bound without sharing

A [visit](../formal/FrontierResearch/MarkedObservations/Paths.lean) can stop at the current name, pass to a result, or enter one demanded token at an arrow, reversing sign only in this last case. Require recursively at every arrow that the sets of visited active names of its result and the domains at **distinct** demanded tokens be pairwise disjoint. Repeated demands for one token test the same predicate and count just once.

Under this condition each visited active name has a single sign relative to the current subtree. For an unrestricted universal, [take the predicate](../formal/FrontierResearch/MarkedObservations/Universal.lean) true on inactive names and on names visited negatively in the body. This is an allowed choice. Truth there implies truth for all other choices by monotonicity at positive visits and antitonicity at negative ones. This argument can overestimate the visits of the bound variable. At a forced universal take B. In either case the assignment can be written as a fixed predicate depending on the switch, with an override to true on inactive names. It keeps this form under shrinking S.

[Prune](../formal/FrontierResearch/MarkedObservations/Prune.lean) now keeps dependence using a list of at most d(T)+1 active names, where d counts the largest number of domain steps on a branch. Keep the current name at a variable and descend at a universal. If the result of an arrow changes, keep its recursively obtained list. All domain demands pass by inactivity. Otherwise the result is false at both settings and some demanded token changes. Keep its list and the current name. Disjointness keeps every other distinct demand inactive and the selected subtree unaffected by the added name. The result stays false because only its own head remains active there. This last fact follows by following its result spine, where all discarded premises now pass. Thus the implication still changes. Only taking a domain adds one to the list bound.

Start with S equal to the interval 0 through 2n. When d(T) < 2n the shorter list cannot contain the full interval. Hence the disjointness condition fails on this one pₙ. [Result](../formal/FrontierResearch/MarkedObservations/Result.lean) supplies a single injective f and the implication from the full H law.

### A check on what this forces

For the [continuation retraction](../formal/FrontierResearch/MarkedObservations/Example.lean) S ≤ ∀A.(S→A)→A the encoder sends x to ΛA.λh.h x and the decoder applies its argument at S to the identity. At p take a token with empty type bag demanding a single handler. The handler demands p and returns p. The outer result is also p. These are actual singleton requests in both tables. The disjointness condition fails whenever the name of p is active. This example directly invalidates a deduction of disjointness from one input use. The Joint and Binary recovery maps admit the new menu transport at their respective bodies too.

Overlap alone need not be responsible for a change in the answer. It need not identify two uses of a particular binder or occurrences originating at different inputs. The next question is whether a test can distinguish *how* the encoder and decoder connect the repeated observations. The original question remains open.
