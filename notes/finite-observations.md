# What finite observations survive an open retraction?

14 December 2026 · 17-ARBITRARY · A120 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7702880661) · base 6b387a7c5628024876039f999a44ad428b465ccd

## Route before implementation

[C115](../research/claims/C115.md) varies how an argument is supplied at a remote coordinate. Instead try following **one finite requirement** of an actual successful decoder computation. Use the same row interpretation of terms as in [C112](swapped-models.md), with a different interpretation of types. Allow arbitrary branching at each level. Take the paths to be finite lists over a chosen alphabet. At each address restrict predicates to principal ones, given by a closed graph L. A graph x passes if every token of x belongs to L. Intersection and the arrow operation preserve this property. Quantify over all such labelled trees at the zero tag and one supplied tree at the private tag. Check the projection, arbitrary instantiation and typing lemmas since the previous results used a larger set of choices.

For a token p, let [p] consist of all consequences of p. Use input [p] just at index n, bottom elsewhere. For any putative open split S ≤ T the decoder at this actual encoding yields p at n. Continuity gives a **finite list of tokens** in the output of e at n which already suffices to cause that observation, leaving the lower components unchanged. Test the same finite list in all plans at once. The lower components pass automatically. Expect membership of p at S to be equivalent to simultaneous membership of the list at T. The forward direction uses e and the reverse uses the actual d and downward closure. Seek a converse for finite certificates with fixed programs, and compare to passing only one direction, which might follow just by iteration.

### Can a pair of domain steps add genuine complexity?

Use H as in C100. A token for a handler can require a token in the first map at one lower coordinate, with no requirements on that map's argument. The handler returns an answer excluded at its current level. A token of H(T) can require this handler one level below, then return a second forbidden answer. At a private tag the resulting test should say

    some child has every grandchild passing the given T token.

Empty requirements on the two remaining arguments of the handler must not interfere. Repeat at arbitrary depth, with independently labelled leaves. Test against a constant private choice at height zero. If the number of countable alternations needed by finite conjunctions of tests had a bound depending only on T, this would give an obstruction by strictness of the Borel hierarchy.

Before using any bound, challenge it. In particular a zero-tag quantifier can assign a colour independently at every address, and a single arrow sees even distant descendants. Test whether a single type already expresses games of unbounded depth by encoding the winning nodes into such a colouring. An abstract modal formula would only show a weakness of that upper bound. Look for an actual System F type, or a further restriction on the finite lists from a genuine decoder. Check the retraction statement on both recovery-plus-iteration examples independently of the game construction.

### Two checks before drawing a conclusion

An independent construction suggests that Y can colour all addresses using an unrestricted zero-tag assignment. At U(Y) = ∀B.O→Y→(Y→B)→B with O = ∀X.X, two demands per level could enforce y = ¬(all immediate successors have colour y) in the sense y(p) = ¬∀i.y(pi). At leaves impose equality with the input bit. Test this at ∀Y.U(Y)→Y. If it works the simple bound is false.

A stronger requirement on the certificate follows from the open inverse. For a token p take the greatest graph omitting p, which consists of the tokens not entailing p. If all the tokens in the finite output certificate appeared on this graph, the decoder would still return p, impossible. Hence at least one token q on the certificate tests **exactly** p on all inputs, by monotonicity on the two sides. Try to make this true on arbitrary rows by taking the greatest graph everywhere except at p's coordinate. Check whether the whole finite list could be reduced to one token for the membership test, which is separate from tracking occurrence in the output graph. [A014](../research/approaches/A014.md) records an earlier warning about counting uses.
