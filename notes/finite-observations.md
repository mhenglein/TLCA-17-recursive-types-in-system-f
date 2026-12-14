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

### A simpler challenge to the proposed bound

The private answers need not be fixed to bottom. In general the expected one-round operation is

    G(L) = R or (some i has not B(i) and every j below i satisfies L),

where R is permission for ground at the root of the private choice and B(i) is permission at address [i] in that same choice. This is monotone in the lower answers L. Thus try the single type

    I = ∀Y.(O→Y)→(H(Y)→Y)→Y.

Use one zero-tag quantifier for Y. Require a token of O→Y only at the leaves, and a token of H(Y)→Y at every even level above them. These are the implications R→Y at leaves and G(Y)→Y elsewhere. Quantifying over all principal assignments for Y and demanding ground at its root should give the least root bit satisfying the implications. This control could reproduce all the games, even with unrestricted private choices. It is inspired by the preceding two-colour construction but uses only one implication per constrained level.

## Results

[C116](../research/claims/C116.md) gives one necessary condition for all carriers, then separates its two parts. The membership test alone can express all of these alternating games at a fixed type that provably has no H split. The additional condition involves the actual programs.

### Tests at a bound

Use the graph model of [C112](swapped-models.md). A token specifies a finite demand on one argument and a result token. Ground can also be read as the arrow from no demands to ground. A graph is closed under consequences of its tokens. The graph generated by a list is the union of the graphs generated by its members. Application to x produces a token p if some arrow to p in the function has a list of requirements all found in x. A row supplies the argument components n,n−1,…,0 at index n.

Take arbitrary paths over a fixed branching alphabet. A [plan](../formal/FrontierResearch/FiniteObservations/Plans.lean) W gives every address a private assignment of **bounds**, one closed graph per relative address. At a variable, a graph passes when included in the bound. At an arrow test all valid argument rows passing the domain at every address of length at most n. At address p use the component n−|p| with the plan and assignment projected at p. The result must pass the codomain at the root. At a universal, the zero tag with any tree of bounds and the private tag with the specified tree are allowed. Both are bottom at all earlier coordinates. As in C112 the private tag has code 1 at the current index, and every compound type uses the zero tag.

These conditions again give bounds at all types. Indeed, if a token is obtained by feeding an argument row to f, a **single token** of f already supplies it, using its consequences if necessary. Conversely f contains those consequences when f is closed. Thus, for each fixed test, take as bound all tokens whose generated graphs pass it. The [construction](../formal/FrontierResearch/FiniteObservations/Bounds.lean) intersects these bounds over all permitted tests. The [typing proof](../formal/FrontierResearch/FiniteObservations/Typing.lean) checks substitution of arbitrary types and uses closedness of the graph representing a function at each application. Term interpretation and soundness of both β and η are unchanged.

### A finite certificate and an exact occurrence

Fix an open split S ≤ T by closed terms e,d, a height n and a finite list P of tokens. Give e input x with the graph generated by P at n and bottom everywhere else. Let y be the **whole** encoded row. The open inverse gives every token of P at the top of d y. Joint finite dependence on y at n gives a [finite list Q](../formal/FrontierResearch/FiniteObservations/Witness.lean) in y at n. If one replaces y at n by any graph containing Q, the result of d still gives every token of P. The definition holds lower coordinates fixed and does not change d.

For every branching alphabet and every plan the **same list** satisfies

    P is included in the S bound at n  iff  Q is included in the T bound there.

The forward implication uses e on x. In reverse use the graph generated by Q in place of y at n. It passes at T by hypothesis. The lower parts of y pass because the lower parts of x are bottom. Then d is applied to a passing row and gives P. This equivalence uses the typing of e,d and the certificate. The open law supplies the certificate for each P. The converse to this last assertion is not claimed.

When P consists of just p, at least one q in **any** such Q satisfies a second assertion for every valid row u, including arbitrary lower components.

    q occurs at n in e u  iff  p occurs at n in u.

To see this, place the greatest closed graph omitting p at n and the entire token set everywhere else. The greatest graph here consists of the tokens not entailing p. If the encoding contained all of Q at n, the original lower parts of y could be used to give p after decoding. They are below the new lower parts, since x was bottom there. Monotonicity would give p on decoding the new row, violating the open inverse. So some q is absent. Any input lacking p lies below the new row. Any closed input containing p lies above the initial row x. These two comparisons [give the assertion](../formal/FrontierResearch/FiniteObservations/Copy.lean). It concerns occurrence in the output. The membership equivalence still uses the entire Q.

Both conclusions hold for [the actual recovery maps](../formal/FrontierResearch/FiniteObservations/Controls.lean) of Joint and Binary, for their own bodies. These are the constructors that also support iteration. No iteration equation was needed.

### Repeated tests at H

A token can specify a finite list of demands at each supplied index. For a function to admit this token at an arrow, the following implication must hold. If every list is admitted at the appropriate address by the domain, then the result token must be admitted in the codomain. The minimum input rows generated by the lists prove necessity. Any argument missing a requirement makes the result bottom, giving sufficiency. [The rules](../formal/FrontierResearch/FiniteObservations/Tests.lean) also let a token request the private tag or leave a universal unrestricted.

Write R(W) for permission for ground in W at the root's private choice and B(W,i) for permission for ground at address [i] **of this same choice**. Use Wᵢⱼ for the plan below address [i,j]. At height zero use a token for T ignoring all term arguments, taking the private tag at each universal on the result path and asking for ground at the last variable. Its answer is R(W) for any closed T.

Given a finite list P for T at n, there is [one token for H(T)](../formal/FrontierResearch/FiniteObservations/Game.lean) at n+2 with test

    R(W) or some i satisfies both
        not B(W,i)
        and for every j the T bound at n in Wᵢⱼ includes P.

It asks for the private tag and demands a handler at the preceding level. At child i this handler takes arbitrary X and requires the first map one level lower to supply P on an empty demand. The two remaining inputs have no requirements. This makes the handler test the implication from the condition on all j to B(W,i). The outer test requires all such implications to imply R(W), as asserted.

Apply the certificate at this singleton, now using its entire list Q at the next round. An H split therefore gives finite lists for T for every k at height 2k. Each round records the original encoder and decoder, its own certificate and the exact occurrence from that certificate. These lists answer the game obtained by iterating the displayed operation k times from R. In particular if the internal bits are false, the game alternates an existential and a universal choice of edges at each round, testing the arbitrary terminal bits. The proof also allows empty branching.

### Why the proposed complexity bound fails

The [final control](../formal/FrontierResearch/FiniteObservations/Colour.lean) simplifies the earlier plans. Put O = ∀X.X and G(Y) = ∀A.(Y→A)→A. Use

    I = ∀Y.(O→Y)→(G(Y)→Y)→Y.

This type has no H split by [C100](../research/claims/C100.md). Yet a **single token** of I at height 2k answers the k-round game on all plans. At the outer universal leave the tag unrestricted. Now the Y bound can mark an arbitrary set of addresses by allowing ground there. Ask for an O→Y token at height zero, forcing R to imply the mark. At every remaining height at least two ask for a G(Y)→Y token. In G the first map and handler of H have been replaced by one function Y→A. It gives precisely the same game operation with marks two levels below as the lower test. Each step thus forces the result of the game operation to imply the current mark. The final demand asks whether every such colouring marks the root.

By induction every satisfying colouring marks every winning position. Conversely mark exactly the winning positions by taking total bounds there and empty ones elsewhere. Use false at height one. The implications are satisfied by construction. Odd levels have no effect on the even recurrence. Hence this token answers the game, without any bound on k. In particular a proposed bound on countable alternation from the nesting of arrow domains alone cannot be obtained by counting the domains used in these tests.

### Remaining question

Does the passage of one exact occurrence through the **same programs** force its own membership equivalence? A proof using exact quantities of demanded inputs might give that in a different model. It would also need a further obstruction since the single-token game alone is insufficient. The [A014 control](linear.md) explains why one use of the original input does not control the number of other tests. TLCA 17 is open.
