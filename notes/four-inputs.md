# Four inputs and two tags

13 December 2026 · A008 · base 35ed33d · proof outline

Use the tag model at four coordinates. Interpret A by the relation R saying that the first pair of ground bits has the same meet and join as the second pair. Thus 0000 and 1111 pass, as do the four ways to have one true bit in each pair. No two valid rows differ at just one position. Arrows act pointwise on related arguments. At a universal choose the same allowed tag at all four coordinates and any four-place relation containing the all-bottom tuple. Verify substitution by interpreting the instance as a new relation, independently of its syntactic tag.

Let K = P(A). Use the default tag 0 and private tags 1 and 2. A tuple p passes K precisely when its outputs give R at each tag under every independent choice of closed term arguments. In particular each bit at each tag is independent of that argument. Each coordinate has a profile of three bits. Monotonicity makes the default bit imply both private bits.

Suppose k passes K → A. On total profiles the four maps preserve R. Take a square with equal profiles on opposite sides and vary one pair from bottom to the greatest value. If one map changes bit then equality of pair sums forces the opposite map to do the same. Thus either all are constant (together giving R), or all range from false to true. In the latter case matching equal profiles in opposite positions, with bottom in the two unused positions, forces equal results. Write f for this common map. For two disjoint spikes, each true only at its own tag, R relates the two spikes to their union and bottom. At most one spike maps to true. If one does, the output is the bit there. Otherwise the union maps to false and only the default bit matters.

To justify the last inference even on inputs tested only at 0 and one private tag, a true bit at the retained tag forces inclusion of that spike. A false bit there allows extension to a full profile by adjoining the other spike. In the default-only projection case adjoin both spikes when the default bit is false. A true default bit already forces the greatest value. Monotonicity bounds the result between these tests. Thus the same k passes at least one of the two smaller worlds.

At P(T) demand private tag 1, ignore the term argument and send the callback a spike on tag 2 in the first coordinate and bottom elsewhere. This passes over either smaller world. In the full world evaluate the callback argument at tag 2 and bottom. The row 1000 fails. Apply the proposed encoder over both smaller worlds and the decoder over the full one. Soundness of open conversion gives a contradiction.

Neither the bit predicate nor its relation is asserted to define conversion. An ordinary witness for the retraction would have to preserve each test.

## Verification details

For bits the meet and join condition is equivalent to equality of pair sums in the natural numbers. The [formal proof](../formal/FrontierResearch/Lattice/Selection.lean) uses sums directly. Let bⱼ be the response of coordinate j at bottom. Two opposite entries with the same profile, and bottom in the unused entries, give equal changes from bⱼ by subtracting the equation on the bottom row. The relation compares every coordinate with every other through such opposite pairs. The common change is either zero or one. It equals the selected bit multiplied by the change for the greatest input. This also handles a constant row with unequal coordinates.

The [extension lemma](../formal/FrontierResearch/Lattice/Support.lean) only uses the bit at the selected tag and its independence from term inputs there. For a private tag, the absence of the bit also implies absence at the default by monotonicity. Adding the opposite spike produces its full profile without changing either tested bit. At default, a true bit forces the ground token by the arrow rule with two empty request lists. These bounds avoid any assertion that an input passing a partial test must have a full profile.
