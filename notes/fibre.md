# A finite observation at one answer

13 December 2026 · session 17-O · A015 · base f803538 · proof outline

Let P(X) = ∀B. B → X. A body is built from variables, arrows and P at any depth. Take T either a body, or ∀A.F where F is a body ending at A. Type parameters are allowed. The claim is that no two System F terms in the empty term context give the open split identity from P(T) to T.

## Finite observations

Use the four-place typing lemma from A009, with tags 0 to 3. Baseline tests allow all candidates at 0 and the total relation at every tag. Full tests add the candidate that compares the first two ground bits at 3. Use that bit comparison for the free parameters. A candidate contains the all-bottom row. Other rows need no symmetry or transitivity. The last two coordinates of a bit comparison have no effect.

At any assignment the two policies give exactly the same tests on a body. At P the total relation already makes us try all independent arguments at each tag. At an arrow use the induction hypothesis on both sides. No such argument for arbitrary universals is assumed.

With all variables assigned bit comparison, the test on a body depends on only the first two entries by a binary relation R. There are only finitely many distinct predicates R(x, -). For variables there are two. At an arrow, fix the left function f. Each closed left argument x selects the domain predicate for x and the result predicate for f x. This pair determines the constraint on the right function, after quantification over all closed right arguments. The row is an intersection of a subset of a finite list of constraints. For P, use pairs of a tag and a result predicate instead. Arbitrarily many repetitions do not affect this argument. Bottom and the constant ground result are each related to themselves and the ground result is unrelated to bottom. Use bottom arguments to see the last fact.

## Hide and recover

For a quantified T, hide v by returning it at tag 3 and bottom elsewhere. Read y by applying it to tag 3. Every pair of hidden values passes the baseline tests. At 3 with total the result is total because F ends at A. For output pairs already passing the baseline tests, the only extra obligation for full tests is R on their readings. Every self-related v therefore yields a self-related hidden value for the full policy. For a body T use identity read and hide, with only the full test required.

At P(T) let X(i,v) return the hidden value at tag i and bottom elsewhere, ignoring the term argument. Write e(i,v) for the reading of C applied to X(i,v). Typing gives self-related readings whenever v is self-related. For any two such inputs, R on their readings implies the full tests on the encoded pair. This uses baseline typing of C in the quantified case. Apply the typing lemma to D and use open conversion to recover the input pair, then evaluate at any chosen tag.

Start with v₀ = e(2,ground), and let vₙ₊₁ = e(1,vₙ). A related pair of successors gives a related pair of predecessors by testing tag 1. The zeroth value cannot relate to a successor by testing tag 2. Thus the self-related sequence has pairwise distinct rows, contradicting finiteness. This uses no parametricity or semantic completeness assumption.

## Checks and limits

Test both policies at default and private tags, arbitrary arrow variance, multiple nested P, the composition carrier in C010 and the false carrier in STATE at the base revision. Verify the two response values differ before counting. An arbitrary second dependent universal can introduce infinitely many observations at the default tag. No reduction from that case to the finite test is assumed. Seek independent review of the counting argument and of its connection with raw conversion.
