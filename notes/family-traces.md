# Can one program realize a family of traces?

17-RIGID, 14 December 2026. Issue [106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7708895176). Plan from main `4fa7c9940f6b89be36282acfc7905187466924f7`. This investigation concerns a necessary test for the [approved question](../research/problem.md).

## Plan before formalization

1. Take one positive body and an arbitrary candidate finite type T. An open left inverse yields a trace for every source token in C117. To rule out that pair it suffices to find a family of those traces incompatible with running the same two programs.
2. Let the index set be any nonempty type, including an infinite type. At a type variable use an arbitrary relation on tuples of tokens. In an arrow demand one member in each coordinate and test every such tuple at the argument type. A single empty bag makes this condition vacuous. At a universal type admit pairs of label sets and relations, with all relations available for the tuple of empty label sets. Check substitution before using the interpretation on a program. In particular account for all unmarked arguments supplied to a decoder, even when some coordinates pick marked arguments and others do not.
3. Look for a uniform position in the target type for every sensitive source position. Try to force unbounded depth by iteration. Check the argument against honest splits, the scope of the policy at empty labels and the possibility of reuse through multiple demands. Record a failure of this route explicitly if the depth argument fails.
4. Test whether binary comparisons suffice. Use a binary tree whose paths encode bit strings. One observation tests parity and the others fix one bit each. Changing parity should be invisible on any proper subfamily, with an actual typed permutation of arguments as witness. Test the full family independently by a predicate on the leaves.
5. Check open conversions, typing and exact resource semantics in Lean. Review the quantifiers against the source. Run the axiom audit, kernel replay, repository checks and clean reproduction. Leave the shared records to the integrator.
