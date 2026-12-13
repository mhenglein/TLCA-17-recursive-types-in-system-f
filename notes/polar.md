# A finite test chosen from the two programs

13 December 2026 · 17-S · base 3a499af · [issue 19](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/19) · proof outline

## Target

For any finite T, rule out the open embedding of C002 when every type application in C and D uses either a type variable or a fixed type U whose own binders each have occurrences of at most one sign. Fixed means U can name the original external type parameters but no type variable introduced by an enclosing term abstraction over types. The signs for a binder count entries into arrow domains from its body. Cross an even number for positive and an odd number for negative. Vacuous binders qualify. Do not restrict T, lambda annotations, or conversion steps.

## Argument

1. Take the token model already checked for raw conversion. Use the default tag and at least two independent private tags. At each tag allow a finite list of binary relations, all containing (bottom,bottom) and (H,H), with H the greatest value. Include both the minimum consisting of these pairs alone and the total relation. Compare the first two positions of the existing four-position semantics.
2. Require each allowed relation to have only finitely many distinct rows. This is true for the minimum and total. At an arrow use C013. At a universal take one row per allowed pair applied to the tag. Intersections of subfamilies of a fixed finite family suffice. By induction every T gets finitely many rows, H and bottom are each self-related, and H differs from bottom when all outer variables start with the minimum. For separation test every binder at the minimum and every arrow at bottom.
3. Monotonicity of a type in a variable of one sign follows by induction for both signs. At a positive binder checking the minimum suffices, at a negative one the total suffices. One must still test every tag. Therefore each U in the finite list of fixed instances has the same relation for all such policies. Compute it under the two extremal candidates, then add it at the default tag. This preserves finiteness and both required pairs.
4. Repeat the typing argument from Section 6 of the paper with the new instance rule. A variable uses the supplied tag and relation. A fixed instance under k type abstractions uses its computed relation at zero. Prove weakening k times to avoid capture. The existing raw conversion proof has no table assumption.
5. An embedding lets us put a value at tag 1 or 2 and bottom at all other tags. Observe the encoded values at T using the finite relation. As in Section 7 of the paper the decoder would distinguish infinitely many iterations on H. No comparison of two different policies is needed at this step.

Check a genuinely quantified fixed instance, an ambient parameter under a new binder, a mixture of positive and negative uses at one binder, and a compound instance using a local variable. The last two must fall outside the test. [A018](instances.md) explains why unbounded instantiation cannot simply be replaced by finite function tables.
