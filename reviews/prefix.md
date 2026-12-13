# Independent review of the prefix example

13 December 2026 · [issue 26](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/26) · base 9d73e5e · [argument](../notes/prefix.md)

A reader reviewed the formula for C and the model calculations against Sections 6 and 7. The reader recovered the head test, shift, prefix induction and repeated letters, and found no fatal semantic error. The draft used w for the original word when calculating position j+1 and for the tail in the following display. The reader flagged a possible indexing error. The revised text uses a w throughout for the original word and wⱼ for the letter at position j+1. The calculation is unchanged. The verification of finite dependence and the unrestricted candidate at 0 are explicit.

A second reader independently recovered the same prefix equation and explored using D. Pull a finite relation Q back to T by testing Q(Dt,Du). If D(C x)=x, the result on C x and C y is exactly Q(x,y). But one would still need closure under passing from x,y to D(x[B] b),D(y[B] d) on related inputs to apply this as a test of P(T). The open equation by itself supplies no such derivation. A constant relation also gives no separation. This is an unproved step in that proposal, not a general impossibility theorem for alternative relations.

The integrator checked the four-place definitions, the tag offsets, the scope of the abbreviation z and the difference between bit agreement and the six-bit balance test. The model callbacks need not be definable in System F. No claim extends the negative results by these ordinary checks, and no Lean files changed.
