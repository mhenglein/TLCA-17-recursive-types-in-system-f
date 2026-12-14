# Review of the two decoders

14 December 2026 · [C114](../research/claims/C114.md) · [Scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7701878356)

An independent read-only reviewer inspected the seven underlying Lean modules through Compare and the original C113 definitions. The review confirmed the split, both threshold directions and the scope of the counterexample. The final short Result module explicitly links the whole-row observation, both answers when m=0 and the depth computation. Read back the application of the C113 actual-row lemma and the unchanged calculation after adding that module. No independent external review is claimed.

* The source is H(B) and the target is T=H(Y), with B=H(O). The decoder result type is H(B), not H(T). Both programs are term-closed. The open variable occurs in the conversion proved using ordinary βη. The proof-producing normalization is used only for those fixed terms. The handler changing the first map is at both levels of H in the second decoder.
* The intervention and final experiment are imported directly from C113. The covered heights are N=n+1. The observation at N=1 does not assume there is a second move. At width zero the first move ends in bottom for both programs. At equality N=2m the identity is still active at level zero. At N>2m the stored function passes on the old cutoff, not a new cutoff anchored at the current level.
* An equality of top components alone does not generally permit replacement under arbitrary applications. In this proof the replacement is used in function position. The actual earlier components of the encoder supplied to d in C113 are kept in the comparison. The proof never treats the second projection as a closed identity after it has crossed the mask.
* The computation is over all natural widths and positive heights. No finite enumeration supplies the result. Neither encoder nor decoder is a solution for H at T. The graph arguments are not asserted to inhabit the types required to invoke the C113 membership inductions with B in the place of T.

C113 remains intact. This falsifies a possible new preservation argument without the equality of the two types. It does not rule out a transfer using additional interpretations at the first-map codomain or alternative fillers at deleted coordinates.
