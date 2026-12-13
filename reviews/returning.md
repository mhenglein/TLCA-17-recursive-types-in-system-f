# Review of the refined count

13 December 2026 · [issue 10](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/10) · [proof d11093d](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d11093d8bd70e275ff9f542db21927ef55b23ec4)

The independent paper reader reconstructed Section 4 from the original question and paper without inspecting the code. For the closed example with I, the reader obtained zero counted binders on the carrier, one on P(T) and a single required token. The reader requested clearer wording on shadowing, the count and polarity relative to a domain. Section 4 now specifies renaming, counts only spine binders ending elsewhere and explains why a binder negative within a spine domain is positive in the whole type. The reader also found that Sections 6 and 7 addressed the earlier objections.

The separate formal reviewer found no defect in the polarity, index or lifting calculations, the variance proof, the witness, or the statement of the embedding. The reviewer stressed that only the final occurrence matters, and the revised text says this. An occurrence elsewhere need not have that binder as its result.

The reviewer also noted that the combined implication from Mendler's equation is not a separate public declaration. It is the direct application of `Returning.exclude p` to `mendler_embedding ht hr hc law`, where p is the new eligibility condition. [The earlier review](binder.md) discusses exact syntactic types, raw congruence and the scope of the bridge. Nothing here limits impredicative instances to the syntax of the carrier.
