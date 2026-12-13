# Review of the Scott computation

13 December 2026 · [issue 31](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/31) · [first proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/0533cf51461fbeb196e690f1794726a7729deacc) · [reverse pair](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/921e301b825dd0b2ad120815413d0c41279911dd)

## Fresh reconstruction

One reader read [Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) and the [manuscript](../paper/one-test.tex) before project context. They did not read Lean. On draft SHA-256 `8df13a0a4255d3e5fabb27f28b40ad099ce67c478c9ac37b7d4609ba88d22cb3` they independently recovered the ignored recursive call, use of the map back to N, all four η steps, the case equations at E, the predecessor and the raw separation at zero. They confirmed both directions of the binary comparison and found no counterexample.

The reader requested the full computation hypothesis without the abbreviation d, the type of g, a reminder of E and a more precise description of the successor image. All four points were addressed. On SHA-256 `27e12140d06d93dd8307d3f1ebdbfab0df42a900bed2ad677ff6d55ace4f5368` they confirmed the revision including the reverse embedding. They had no further material objection. The [claim](../research/claims/C025.md) and the Lean theorem state explicitly that no term t gives s t =βη z.

## Two attempts at unrestricted carriers

An independent syntactic reader recovered the full G(N) equation and the proper self-retraction. They noted that a check of the two branches alone misses the reconstruction example. They initially concluded that mutual retractions do not follow since c d is not known to be the identity. The latter observation is valid. The conclusion confuses two separate embeddings with the two equations for one pair of maps. The closed zero gives another choice of maps, now checked in [reverse](../formal/FrontierResearch/Scott/Predecessor.lean). This is why [TLCA 21](https://tlca.di.unito.it/opltlca/problem21.pdf) is relevant. Applying its conjecture would be an extra premise.

A semantic reader confirmed the reflection principle and raised the [infinite row example](../research/claims/C024.md). That example defeats a finite count of the complete test. It does not rule out every use of finitely many observations, as the four-row argument at precisely this type illustrates. We do not adopt a stronger impossibility of all finite tests. The [tag counterexample](../research/claims/C004.md) is likewise a limitation of a specific restriction argument. No reader supplied an exclusion at arbitrary closed N.

## Source and definition audit

A fourth reader checked the original and supporting source notes and inspected both proof revisions read-only. They found no error in the hypotheses, scopes of type binders, open βη calculation, case construction, predecessor, binary reflection, controls, or reverse maps. They pointed out a dependency in the notation. The general reverse projection takes any closed z:N and does not use d. In the exported specialization z = c b, so the chosen projection depends on c through that default. The records reflect this distinction. The reviewer confirmed mutual closed retractions only. The checked family exclusions leave other N open. No remaining mathematical dissent.
