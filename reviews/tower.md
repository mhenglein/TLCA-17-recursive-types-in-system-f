# Review of the finite layers and the failed decoder

13 December 2026 · [issue 34](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/34) · [proof 2332a09](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/2332a0934e3ff211e6400affffc454b9c827bdd4)

## First reader without Lean

A fresh agent read the [original](https://tlca.di.unito.it/opltlca/problem17.pdf) and the paper, including Sections 4 and 35-36 in manuscript 096e76b. The reader recovered both seed maps, the paired algebra, the three equations on constructed inputs and the simultaneous induction. In particular the equation for d on the next layer needs only b on the current code. No inverse law on the seed and no reverse equation for the whole iterator follow.

The reader also reconstructed the raw counterexample. If the third argument lacks the ground token the two children both return bottom. Otherwise the argument is greatest and the two outer calls agree. An inverse would then identify the two values after projecting the right injection, which contradicts their distinct token membership.

The reader asked to state the closed-map and open-equation convention here, distinguish the constructor with leaves O from the one with leaves R, and emphasize the map premise and restriction to one constructor. Sections 35 and 36 now do so.

## Separate formal reader

Another fresh agent checked the problem and source scope, the six exported statements and the definitions in the proof tree at 2332a09. The reader found no invalid proof and raised three scope objections.

1. The laws in Action are additional assumptions for the abstract result. A hypothetical Mendler implementation is not required to supply them. The paper separates this premise, the structural argument for ordinary positive bodies and the complete Lean check for G.
2. Raw Conv is not indexed by context. The [paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/22642dc0f7f1e5e435b7e458347df27c3dd5f2e2/output/pdf/one-test.pdf#page=36) now states the context x:F^m(R) and both result types. At that context use weakening on the closed code, decoder and reconstruction, then ordinary application typing. An untyped model value in the collision argument is justified by [raw soundness](../formal/FrontierResearch/Tags/Conversion.lean).
3. Strict growth at every T and monotonicity for every closed embedding are both essential to this argument. The example concerns one branch constructor and the reconstruction test concerns one paired fold. No unrestricted impossibility follows.

These changes clarify scope without changing any terms, premises, Lean inputs or mathematical argument. The integrator rechecked the revised clauses and rendered pages. The readers ran no builds. The independent [clean checks](../results/tower.md) cover the proof revision. No remaining disagreement on the stated claims. Two earlier exploratory readers also checked the pair construction and source comparisons. They were separate from both reviewers. This was an internal review, with no claim of external validation.
