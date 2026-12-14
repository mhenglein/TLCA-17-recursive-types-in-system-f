# Validation of the arbitrary-carrier tests

14 December 2026 · 17-ARBITRARY · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · local branch `codex/tlca-17-20261214` · base `b8739ebe0adbfd378c63726c5ce5ef104b20ec79`

## One answer and the countable obstruction

[C099](../../research/claims/C099.md) · [Review](../../reviews/arbitrary-carrier.md) · formal commit `95c72952fa71d718a9f62ecf275e04c6a054ea4e`. Lean 4.33.1, one thread. Python 3.13.13. No randomized experiment, size cutoff or search premise.

Run from the repository root with the pinned Lean distribution on PATH and LEAN_NUM_THREADS=1.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    (cd formal && lake env leanchecker --fresh FrontierResearch.ArbitraryCarrier.Limit)
    ./formal/check.sh
    python3 scripts/check.py --experiments

The first three commands passed locally at this formal revision. The root built in 625 jobs as counted by Lake. All six new declarations in FrontierResearch.StageTests report precisely propext, Classical.choice and Quot.sound.

| Declaration | Checked assertion |
| --- | --- |
| reader_predicate | prescribed parent omitted, closed members inside |
| reader_countable | no countable bound on proper inside choices |
| reader_iteration | no countable bound on all proper traces |
| reader_policies | unrestricted readiness and a bounded example at ∀X.X |
| reader_controls | two bottom omissions with outsiders and the Joint trace limit |
| reader_limit | no countable bound even inside at this Joint policy |

The first five modules through Controls also passed the full root audit with 444 declarations and fresh replay before Limit was added. Input SHA-256 hashes at the six-module revision follow.

```
f9b00f72e2aff4290d9cc5ba0e85bed4b5fee6091391f2e72eb17abbbad6245c  formal/FrontierResearch/ArbitraryCarrier/Controls.lean
17290b4a15b9b0a9906554bbb5940139652f2c56975ee0791752ad7778edf9de  formal/FrontierResearch/ArbitraryCarrier/Countable.lean
11c91c34fc8645e28351c9748a296e3c47b85ec11b862b79037000a4d31f7760  formal/FrontierResearch/ArbitraryCarrier/Cut.lean
3705fba520cb07f786b5f9556f819524e00b8156c608edf6be467e5391da654c  formal/FrontierResearch/ArbitraryCarrier/Limit.lean
c46f1882a59e5f6e6435175d283f83c45d16f1a62eada00d75029e4ace794cfe  formal/FrontierResearch/ArbitraryCarrier/Reader.lean
2f7c5ea80e820ff620bc8bffd441f7af93704e32c76d20c36ceb4ec987a9e747  formal/FrontierResearch/ArbitraryCarrier/Record.lean
```

The full formal check at the six-module revision passed all 445 declarations, the inventory kernel replay, and fresh root replay including imports. The ledger checker initially rejected a heading separator. Correcting the two new headings and rebuilding the generated index fixed it. The repository check then passed all 35 tooling tests and E001–E004. These are existing bounded controls. The new mathematical implication uses Lean alone.

## The full H law and fresh choices

[C100](../../research/claims/C100.md) · [Review](../../reviews/carrier-amplification.md) · formal commit `5f6a7f0bb6485890e74129b048f7059c8a647073`. Same toolchain and thread limit. No search bound on carriers, closed types, programs or their conversions. Check.norm in Full.reduce constructs a proof for a single beta reduction calculation, with explicit eta conversions thereafter.

    (cd formal && lake build +FrontierResearch.CarrierAmplification.Controls)
    (cd formal && lake env leanchecker --fresh FrontierResearch.CarrierAmplification.Controls)
    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)

These passed locally. The first build counted 252 jobs. Under FrontierResearch.StageTests the first six entries below use exactly propext, Classical.choice and Quot.sound. The sample uses propext and Quot.sound, the packages only propext.

| Declaration | Checked assertion |
| --- | --- |
| continuation_split | full H law implies H(T) ≤ T |
| continuation_request | one predicate supports both inputs, in both directions |
| continuation_union | exact observation of an arbitrary union |
| continuation_deletion | one graph distinguishes all the deletions |
| continuation_binder | the split violates the syntactic check |
| continuation_exclusion | no full H law if the check holds |
| continuation_sample | unsafe, non-bare example with both program types inhabited |
| continuation_packages | hypothesis fails at both recovery and iteration controls |

Source SHA-256 hashes follow.

```
a300e9d460c1628844fadb2badfccd57bd5968ac294ef7950e38e232e15b3c1f  formal/FrontierResearch/CarrierAmplification/Change.lean
dcbd695d3295193c60441a3f0891e702e036e242262472a41aae67a283b4e866  formal/FrontierResearch/CarrierAmplification/Controls.lean
fcf00e0ce79ad849a3fceba93f7b06fb99cdb6197cd2e57a31f9777fa4f8fff7  formal/FrontierResearch/CarrierAmplification/Deletion.lean
4a14d5a509c11ec7355f89eef0387a14a352021de82fd73940a87506cfe7e0a2  formal/FrontierResearch/CarrierAmplification/Full.lean
a9be1c0758282635ca6be34e0e80afccc417ccdb0411ffe3bad139bc2cee0ab2  formal/FrontierResearch/CarrierAmplification/Operations.lean
8533b465660fb8cadc770ee947a15404fb37d47a4773c1bf097763c06d8b0046  formal/FrontierResearch/CarrierAmplification/Slot.lean
5b897c60d85868ecb363da8b6c8df75168b715bcdb7d6e07e54779792ce6ef56  formal/FrontierResearch/CarrierAmplification/Union.lean
```

The complete formal check passed all 453 audit declarations, kernel replay and fresh root replay. The repository check with experiments passed 35 tests and E001–E004. No computation is a premise of the general implication.

## Positive binder test

[C101](../../research/claims/C101.md) · [Review](../../reviews/positive-requests.md) · formal commit `046ef960cdddf6a7e54ab30d6f3719e74eaddeb2`. Same pinned distribution and thread limit.

    (cd formal && lake build +FrontierResearch.PositiveRequests.Controls)
    (cd formal && lake env leanchecker --fresh FrontierResearch.PositiveRequests.Controls)
    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)

All four passed. The first build reported 257 jobs. In FrontierResearch.StageTests, continuation_choices, continuation_binders and continuation_either use propext, Classical.choice and Quot.sound. The continuation_positive_sample theorem uses propext and Quot.sound, continuation_remaining only propext. The ordinary endofunction limitation is outside Lean.

```
085592d6494babddb66e4d9072aea5be3f78119705810d12fd9ea0c96aca4b3c  formal/FrontierResearch/PositiveRequests/Boundary.lean
31dc43d45e968da3679e7b0fb48f9183c507d42be5b16e1541d37aec1384305b  formal/FrontierResearch/PositiveRequests/Choice.lean
909b17606bece491a860ea191f6fd627a5c91c823649f5de24bf338da9428248  formal/FrontierResearch/PositiveRequests/Controls.lean
a0f9946d66e4dd5fc65504985a421c1ad39b8c50d946bda4742b440157b5db50  formal/FrontierResearch/PositiveRequests/Spine.lean
b269f023c702b5e1d3d4667ce8574d44c3a4fbeb2e3b08db7d75e7b7f4d7fddc  formal/FrontierResearch/PositiveRequests/Syntax.lean
```

## Staged binder tests

[C103](../../research/claims/C103.md) · [Review](../../reviews/staged-requests.md) · formal commit `24b8a3b7839af487e1fddbdd03cce562f463d2cd` on parent `b740318`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS. The combined check covered 464 audited declarations, including C101, kernel replay and fresh replay of the root and all imports. In FrontierResearch.StageTests the four exports staged_choice, staged_union, staged_binders and staged_exclusion use propext, Classical.choice and Quot.sound. The staged_sample theorem uses propext and Quot.sound. The staged_packages theorem uses only propext.

```
93af1e62142f976b4a96074559d5f32b12781000af300a559336b2003e05dd2b  formal/FrontierResearch/StagedRequests/Change.lean
fb22fb28c56db52e49d3a48e46ebcdca14fe1a4791dba36b63a1a0b56a5466b0  formal/FrontierResearch/StagedRequests/Controls.lean
a064cc38c3aaa6482ade0cc0659386f82c80978aa25362a3e43fdb11b0f378ea  formal/FrontierResearch/StagedRequests/Negative.lean
5c0475560840ff4798dfa046fdc43fe93516f0d972dc3df368afd73c9412eb1c  formal/FrontierResearch/StagedRequests/Positive.lean
915637eed8d8709483f147232c96216cdf4d38074e6680ea8122fc728377bc77  formal/FrontierResearch/StagedRequests/Request.lean
27b627417be5221dc5f5cdf368aa7d30cc80ff9e9b7ec43c09fb8784d798ab6a  formal/FrontierResearch/StagedRequests/Selection.lean
6979868e8f50a14531a0d1aa039d672c6131a27305127cbc242d0aab8d7058cb  formal/FrontierResearch/StagedRequests/Spine.lean
64da235a2e50ba909d02b26ac984edcb5a816e476e2e173faac7940f742f70df  formal/FrontierResearch/StagedRequests/Split.lean
dc253e3ce11da231b3963230b4a1b67bfc4fed57460ced1a1ded6c62af8be6e9  formal/FrontierResearch/StagedRequests/Transfer.lean
ee989b3172aa670939b869c791e6655dc3a596df7cc58e40fd30101dcab271cf  formal/FrontierResearch/StagedRequests/Trial.lean
b9e8054f1207748a014703411ae8699a52b668ecfaf537bccf6b365e57b16b80  formal/FrontierResearch/StagedRequests/Union.lean
```

## Layer and limit controls

[C104](../../research/claims/C104.md) · [Review](../../reviews/layer-recovery.md) · formal commit `cf170331aaa1d94abb5f925a287d0ebc6084d572`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch.LayerRecovery.Signal)
    (cd formal && lake env leanchecker --fresh FrontierResearch.LayerRecovery.Signal)
    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)

PASS, 216 jobs in the first build. The five fixed_layer exports use propext, Classical.choice and Quot.sound. The countable ordinal extension is ordinary mathematics.

```
fe016756ca547251a2d59aafdaebbe3024feb848f5ae4db1a79146aa9495d924  formal/FrontierResearch/LayerRecovery/Action.lean
cbdc1ef330dc375cf78605c55389f47861b6d2a2faf97ce5f05bca00158cd05a  formal/FrontierResearch/LayerRecovery/Collision.lean
5299ce226f039d1d3d21ec80ec92f4dac3216228c578cb90e714a5ff06ec2686  formal/FrontierResearch/LayerRecovery/Cycle.lean
8319bac3d5bff65d08cd68c6f3d5cf2d39fd759312b953db6239b70ca1739e83  formal/FrontierResearch/LayerRecovery/Levels.lean
d7c9ce24f5d2eac705f8bc9a88bbde1583dcb7f8e47b840d7f5d218259d7ecf6  formal/FrontierResearch/LayerRecovery/Observe.lean
8c35a01a0ebd49ffc5fe5690cc75a7a2e3aac5a7dcdaf5ae2c33758138808844  formal/FrontierResearch/LayerRecovery/Semantic.lean
249251fcd98d2d61f779c718c85e59377301a5bc07fe6a1d178dc84b64a47b80  formal/FrontierResearch/LayerRecovery/Signal.lean
7506c1ae41c6a7d0934ee334faecc76b1e634afde924706a909052a96bcec306  formal/FrontierResearch/LayerRecovery/Trees.lean
```

## Iterator section and two failures

[C102](../../research/claims/C102.md) · [Review](../../reviews/iterator-section.md) · formal commit `0b911e785dab8eece702f956d5ff2fabe3b33263`. Same pinned distribution and one thread.

    ./formal/check.sh

PASS on the combined C099 through C104 imports. 472 audited declarations, kernel replay and fresh replay of root and all imports. All three new public exports use propext, Classical.choice and Quot.sound.

```
f2bdceba5253aa29d351d8b4fecae4905f0bf98eff911c6fd8c85471a7dc3e86  formal/FrontierResearch/IteratorSection/Alternatives.lean
af387a9c393ca73af7da3971c0096c4d885b8d9476d5cac81c8ef08dbf7c1996  formal/FrontierResearch/IteratorSection/Controls.lean
c605961db25c37885c689e34e6f64ab9c9dc5c6f8c50c29974eaccd43ed8225b  formal/FrontierResearch/IteratorSection/Core.lean
b564f2013b1b73e1fbfd1d2ab90c7142eaff6c0c7f6943722cc17c6d0e1ae60a  formal/FrontierResearch/IteratorSection/Encoder.lean
c292432eb586a7c71ba30f93df1ece67ffaefe929942794251f6fee48a0dd4ac  formal/FrontierResearch/IteratorSection/Record.lean
bd89acc18de9106c9d594544b2f822905d9a49b445312aa9bb34727074753876  formal/FrontierResearch/IteratorSection/Section.lean
bf5bef2d509108817bb11679ae274571934d2640ec82d8aae97430650fbb95b6  formal/FrontierResearch/IteratorSection/Single.lean
5775364943657bc00cc050f53b7743528378f2a3bd21c526d5439b3afd9de1b8  formal/FrontierResearch/IteratorSection/Union.lean
```

## One row and all single deletions

[C105](../../research/claims/C105.md) · [Review](../../reviews/continuum-requests.md) · formal commit `bf9a8983b94ef4fef36181efd2dae440f63bf817`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch.ContinuumRequests.Field)
    (cd formal && lake env leanchecker --fresh FrontierResearch.ContinuumRequests.Field)
    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

The targeted commands passed on the proof tree before trailing blank line cleanup. The first build reported 326 jobs. The four powerset exports use propext, Classical.choice and Quot.sound. The combined check on the commit passed the 476-declaration inventory, kernel replay and fresh replay of root and all imports.

```
fdb8daac8f299f07fd959190c45165401b622793e3fe658de6356789dadf0520  formal/FrontierResearch/ContinuumRequests/Boundary.lean
dc2ab6b6b765f2295e3a43fdd20cf635abe0761cc5d9e6954536f1493aa74afa  formal/FrontierResearch/ContinuumRequests/Controls.lean
ae07f9bcce921d4f620da81b51a5249d8381b29d942185714beadeecde6a68f9  formal/FrontierResearch/ContinuumRequests/Counting.lean
88367a572f9c61b3e2ef2e2eabcc7f6c6aa9a52ea5eab929c5cc0ff3603534d2  formal/FrontierResearch/ContinuumRequests/Field.lean
1eaf8301d8783223889dc221691052fb886aafeade3aa233776a3e405f4fde2a  formal/FrontierResearch/ContinuumRequests/Handler.lean
870b670dcfa12a19ba16f9f227e2a09a8ce67fd8c516f6a29d0589ef9db1e42f  formal/FrontierResearch/ContinuumRequests/Menu.lean
21861b4ce4e6f2a5da92d5ac3363a5f78c5e60a8c9c8d983eae1aa4447e3e996  formal/FrontierResearch/ContinuumRequests/Projection.lean
7ea0e22ed8c6179321db18755c83cd483c053f59ea429edafa084e1a6f3a482e  formal/FrontierResearch/ContinuumRequests/Relation.lean
3f4e09d038887d13a1d6d2fa1d13d78888836e8fdae1cc81d981af0be6a2afe6  formal/FrontierResearch/ContinuumRequests/Request.lean
3c8608364cf538b8bfdc88c21d23c4d3a3731f28dbf202fa51f3f14387c0058a  formal/FrontierResearch/ContinuumRequests/Transfer.lean
e2680e0ce9973ecfe76b4287933b1340be0566730cab01132b8f30a96ff10969  formal/FrontierResearch/ContinuumRequests/Trial.lean
b5c7c14a04b4ad29377efa5bb8e0799a687cb3adda2a9002064700dd0cee1321  formal/FrontierResearch/ContinuumRequests/Witness.lean
```

## Hidden choices and the actual extra field

[C106](../../research/claims/C106.md) · [Review](../../reviews/hidden-choices.md) · formal commit `bc47e253d3ff6869168aeaf71f082be6e1d00f08`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch.HiddenChoices.Escape)
    (cd formal && lake env leanchecker --fresh FrontierResearch.HiddenChoices.Escape)
    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS after the export qualification recorded in review. 353 jobs in the targeted build. All five hidden exports use propext, Classical.choice and Quot.sound. Combined inventory of 481 declarations, kernel replay and fresh replay of root and all imports passed on the commit.

```
a5c2abed8bb36fab6225abad30d5a73e79c52902e1623c525f1c1b1684fdbc6b  formal/FrontierResearch/HiddenChoices/Accept.lean
a01bf056cada352c7baa649e3f8237d0d8ebe87c0a4b0611d84bdb3bf9dfcec6  formal/FrontierResearch/HiddenChoices/Alternatives.lean
3d23dd089776615fb53d63da90d4bda0c6217c1b3af3283da8b0f4cd4bff993f  formal/FrontierResearch/HiddenChoices/Boundary.lean
10b45ee0ce10fda2e5679bee6c63b63ebc7b1a05e970016c4b779b73ab583c1e  formal/FrontierResearch/HiddenChoices/Closure.lean
bfc8f66175bb5b45a9129d86a72fc5c3dd4aded205d9995ee68cf7c234788b41  formal/FrontierResearch/HiddenChoices/Cloud.lean
707c1450f61a4e131ef9ffd47a6a8016d4459ab72321a8d9e5c4e2c0a8ed1af9  formal/FrontierResearch/HiddenChoices/Controls.lean
fd429e4ac51af5dac276e4971e139a593e23af625a93d2a76693906f4c698695  formal/FrontierResearch/HiddenChoices/Count.lean
f20afdef900634c0d18bb714f2457833463fc3749938a54750598676dfa6c7ac  formal/FrontierResearch/HiddenChoices/Escape.lean
89b5b579ff22297cb81ba79b457e5a9e2402fa582a9dd49de17fd22bd1bce261  formal/FrontierResearch/HiddenChoices/Failure.lean
7f365cfe1d2d30b0d91a208bb0cb479397d90429f8166e232a5dd80906c58d80  formal/FrontierResearch/HiddenChoices/First.lean
2fe805db27676fbb8f9772b6faec12ad5c487189ff07c476b255fc916f9afc37  formal/FrontierResearch/HiddenChoices/Handler.lean
d84ccb689820b1c946f53aed054bded42ee9ad6bbcc0c4534fff18b2235b8e1f  formal/FrontierResearch/HiddenChoices/Input.lean
47352e5d4d3ed8386e83f247dc83f8ccaadc576a6aef267bcb4ca7268deab652  formal/FrontierResearch/HiddenChoices/Menu.lean
c7f5f97a4f9b6c9411d0244d8f8e407e1d260596ace5d6f25713e0a67dcdb05c  formal/FrontierResearch/HiddenChoices/Observe.lean
8c9549edffbddefcffb4049e4621282371a0e9708f064095229bfa97b2810922  formal/FrontierResearch/HiddenChoices/Operation.lean
1515d17c22a2fc28cb008c705972590c41e5af6314b2f2f472cc06335df15434  formal/FrontierResearch/HiddenChoices/Policy.lean
a2c2fd1e50e445fa77292f1214feda8c3dca9e0abfc63b61ec104e389c7aa296  formal/FrontierResearch/HiddenChoices/Project.lean
bca6f65c85e55aef0f7acd6fea5e1085c6f9936ac3f6a3aa5305a7ca42de6a76  formal/FrontierResearch/HiddenChoices/Reader.lean
09c212e0b5c69093e974fbd8e81d7b986febdfcbc5e6be508b6fdfbc28ff8ec9  formal/FrontierResearch/HiddenChoices/Readers.lean
3475f37685eada2454e3c7da4de81239d493a50052a0571997e8aa0b49af2027  formal/FrontierResearch/HiddenChoices/Relabel.lean
31a7f18598903e4cf66e0e4e5bcfa221e475198dbaf7cf35f19e93db73e6d579  formal/FrontierResearch/HiddenChoices/Slots.lean
cf9678c075c30dfe660505f97eca388d2b4f456be1ce2b06bb8c9e40d5ccd19e  formal/FrontierResearch/HiddenChoices/Supply.lean
fa07bce226a2a5a66892a5a1a18425e02be1bf2d28e99b464657bf9ccfbaae74  formal/FrontierResearch/HiddenChoices/Trace.lean
c1cf8a068eba285dc5ad21d17b0c3b55bcba1bed73be000030dab4fe3e3caeb8  formal/FrontierResearch/HiddenChoices/Trial.lean
681655135da55c25cda2c8cd51b18dc6e691bbe00edbb841d0eaf8489b4b3dbf  formal/FrontierResearch/HiddenChoices/Trigger.lean
```

## A simultaneous diagonal and a raw least predicate

[C107](../../research/claims/C107.md) · [Review](../../reviews/menu-diagonal.md) · formal commit `fddc8ce1d42a2ee1217754af5580f03dbcec8064`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS after the local open correction in review. Six exports and 487 declarations passed both replays before the separation was added. All seven exports then passed on the commit with 488 audited declarations, kernel replay and fresh replay of the entire root. The package control and raw equation use propext and Quot.sound. The other five also use Classical.choice.

```
b1b46930afff7929310189ce103090f22a9cea1f3a7e64495ac5dbf5657c0ef9  formal/FrontierResearch/MenuDiagonal/Code.lean
cf94b580226b6ec7c557e9c8debbcef93d2999c48d86d008a4d2f2fe362076c2  formal/FrontierResearch/MenuDiagonal/Controls.lean
0757d8906d03a5aa4eeac08767e7a1ba7d55a1a6411edfc4866ef64763952550  formal/FrontierResearch/MenuDiagonal/Field.lean
3d8ab7d2a307d434d38c24a8f05c507185ed11eff10396ae14535d8a74b65684  formal/FrontierResearch/MenuDiagonal/Gap.lean
44cb262836c4a889957b440ebe3d9bcf3d33784dc62ae22997a0cce9bfaaa6ce  formal/FrontierResearch/MenuDiagonal/Least.lean
a96d626934f08919d96dbaedbe88bac27bb504153e51bb4dcfe10ce3e9a47095  formal/FrontierResearch/MenuDiagonal/Loop.lean
901b06288bb60660dcd3a36753ab3fd70f131ac871d8c3ab9a001ca6945900c5  formal/FrontierResearch/MenuDiagonal/Negative.lean
f8d6c86768777acf96203b155e469254d1c512ca24e8e607d2ed51749fcae10c  formal/FrontierResearch/MenuDiagonal/Omission.lean
a9c6806a16c1b85fa3e9319446bd33d9e31f589062db0225aed0e95ed9ae93c7  formal/FrontierResearch/MenuDiagonal/Range.lean
aa55f778c5ecdaaf50c85c6bd5f607a4a24c05c2a3c466f487185da2c195ed3a  formal/FrontierResearch/MenuDiagonal/Raw.lean
2b4b04a575bdaec4b8d9f55b349b953ec6aeaa0c6ad61c60f4018977378f7096  formal/FrontierResearch/MenuDiagonal/Test.lean
```

## Alternating predicate choices

[C108](../../research/claims/C108.md) · [Review](../../reviews/predicate-choices.md) · formal commit `b643bf5a4f7deb0049431937514ec3c8adc2cafa`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS · 494 audited declarations and both kernel replays. All six added exports use only propext, Classical.choice and Quot.sound. No new axioms. The logical coding and resulting syntax bound are ordinary mathematics.

```
1e220dfcee6b0d4c3e40ea4d33d5133b9d85c4583c5efcf106adee1ac9a0d157  formal/FrontierResearch/PredicateChoices/Body.lean
18a0804de7ec2effcc8d8f9c9e62748d37b1a2dcdb7711aa3ab0ac48ca836945  formal/FrontierResearch/PredicateChoices/Choices.lean
6ef0b8447691a9190eb0178fe3d6a5fc0c32be5512a1f66b2e835948fa7ee853  formal/FrontierResearch/PredicateChoices/Controls.lean
2927c5bbd6411b9d057111faacdd4ba96e7be24d4fecb65f99b860f2db1fcaaf  formal/FrontierResearch/PredicateChoices/Diagonal.lean
1ee4bccc0212ed682af327cdfb5478209d9ae4d4ba31c41020e05e840620dc4d  formal/FrontierResearch/PredicateChoices/Field.lean
ac4ae6fa412f968240553addd42cddcd11448fa80a6be51cb04948ef83f0796f  formal/FrontierResearch/PredicateChoices/Least.lean
fd61eba4e67ea3223f2a04f50cd42fd4286a40047d60e693b88f9dff0141e1e5  formal/FrontierResearch/PredicateChoices/Menu.lean
70aa4884ccf2c25bd7082f20c26c7e35b0f6dcda02478162cfb86844590c4a56  formal/FrontierResearch/PredicateChoices/Outer.lean
4494fa2f0bd37b214f057c2de35474eab81507d9956e3c4d6530bedb6d4d8470  formal/FrontierResearch/PredicateChoices/Packages.lean
bf5a3b39da05ed2aa770e0b85f2be086b55a4c1bd1356babf67d96b64606a125  formal/FrontierResearch/PredicateChoices/Payload.lean
44164e561640c10049e0c40e386175afdd70e682bb512add4a35dcec5411d219  formal/FrontierResearch/PredicateChoices/Policy.lean
6a9c849d4d48ecb26a9812d7030ddee304760c8fe7f4872b66334fa6554644f0  formal/FrontierResearch/PredicateChoices/Prefix.lean
aa0387542bac87fead1d39f1613ad10d56b61debc6f31f60cf8b05f45fb79db9  formal/FrontierResearch/PredicateChoices/Program.lean
ec0d4a445e40e19c8c13a5e810dd017e099ba079d6fc8f8d0cddb29a4254d7cd  formal/FrontierResearch/PredicateChoices/Query.lean
b49169834906dabe087a378b400006d93c95b41c2641e5393248fd4a1ce5797b  formal/FrontierResearch/PredicateChoices/Record.lean
69b5deb2de830a12b97bce2df3f49e36efa8f81de6b4e413662193f4240b833a  formal/FrontierResearch/PredicateChoices/Step.lean
```

## One limit for many relaxed tests

[C109](../../research/claims/C109.md) · [Review](../../reviews/limit-choices.md) · formal commit `962038879d971da193c7b03100a42b2764f5423c`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS · 500 audited declarations. Kernel replay and fresh replay of the root and imports passed. Five new exports use propext, Classical.choice and Quot.sound. The setting lemma uses only propext and Quot.sound. No new axioms. The auxiliary fold application and the Σ[k] consequences are ordinary proofs.

```
649609c63c1d3308017e448551b19f1a6ae5230e24db3b4e80bc6370c27aef4f  formal/FrontierResearch/LimitChoices/Branches.lean
08826c3f3066ac101e3905fbbb64cb8d15efeafdd46d795b0ae4a641d344f217  formal/FrontierResearch/LimitChoices/Chain.lean
51e137e0a369b2e3ac038fd6a2313fdfdcb3038eff2dccd44f0e3c2514238c95  formal/FrontierResearch/LimitChoices/Controls.lean
89857e59f2d5e17327c62ac90297ecc133277ff1e9fab02017bfb1ae6f39329a  formal/FrontierResearch/LimitChoices/Copies.lean
f62c4ab6bde0bb0e96d7b4e667c2cab54a342413368beb12f7e7cbac1ab95e70  formal/FrontierResearch/LimitChoices/Cost.lean
7a1a2131843cc4a6dc55c26b4db483fcb0f7cb2bcd92c77bcb1b1a1eacbcbe48  formal/FrontierResearch/LimitChoices/Exclusion.lean
44d7fe711444b5a74d64b7db4e343772c1d1c1f68287aceff6f9914c2541e286  formal/FrontierResearch/LimitChoices/Iteration.lean
3a5e172a2d1cb8353b15bb0213b690a8912af1df7e33016b0f1c9b816877f3d4  formal/FrontierResearch/LimitChoices/Move.lean
59d539a5b456a19e2f4548dc901285411d9fc566b0f41716169e8647bca8b8f3  formal/FrontierResearch/LimitChoices/Parameter.lean
6c75cc884f9dc05dbbf0dd56aa3f3acdb6dc61328ce89bc9cfc7d3b96e07082e  formal/FrontierResearch/LimitChoices/Readers.lean
e0dd9b418d1138e1b250422cfd034547a37af14ae63fd3ca2e8333e7b3a6ac9c  formal/FrontierResearch/LimitChoices/Relaxation.lean
```

## Simultaneous retractions

[C110](../../research/claims/C110.md) · [Review](../../reviews/simultaneous-retractions.md) · formal commit `6e08b9d6809c90b7145315d5a41f80e7e1d30a1c`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS including all 505 audited declarations and both kernel replays. Five new exports. The package uses propext and Quot.sound. The other four also use Classical.choice. The countable product and modified field in the note are ordinary arguments.

```
7050a2aeecb61a1da79ddfe68997e6ef9a1c39daf1af30c2534cedb52bb376d7  formal/FrontierResearch/SimultaneousRetractions/Challenge.lean
3fcd94c00dec38239de3db70cad4ce052bbd7ff83c17fb015c72a47c74b0c594  formal/FrontierResearch/SimultaneousRetractions/Count.lean
99d3cf66356b09f5d4f8c878a55e37d5016b801668f9191453de16bb81342f2b  formal/FrontierResearch/SimultaneousRetractions/Exclusion.lean
3506f66324a5aa20c765deac4210cebc614b8d3c3f55924da669fab1daf63279  formal/FrontierResearch/SimultaneousRetractions/Lift.lean
06b9aec1bc37c535e8dbc65627269eb2a9e84db78b29d46b3d7645d576d533ee  formal/FrontierResearch/SimultaneousRetractions/Package.lean
c7b82321a658e01f3d95e1bd939a4074f2408fcf1ef15f87120df058074c6b4f  formal/FrontierResearch/SimultaneousRetractions/Records.lean
f6f954ce2dfdcec74f69abe44ec827ac8e8e26e88c97dd6f17cefd0f16947663  formal/FrontierResearch/SimultaneousRetractions/Rigidity.lean
4f23c34efc498ba6ada84a51797d56fe5ed5b6a5eebb9d7e59e338d4bab44f58  formal/FrontierResearch/SimultaneousRetractions/Structure.lean
149b327ae62d515b3cdeacc7697c4aef3dade351f0a8e2c0ecdcc727ed64bc42  formal/FrontierResearch/SimultaneousRetractions/Through.lean
690e98028723d775bd993a910f9d54e471b214d3b4d9d1dfff602838ce4b4d75  formal/FrontierResearch/SimultaneousRetractions/Transport.lean
```

## Hidden refinement

[C111](../../research/claims/C111.md) · [Review](../../reviews/hidden-refinement.md) · formal commit `02a176eb58897b0a9f717fb8291ab76e05f238a3`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS 510 audited declarations, kernel replay and fresh replay. The five additions use propext and Quot.sound, with Classical.choice in all except refinement_readers.

```
2b87a94b18805ddbb4d118ddee348ee56cc1fb3685191db4c2ed385967b9caf6  formal/FrontierResearch/HiddenRefinement/Amplify.lean
71693f24723dadd40edeb3bf281e1770f66989d6a10657465d5f5cc8a2298466  formal/FrontierResearch/HiddenRefinement/Breach.lean
774cb3cf1363b3e9051b20339265dfee3b88181b3205d3bf6e3b90fd12633765  formal/FrontierResearch/HiddenRefinement/Controls.lean
a8214326715bd96bf53252a386cf0617735b3606dfc9fd898971d0dcbe0f54b1  formal/FrontierResearch/HiddenRefinement/Detector.lean
29fc4a5ec4f8f195d5bba9f77bd8a4c219df9aff4be7d82250a90429505e6feb  formal/FrontierResearch/HiddenRefinement/Menus.lean
6c472e1f3c84e7c7b7244c65fc63a018b35156a2431620c5ca5c666438b2ee74  formal/FrontierResearch/HiddenRefinement/Policy.lean
1db5f75f87031785b46236ea8f0098e316fd338faccd303498cd8f11bff4eae8  formal/FrontierResearch/HiddenRefinement/Restore.lean
551bcd3c3169de4c38a67f9604ae8c63c232aa52f2c066327fcfe4568b04cc73  formal/FrontierResearch/HiddenRefinement/Select.lean
38f65d66874e14d70c76684e96dbfe0154be470e7a65feafd67256df20970de2  formal/FrontierResearch/HiddenRefinement/Typing.lean
```

## Interchanged tests

[C112](../../research/claims/C112.md) · [Review](../../reviews/swapped-models.md) · formal commit `8766ab2da3f065ed66a3b6da8102d74548cc4883`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    nice -n 15 ./formal/check.sh

PASS 517 audited declarations, kernel replay and fresh replay. All seven additions use propext, Classical.choice and Quot.sound. This includes the counterexample to agreement and the two original package controls.

```
54aa49bc2c3f91d3fecc8df8a91abc62df688a2758507b8c8768c50f8f7beccb  formal/FrontierResearch/SwappedModels/Control.lean
71a05be02fdb90e534d59d9839cacff2d3a4829264971cf706a299848885e877  formal/FrontierResearch/SwappedModels/Exchange.lean
83334f1b108a50c63516935e882da3fbb13515d45f4d4c151e84159246805b61  formal/FrontierResearch/SwappedModels/Initial.lean
4c29c76669c519a9d41a6e2b6cdaa7e663fefe2f4e14ad4aa6b4dc3931dcc459  formal/FrontierResearch/SwappedModels/Interpret.lean
3624d59b3680b13a15b846e4d365a59a35499fd2bbfa27923957d2e2e1654e16  formal/FrontierResearch/SwappedModels/Meaning.lean
1f1c9c52278985fb4ce3ef12aa4a190762d20dee9405c958e91a71ebf9793474  formal/FrontierResearch/SwappedModels/Operators.lean
8c5c2d931082dda4843f9e99e8cdcf63df065ab12d7aa45d54128a1a4b201e4c  formal/FrontierResearch/SwappedModels/Pointer.lean
d61bdb5b2ba23f67b4559fd75f63e11110b8e6d3adf661387cbe5559f994e1a2  formal/FrontierResearch/SwappedModels/Readers.lean
8f419e613500894e3349ce37c8fae8ba7f186d4d20bdc5b579b279c500c840be  formal/FrontierResearch/SwappedModels/Rectangle.lean
9aebf841d166e1980360f482e04b250a124bcd5c73ac4ade85abc179243468a0  formal/FrontierResearch/SwappedModels/Reflect.lean
dc2fcdafe109b4dfe5b6d6e89a1da42cab61fff8b0c305c09924153007898a6f  formal/FrontierResearch/SwappedModels/Row.lean
8062a39543ae3202da8f7b83374169f82d2a1a4cc222b76b3df3803d380060bc  formal/FrontierResearch/SwappedModels/Sound.lean
67f3f7416692da10a8a331e405834ca95d5890d60c247cec6f66345db8d12c49  formal/FrontierResearch/SwappedModels/Trace.lean
81f33cd76d2876935d1ae71a77f06929ebfb3b159613fc6238b8ff5b04995ed2  formal/FrontierResearch/SwappedModels/Typing.lean
```

## What the actual decoder must lose

[C113](../../research/claims/C113.md) · [Review](../../reviews/erased-arguments.md) · formal commit `98176b628338011b9a5f30e223e7e1175d64d111`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS under Lean 4.33.1. All six new public declarations report propext, Classical.choice and Quot.sound. All 523 audited declarations and kernel replay PASS. Fresh replay of the root with all imports PASS. No new assumptions, external oracle or bounded search. Read the distinction between the typed open transformation and its semantic arguments in the review.

```
9d7adcc7131449f580e413547ca95e1087592130cb8d4d77f954bc11e792c481  formal/FrontierResearch/ErasedArguments/Change.lean
e5edeb597db04be94aac3114c8cf31f71b35d94aea2f6a6267b4ede2e331c278  formal/FrontierResearch/ErasedArguments/Controls.lean
3ab04c541cdb32f7027667e5afa6cf3a2f8800b3da3d5912295e50496acfde35  formal/FrontierResearch/ErasedArguments/Decoder.lean
af93b86a3f763d20d337bbd8aaf7cad472fcbed08186b8dd48a767557ca02aa3  formal/FrontierResearch/ErasedArguments/Experiment.lean
4316c3beed7ffae63c17fa299518cb8563267c3e2d78cbdb9f71f1df7504b935  formal/FrontierResearch/ErasedArguments/Fields.lean
6c4a2f9a45eaf20a200a29d53c38e2ff87f02e10309760bc561cc181896b92d5  formal/FrontierResearch/ErasedArguments/Intervals.lean
e0e5bbf87c1b43b024dd04c2a45b92ad1fd10ef928a986c5c67a80c196f786c4  formal/FrontierResearch/ErasedArguments/Intervene.lean
7d6da46b8a6b63a7ee2eb0eb8d38b4caaece50163e2bd2337a6250513ecd36aa  formal/FrontierResearch/ErasedArguments/Mask.lean
c653b7498b336b88f874220477a1f53fd0bf7e715cdf6c7afd26f428c99bc554  formal/FrontierResearch/ErasedArguments/Menus.lean
0e4716a89d6b8fd4eace1ffe332fb91a78ca67934c8d4b3e809195239a855012  formal/FrontierResearch/ErasedArguments/Reduce.lean
05f829bf3f563d8a6f8ab362ddc29a10a9548cf1b09641fbaae37f9f9adf5e40  formal/FrontierResearch/ErasedArguments/Switch.lean
1e65a607e7a524c30cea65267cfb017fbab9d4eb819ef2a830fdbe17e9e3c387  formal/FrontierResearch/ErasedArguments/Term.lean
```

## A captured identity with two different type arguments

[C114](../../research/claims/C114.md) · [Review](../../reviews/captured-identity.md) · formal commit `354538e1a3845b233dcfd999eba32344ee692b11`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on Lean 4.33.1. captured_split uses propext and Quot.sound. captured_observations and captured_range also use Classical.choice. All 526 audited declarations, kernel replay and fresh replay of the root with all imports PASS. Height and width are universally quantified. No sampled heights are used as proof.

```
f6fce072bc9e1eb52215585797c3a53eefb448f6f4c2b6400c2e2edeb6799020  formal/FrontierResearch/CapturedIdentity/Action.lean
efe25953eb60c93cc2ae0917ded9ccb27b57434cc59e4ac5f8d3b91f4ddf1f00  formal/FrontierResearch/CapturedIdentity/Compare.lean
efab0469a793535a4a8033a6244b30263917bd099e75205b624f3e9ac07e21c5  formal/FrontierResearch/CapturedIdentity/Handler.lean
9eb57a6509992b5404d6ac7e2968f9ca0583a0f856deb9a023606235b522d4ed  formal/FrontierResearch/CapturedIdentity/Observation.lean
b79e1aa221392c7a89a49d7a8a85087d3686cb46ad9bb2ce0e39adf68e5a3916  formal/FrontierResearch/CapturedIdentity/Pair.lean
10495c7fc1e5726543a9cbd895d6837cb8a9e7b5e1c411df5e62216ca268d6df  formal/FrontierResearch/CapturedIdentity/Projections.lean
06816c5f05b8eb9b43537fbd74cf6db4301c97450bea2c24427e1f45de24563e  formal/FrontierResearch/CapturedIdentity/Relay.lean
2c1c2c3b1ccd7d59367400ed791217c4c9b5abfa66753bceafae60f8397d9c2f  formal/FrontierResearch/CapturedIdentity/Result.lean
```

## Replacing erased arguments

[C115](../../research/claims/C115.md) · [Review](../../reviews/replacement-values.md) · formal commit `9e2e1f0bb4a126b4ad0196b858bbc332d8326dde`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on the proof commit. All 529 audited declarations, kernel replay and fresh replay of the root and imports passed. The three new public declarations use propext, Classical.choice and Quot.sound only.

```
2d0584a734b9e6f3ecad28899541fa43fca75a233b949ed6b900387f89fa3336  formal/FrontierResearch/ReplacementValues/Agreement.lean
71bd3f219d0d4445fce177c3d236ff4062c1bf0f399d625fa51f7aa3deaccfd4  formal/FrontierResearch/ReplacementValues/Delay.lean
6d0c4a403d2198cda2c510e14c8e6daa0ea8df41a1a0e237a1d4c731a0b03ec7  formal/FrontierResearch/ReplacementValues/Operator.lean
28e6c71152b143285afaafc4776e653c394b3c3e2ef640b9d9e524991b67aa82  formal/FrontierResearch/ReplacementValues/Pad.lean
dafe7e52e41fbae91ac61f9f4dce7dc3c7120b9e5bda23f8e72295c0ef201ed9  formal/FrontierResearch/ReplacementValues/Pair.lean
4063acede18881f44f584c4af34dbafefca48e005c7a1f186cec82fd49d6e67e  formal/FrontierResearch/ReplacementValues/Probe.lean
5d4c7452b5fcc0cd828c809070a048f7dc5b73859aba4969b6b222a738cb7a4a  formal/FrontierResearch/ReplacementValues/Restore.lean
0f9bdd4e15215196e48b488c2a8f57edf94de54dbf4ad477a4477ea6c35e6119  formal/FrontierResearch/ReplacementValues/Result.lean
75927c773abc51901d3190e8b42803171d2bfac56c9c5fd827d184a9a80fa19f  formal/FrontierResearch/ReplacementValues/Transfer.lean
```

## Finite decoder demands and exact occurrences

[C116](../../research/claims/C116.md) · [Review](../../reviews/finite-observations.md) · formal commit `8b131e5b128384f2e850bfd00778952089a7985b`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on the proof commit. All 533 audited declarations, kernel replay and fresh replay of the root and imports passed. The four new public declarations use propext, Classical.choice and Quot.sound only.

```
6b59bce4f59a1ceb3bf2359774dc7b2249c3b20405b83ce626f78de29f10b48c  formal/FrontierResearch/FiniteObservations/Bounds.lean
4364a746d8587c9be87dd34ea38ff363c5ce66f07211a8d8cdbf83be0fd59902  formal/FrontierResearch/FiniteObservations/Colour.lean
bff9354af26382a90353cf77027d94fd5c4e9310f4f96f4f92d712bbeae8c6b2  formal/FrontierResearch/FiniteObservations/Controls.lean
d4a00ca99b9b5d07e7ceccdf6460ee07ad66562d70b395edb947fb37d0d59f3f  formal/FrontierResearch/FiniteObservations/Copy.lean
fd82c4bcc50b86605209ed1da641fb8a96fa0232316a737e4b34b13042fa132b  formal/FrontierResearch/FiniteObservations/Game.lean
98305021dee620c2864222d3bacdbbded394b5d47bba966ec5fc2a51c4128010  formal/FrontierResearch/FiniteObservations/Plans.lean
3c4667eb6d96f149488765b2b5bb66e0e97f64ac7c6eb81dabecda427fdec072  formal/FrontierResearch/FiniteObservations/Tests.lean
50a5583c0f9e5f77ec88257ae6d0a68d603b0722722ced44d09811663491f948  formal/FrontierResearch/FiniteObservations/Typing.lean
28d1fc08ede33fb91fa779ef00b13e19a4462caacc6f5ab297549372a4e4c9e3  formal/FrontierResearch/FiniteObservations/Witness.lean
```

## A single token with exact resource use

[C117](../../research/claims/C117.md) · [Review](../../reviews/exact-resources.md) · formal commit `e6aa9f0dfe261d840940e92e54dbb0d335739373`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on the proof commit. All 537 audited declarations, kernel replay and fresh replay of the root and imports passed. The four new public declarations use propext, Classical.choice and Quot.sound only.

```
c8ef4fb4ec92338979377afaa35c677eef40b6fc2d92b5d08affde86205ce702  formal/FrontierResearch/ExactResources/Application.lean
9e2691880d39a0ea2d8922a5ce24453b995a868777e74534d2471b404fed1e71  formal/FrontierResearch/ExactResources/Bags.lean
b8247b982a95ee0920030fc52cbe6e2849edbf022c089cf2d5e1602003e21e7a  formal/FrontierResearch/ExactResources/Conversion.lean
fadbf2feb5897f2c5a72596156999262db737da5a18e58510f3c9059f9e9f363  formal/FrontierResearch/ExactResources/Count.lean
1628ce75e93ffb4b839aaefb65c08bc756e83ab11e101211360a2d667db0d744  formal/FrontierResearch/ExactResources/Gather.lean
6b364597cf5c3754d51bf9bd645561561eb0483c4ffef320a7801f062e7b9bae  formal/FrontierResearch/ExactResources/Instance.lean
4b60c1a482edcf35c9385aa5d023321b70f15d35e5ab02850a5465174a38637e  formal/FrontierResearch/ExactResources/Meaning.lean
28325d3fca4140d1755d4f70d507c9aecdf0e8d14b4ef6e2f8721e572695fb46  formal/FrontierResearch/ExactResources/One.lean
cf228d566feed9d7c2852c090e31c396cdae2b192606f1cdc8d63ab3f548dda1  formal/FrontierResearch/ExactResources/Programs.lean
61ba8ae7afa737f784e1684d3bbdc1e2edc619ffa8646ac4542e0aa1f0a61fe8  formal/FrontierResearch/ExactResources/Relation.lean
7000bd31fcd5e708c3860331c9b8e97005ae4f9b117780401bcec7ac763c793d  formal/FrontierResearch/ExactResources/Results.lean
5bf2bc79716458856ad5f1ae4dccb26bcbb07bd7b0edca88c65cc1b0eaf617e5  formal/FrontierResearch/ExactResources/Types.lean
a4d1ff83324f6b5b9697fd5c42271e23d025290e8ca0221990ed955664ef98e9  formal/FrontierResearch/ExactResources/Typing.lean
167f35f5ed440f72f448655f48ae9af582b5acd240e656a2e6bfb538bde5c52f  formal/FrontierResearch/ExactResources/Weight.lean
```

## Shared observations on one token

[C118](../../research/claims/C118.md) · [Review](../../reviews/marked-observations.md) · formal commit `4d66c8ee689d5abd2bf8a0c3e8ab7887f38389c0`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on the proof commit for the full check. All 541 audited declarations, kernel replay and fresh replay of the root and imports passed. The preliminary build and audit identified the axiom sets before freezing the manifest. The new continuation example uses propext and Quot.sound. The other three new declarations also use Classical.choice.

```
3053dd6603ee7f6a1357e8578ad62228146e01bc597262cca52e1f7c59ee13bb  formal/FrontierResearch/MarkedObservations/Bit.lean
9a25f77a382e4c1daf672fb3be7eee99bc41c7b8a03ea82eb7a82dbcd9fc6543  formal/FrontierResearch/MarkedObservations/Example.lean
e2f01ab7420ee4682b654496843d8ef2e18692491cf9cb0f43cc9f49c9640f98  formal/FrontierResearch/MarkedObservations/Menu.lean
a4bf2f2ea4e6fcf199f46de3ecabbd6ea48fb2f06525073396ded32a1bf769f0  formal/FrontierResearch/MarkedObservations/Paths.lean
8cbd035a7a8ede604d682b8757b7898dd9a2259a96e06907b0b158877985d21c  formal/FrontierResearch/MarkedObservations/Probe.lean
330d954793187ab5de5aad9fcefb4cffad946ef51858b15477093b69fd1616e9  formal/FrontierResearch/MarkedObservations/Prune.lean
94f28722e8ae54852bf298d529a5492e467c540a6cd2a9b089eeed0cc32338df  formal/FrontierResearch/MarkedObservations/Read.lean
5955efce18078995ad446c50a48f668d073031f51999837838fd42d7eb10038c  formal/FrontierResearch/MarkedObservations/Result.lean
272a6b6aa9966645e58345302b1b262c6543748c38adfd879307d5f6d32db7b0  formal/FrontierResearch/MarkedObservations/Typing.lean
3ec2abbc8f7fcfa68de65fe8dfff829067920f49cc2af7cef167676b55ed758f  formal/FrontierResearch/MarkedObservations/Universal.lean
```

## Charging every occurrence

[C119](../../research/claims/C119.md) · [Review](../../reviews/charged-tests.md) · formal commit `5399dd3df55dd61702b824b61a9856c82f93e0e2`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on the proof tree. All 546 audited declarations, kernel replay and fresh replay of the root and imports passed. The five additions use propext, Classical.choice and Quot.sound only. The ordinary Boolean compilation, unpadded repair and Church simulation are outside this audit.

```
9dcf81146dc6c72dc20bcc996c68ba14264da0a8df7c1d27c67557ff27a4e92d  formal/FrontierResearch/ChargedTests/Acyclic.lean
ea35bf6e771e7f22c5f08b52e6f6fa9a79b222a1a791a3f4f62b58e40ae97822  formal/FrontierResearch/ChargedTests/Balance.lean
f45546442d880a9a4b78168c348dc18c913b061757a1e0e6fa03a2f88739921a  formal/FrontierResearch/ChargedTests/Boolean.lean
8dc0e22b0832d525891cfc1deea008b430a20ed595415fdf074b0bd4a987bb50  formal/FrontierResearch/ChargedTests/Chain.lean
8d9ed2a05aaa77e71536dcd22caffc426c403d284ff7a790099a6cd5256ace2a  formal/FrontierResearch/ChargedTests/Literals.lean
538a8010fd8d4b76de21b15c34155ceccd1254e61fd1a34bd47897a22579fbfd  formal/FrontierResearch/ChargedTests/Menu.lean
d72c15d968a8507def96ebe2e353de233d1e85ed1809b4760643084bb1c88c4f  formal/FrontierResearch/ChargedTests/Pad.lean
6a985c5004b65f91f6a3de4bafa37146903fa3cba7c0b1f13f5a5a4afa81b445  formal/FrontierResearch/ChargedTests/Rates.lean
7a2b69ad64494c66ad354433583bd70c7ab93ff7e60a1519c9299ecdaa539a24  formal/FrontierResearch/ChargedTests/Result.lean
6280e74c4e276ac9cf4ea9878b2372b90f901e18c1632f5adce5853a1e1be199  formal/FrontierResearch/ChargedTests/Shift.lean
27002eddc65981d90c8829e484d32ec97743ff3d4d97bdc7a3e1acc08af2046a  formal/FrontierResearch/ChargedTests/Translation.lean
d69ba1c2850be234a0b7ef924d73fb38a6e646eb46efc6621feccad976e0c836  formal/FrontierResearch/ChargedTests/Transport.lean
027ed3c12c592787dfcb09dd53d3a8b68a7a61cc75f52e33cb9c8b8afc4dc32e  formal/FrontierResearch/ChargedTests/Typing.lean
```

## Identification of trace addresses

[C120](../../research/claims/C120.md) · [Review](../../reviews/trace-relabeling.md) · formal commit `678e167a3225b80b659d4e4c5d77ef0f4d401e39`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on the proof tree. All 551 audited declarations, kernel replay and fresh replay of the root and imports passed. The five new declarations use propext, Classical.choice and Quot.sound only.

```
e9ec6889c317638ae18160bad35aef735bda97a8a7dbeefef58321568625f48d  formal/FrontierResearch/TraceRelabeling/Action.lean
12cc7b41d87bc94fe2a985e5c987b7e3ec4a88a5527756fd7809299d1d114aea  formal/FrontierResearch/TraceRelabeling/Bags.lean
c31fc06793b61260d67e5a29c1aac7d6ad1062a30eb21a30eb22181e5144ce67  formal/FrontierResearch/TraceRelabeling/Collision.lean
e060ff79735e21ed8c1da1285741615ddb744810eeb93c2f926cf576bb367bf3  formal/FrontierResearch/TraceRelabeling/Fold.lean
36b3472e5256755b1fb174adc8c78bc350e8f58dc9ebf872168672ca0ce1cd36  formal/FrontierResearch/TraceRelabeling/Forest.lean
574fa934e7094f24d88d3d7d17f840465d73e6f7d12935395f0b55121ec9d4e5  formal/FrontierResearch/TraceRelabeling/Link.lean
ae38d9298b6f7aa10a38620205d57c325976d2aaf32ee17080fbf88237e20511  formal/FrontierResearch/TraceRelabeling/Ranked.lean
5220c5cf085c30d6801260e7cac6c92624629b2ff0b6f5b9fbf72d1eeafdc2d7  formal/FrontierResearch/TraceRelabeling/Result.lean
660a8e102f296ac8f5059318523c9bf2f394131fbfa23dfd037eaafe1b64dc6c  formal/FrontierResearch/TraceRelabeling/Step.lean
f6a6cfc9fc7649fb22404dc5b1854b2f2b329a26407feba639d5641bbbb65b37  formal/FrontierResearch/TraceRelabeling/Test.lean
5822c37e62bfeba34e3f410afacef82eb5886529fbfb119b30ea5c80e7352118  formal/FrontierResearch/TraceRelabeling/Two.lean
ba57158a0cc422bd7784ba8c6fe749d0ddfa83657fa6e023469ef52f457dc099  formal/FrontierResearch/TraceRelabeling/Uniform.lean
```

## Prices through unrestricted variables

[C121](../../research/claims/C121.md) · [Review](../../reviews/address-prices.md) · formal commit `9259a95c37e540fed0fb805946eae41fb67a883f`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on the proof tree. All 557 audited declarations, kernel replay and fresh replay of the root and imports passed. The six new declarations use propext and Quot.sound. All except raw_preserved also use Classical.choice. The preliminary export build had a syntax error in two local opens. Qualifying the name and rebuilding resolved it before committing.

```
65a7548d85eb32ba5f4010363d63a0bc86be2dcde957c87b7d7cd43117041b97  formal/FrontierResearch/AddressPrices/Choice.lean
1d1deffe0a0c51e52ecfefefe651d3c9ad18816efe913bb9ee5ea24e7dc15eb0  formal/FrontierResearch/AddressPrices/Diagram.lean
c6cbf4aaf345ab08ceed6902a3773acfb6c0543af0b0d69839c3c8f167bfeec9  formal/FrontierResearch/AddressPrices/Forest.lean
1b411ade820cec215f16544944d7806915e633794a467124622197dd3f0e59c3  formal/FrontierResearch/AddressPrices/Fresh.lean
7060a557534a5d68d8c4f5b5fee087756ba128a45cc3f1e927445822b5aa470e  formal/FrontierResearch/AddressPrices/Lift.lean
6db45cceb54bccd66179613fde73cf6bc62fe1f4c0e07c7c3cb32bbb45c51808  formal/FrontierResearch/AddressPrices/Meaning.lean
fe8a32cc32cb0742a88d5bb6310806a6c2a2b466bc989d2d14e4bae86c3f5044  formal/FrontierResearch/AddressPrices/Probe.lean
ea79f00d9d23bbc078208831f098bab1109df781f4e8b88965590f8e9f4e7868  formal/FrontierResearch/AddressPrices/Pullback.lean
516e7cd1d74a5c9862c57516119eea04d7f1617399c3064ea1d850af6b0c3451  formal/FrontierResearch/AddressPrices/Repairs.lean
e8c01e6b6d91d3fef8f24408cc261ca9b3795492e9f83cf68d2fd655e263e86e  formal/FrontierResearch/AddressPrices/Results.lean
d333ef5f5a813fac79c36b339f2eefc9057712c66befa9d3893eab85f434db77  formal/FrontierResearch/AddressPrices/Spine.lean
1e4eef22473606bacc52f34b8ea4145a6a906ff387eeca47503ff920f18a2ed5  formal/FrontierResearch/AddressPrices/Support.lean
```

## Two traces of one program pair

[C122](../../research/claims/C122.md) · [Review](../../reviews/paired-traces.md) · formal commit `1d19895dc107664b1440077f90e63473c79c1c9d`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on the proof tree. All 564 audited declarations, kernel replay and fresh replay of the root and imports passed. The seven new declarations use propext and Quot.sound. All except paired_preserved and paired_fields also use Classical.choice. No formal dependency on the informal raw selector terms.

```
1c651ddb2c361eeff0e194f8b70083c16069808e3d9aae034771cd147690ff4b  formal/FrontierResearch/PairedTraces/Block.lean
742400de9982cd35e15422f2991267527087ed829a6ced97b5351f7e3e736419  formal/FrontierResearch/PairedTraces/Compare.lean
5f50ca26d8209c00e92f07e048f9358724272925819d3d89ae09c3fe29f2af49  formal/FrontierResearch/PairedTraces/Fields.lean
41238ab597e8a35282fb0f2df8c600a25659a79998527d5166ff3fe60d80a103  formal/FrontierResearch/PairedTraces/Pairs.lean
6658787b40b483eec4b89a5b4844f20c59e88c44683cb5225c0e8882290cebb8  formal/FrontierResearch/PairedTraces/Raw.lean
473b2701442e9f186c6eaab82cd62fc5b4486ada9d8ac159614b63aa58281b57  formal/FrontierResearch/PairedTraces/Read.lean
6c45be163be99e6aea772add99292ed464f36569aad04fae5a920430f701d8e4  formal/FrontierResearch/PairedTraces/Result.lean
25f5ed04b5ffa36dceca2e75434b1b3b3ea52f5aa9bfe7bf20fa2bb7ecbc1fa7  formal/FrontierResearch/PairedTraces/Spine.lean
686241d36b3b88a2d9a455fe3286e561eaaf21f0bfbd90ed8c818009c8062744  formal/FrontierResearch/PairedTraces/Survive.lean
```

## Two tariffs at one binder

[C123](../../research/claims/C123.md) · [Review](../../reviews/binder-prices.md) · formal commit `85d2b6d7b6edd4d6c9568c336ed098dac8c38e71`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS on the proof tree. All 572 audited declarations, kernel replay and fresh replay of the root and imports passed. The eight new declarations use propext, Classical.choice and Quot.sound. This includes rational scaling, the positive witnesses with arbitrary handler labels, the three-label obstruction, and the initial-token control.

```
cbf83e03fb38e57410e486335f8f7f85547ad7fa686a161eb95f71cc1225007a  formal/FrontierResearch/BinderPrices/Amounts.lean
0eb544109e1ecac7d1125ffe99285997ad172f3e03f18aa5cd5f42151bcb8572  formal/FrontierResearch/BinderPrices/Capacity.lean
3544ff88a37da1665ac4fc8367ede380dc0785fcc5ab4ab8af30ff39cceb602d  formal/FrontierResearch/BinderPrices/Choice.lean
e4555aee641403c77f4f7ac242e07758cf1a801ed535bae9504befb761d0e489  formal/FrontierResearch/BinderPrices/Control.lean
8dc90bd069bb284b975c111260a138e8a01498b1101f2b9ef1f7a1b1a5428ff3  formal/FrontierResearch/BinderPrices/Demand.lean
376d11bc13df285720b07eabc465a122e0899a65bb340698c2fef9c0daf62741  formal/FrontierResearch/BinderPrices/Difference.lean
303f3ffc8d8f09ade46f80920b49712f561ddbe0da57df729894daa3c1933532  formal/FrontierResearch/BinderPrices/Layer.lean
19e1519bf6f2b6d628fd0b6aba14825426a9987f418532883188948bb0b7b943  formal/FrontierResearch/BinderPrices/Linear.lean
626d61580438b8dff66761bf49223606b713cd9ce5b1eae05dd656a5958aca54  formal/FrontierResearch/BinderPrices/Results.lean
87bbe448b86a0e35199f854911d3dc06b89005ef3a4ac924157257bef5b6ca33  formal/FrontierResearch/BinderPrices/Retain.lean
a332de77a7e16cc193087b6593b0148918722bd02e84b97984cf3556b2dc2138  formal/FrontierResearch/BinderPrices/Rigid.lean
7c69a1892bcf947117ad500cf1e99301b92a7ce1454cdffb98194400d28a3044  formal/FrontierResearch/BinderPrices/Separate.lean
93e89cb894fe39fa5a4f8572da7dae8cbea7d05787358e589cde248314d8e23a  formal/FrontierResearch/BinderPrices/Sequence.lean
b30a8d808dddacae06fdc481d22d686f7640793f97039b56841d2b9959a2c3c9  formal/FrontierResearch/BinderPrices/Shift.lean
21962b16c3741255336cf401b4e44dd31682eec9023f356f7d1841f4799a62c2  formal/FrontierResearch/BinderPrices/Sites.lean
08d03d04006377d0ca1f5bb375e3387734c3ec4dfc7a2ebc5f50594363c3e8a1  formal/FrontierResearch/BinderPrices/Three.lean
9b5e8f386bab266bcc69a8ce74c13f6c93e7cc95f36305a597b090c4608eced6  formal/FrontierResearch/BinderPrices/Transport.lean
28c4fdc169baf24822e305c6b0d3882188514a6470bd788da2591a1f897600f5  formal/FrontierResearch/BinderPrices/Upper.lean
c4817c9f8e92c67b4c2d06913db1a5045e582b81cb1e4949e8f319cdab48926e  formal/FrontierResearch/BinderPrices/Witness.lean
```

## Choice unions and the Church carrier

[C124](../../research/claims/C124.md) · [Review](../../reviews/choice-unions.md) · formal commit `63b8253675932c89cd1a6781f945bfe1f1547e9c`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS after qualifying Policy and changing a duplicate public wrapper name. Nine new public declarations use only propext, Classical.choice and Quot.sound. All 581 audited declarations passed, including kernel replay and fresh replay of the root and all imports.

```
682bcd23d155ec99b23779d1f814d325b0aea067ff4bbe2f14baeeb0bce735b5  formal/FrontierResearch/ChoiceUnions/Agreement.lean
c6aa391d7fd12ba032542635c458ec0495ff973a95ecc9f75a3f6b83cfafc7db  formal/FrontierResearch/ChoiceUnions/Church.lean
630145ff268fd41c61530fca16cb2ca273f45b5ab249ad64b4129ab79c894112  formal/FrontierResearch/ChoiceUnions/Fold.lean
92b7750945af6a61163d39b027546054cffb6950ffa31df9ef23df78d4423687  formal/FrontierResearch/ChoiceUnions/Lower.lean
58cd682bee06ea0410bfee0b385b18ff656392c1930946dba6666c3efc799b6b  formal/FrontierResearch/ChoiceUnions/Menu.lean
0e68cfb9909db9623eadb6114a63f197a58c8d4b0d8ab6c64cf50ff81af6698d  formal/FrontierResearch/ChoiceUnions/Observe.lean
1f3ae3093d6e3e44ecb292c77052dd8b35122dfa384bcd844f6f77b329b411a7  formal/FrontierResearch/ChoiceUnions/Partitions.lean
c8bf4e98c6840fa4a4347b7422a4f84eadd442e627f362b24cc58b164913e8f0  formal/FrontierResearch/ChoiceUnions/Records.lean
d4e382c8831359a882c833aa28bc20470c7ffa1f847a30a046fa3dda8f9f0dfa  formal/FrontierResearch/ChoiceUnions/Results.lean
4548534ea454f2ba4253bb86fdd6ba1651978270ef75e447a8dfcce5efb78c3a  formal/FrontierResearch/ChoiceUnions/Shapes.lean
ca4dbf75c2d348e9ec7048a8395d5bb033596a0c0c6715d901fb2038c8de233a  formal/FrontierResearch/ChoiceUnions/Typing.lean
1b7d5faf294fd1653da9cf5475e4d66def4a1cf7e04bce691804ee30ef8358a8  formal/FrontierResearch/ChoiceUnions/Union.lean
af02d3a3e722fef12331354813377a87ad949afffa2062847f867806dce799d6  formal/FrontierResearch/ChoiceUnions/Upper.lean
6bf520df28c5f677e0a33c8caa92ff58ad2afbd4aaa0b19c54f4d026f10c29e9  formal/FrontierResearch/ChoiceUnions/World.lean
```

    python3 scripts/check.py --experiments

PASS on the C124 records, including the organizational checks, unit tests and E001–E004. The formal field of this separate command is NOT_RUN. The proof check above was run independently.

## Nested inputs and the forced off-path choice

[C125](../../research/claims/C125.md) · [Review](../../reviews/nested-choices.md) · formal commit `7c1112f31094da95ed464a5297ea7b75020ca952`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS. Thirteen new public declarations use only propext, Classical.choice and Quot.sound. All 594 audited declarations passed, including kernel replay and fresh replay of the root and all imports.

```
23420416213a6e02e8a53107d6af109fec62fe05fdc3c9e28b56217c9e0d2e80  formal/FrontierResearch/NestedChoices/Blocks.lean
467ae82c04231e986c948fc40e21d67b81b487b1f77195f54c51bb6a339f53b0  formal/FrontierResearch/NestedChoices/Body.lean
46880b1c884c391754d3a7d567fab01d3b07d2c42b58bf010ecaa5ee6f837f5c  formal/FrontierResearch/NestedChoices/Challenge.lean
b4c174b11baa930d737991e177a7d96ef4487317814d90d14a37c4a081c7b0a4  formal/FrontierResearch/NestedChoices/Church.lean
f1dc50e854f6a3d14b31103a9fae0a332e7797b7c700834fe296f15752cee311  formal/FrontierResearch/NestedChoices/Codes.lean
3f3480102fba0e1c39ebf18b21b29b9e3afb8735b781fb8f6f091b315b1b5f12  formal/FrontierResearch/NestedChoices/Coincidence.lean
77ca22674f5c706a112be40e477f703660ce74ef3e8a9957806f39b0d78f90ac  formal/FrontierResearch/NestedChoices/Controls.lean
133c94104e8724715b2fd97e6363401ba58b1414582062ef5fb5bb863f38077c  formal/FrontierResearch/NestedChoices/Demand.lean
6dedd85dee6aac4f3f36babbe1a131e4e75e3460d3c133f3cd88ede49a706d5b  formal/FrontierResearch/NestedChoices/Gate.lean
8c8d6b80188b40bf7b09f51b1fba45389f9e0052cb534ec4306f9d61e1a70687  formal/FrontierResearch/NestedChoices/Grammar.lean
1a3095fc8168bad9cf3155f2d6e0fa2df071c72f0d15f00900ae3c03b4a10cc2  formal/FrontierResearch/NestedChoices/Inner.lean
ce8ad751348577fbabd9838a8ac8ec570d21a8c77ed522cb2a80091392c1a67b  formal/FrontierResearch/NestedChoices/Readers.lean
ed91e2503e2f81518b5952953f4a0f27a0a928b50248fb8a5e6b193bc53ed842  formal/FrontierResearch/NestedChoices/Spine.lean
a500623cee3e51252f12103e41b347a3fee04fa1e6874fba7b9579e43f45c22f  formal/FrontierResearch/NestedChoices/Towers.lean
88362054757361d1e1c303348279b5111cf22757d15eee820c97224da5ece39c  formal/FrontierResearch/NestedChoices/Unrestricted.lean
```

    python3 scripts/check.py --experiments

PASS on the C125 records, unit tests and E001–E004. The formal field of this separate command is NOT_RUN. The proof check above was run independently.

## Rigid copies and the symmetric choice

[C126](../../research/claims/C126.md) · [Review](../../reviews/empty-path.md) · formal commit `b04ecaa0e6b4413993e1135fef13535c164157c5`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS for all three. Lean 4.33.1, 605 audited declarations. Kernel replay and fresh replay of the root and imports passed. All eleven new public results report only propext, Classical.choice and Quot.sound. These checks concern the local proof revision above.

```
03456540b80d2b6aa63c7df1ea21650be698c8b595943defc92d11805ead2f12  formal/FrontierResearch/EmptyPath/Flip.lean
2a1080e3d55e7d7544188e5ad14aeee1c65a8eb9a7cd167adfcba782f1f64cf5  formal/FrontierResearch/EmptyPath/Join.lean
ac1bf90a525b1f75bfa6916e073dfa83c2eba1953dacbd026df985607d28eb41  formal/FrontierResearch/EmptyPath/Neutral.lean
6092dc7fa6808e8082a2ad52d8de16e25b537745629ba5461e174251a20c976f  formal/FrontierResearch/EmptyPath/Options.lean
43679fe377ab8324a12777bf0a54f65c4bc601f4eda92ec565d7b486c04e184b  formal/FrontierResearch/EmptyPath/Probe.lean
14d58bd47e99a6f577bbda9af640bf245042cd0feb104c1347eb9f29c9e70950  formal/FrontierResearch/EmptyPath/Reflect.lean
ebe8d8fc96818938c3eabd071ca1672f6e0729cfdf6e2b16a6e42fc0a74ddd05  formal/FrontierResearch/EmptyPath/Results.lean
7d497d7240a5438e4578a9c347b81cc9eaf36c2131ddb2487aaf9ef3dc98170d  formal/FrontierResearch/EmptyPath/Spine.lean
7b8a65a1eef3339ee5cfaa86470be7ffc00e56b48defa78fb6f9eec4a679eda9  formal/FrontierResearch/EmptyPath/Symmetry.lean
12665bec5070e6a2b04638c45ceb30ba4d431484ef0da43540b531c9c4ff8c3b  formal/FrontierResearch/EmptyPath/Transfer.lean
a5e2dc0599b09e97accacb1c4667ba806a3104dbc950a436e867d243d62514e5  formal/FrontierResearch/EmptyPath/Unique.lean
```

## A mixed binder that isolates individual signals

[C127](../../research/claims/C127.md) · [Review](../../reviews/finite-exceptions.md) · formal commit `075ba61c73c0cc4c2bc6ebef8aabb52c85d29bf2`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS for all three. Lean 4.33.1, 617 audited declarations. Kernel replay and fresh replay of the root and imports passed. The twelve new public results use only propext, Classical.choice and Quot.sound. This is a local proof check.

```
a4f358687f206804b4a2ce26cffe2bda5ae4e202ee8e0c5c5fe2d5f1d300ea14  formal/FrontierResearch/FiniteExceptions/Body.lean
1c65e46d186a0e2351c2e4dd88d0f7d4ace6f46bfd51f53781ba92d16f52611c  formal/FrontierResearch/FiniteExceptions/Bounds.lean
38a7c039729d53b64e1f0f6f6c7ca630bee9b4053cf5a92161d7b2e0982f1d2b  formal/FrontierResearch/FiniteExceptions/Closure.lean
fcfed780f0c8e866e923888f864aca337ed868736d5e69df38ede15c13424df8  formal/FrontierResearch/FiniteExceptions/Controls.lean
c51378cab3d34b7b8d7485b8273cbea3d9ca306cd275d2e6d108cfee36b8b200  formal/FrontierResearch/FiniteExceptions/Locate.lean
4f04995c3bb809c3b6323bd879cde5db8de8867d14280c5d5c874c58ad6d877a  formal/FrontierResearch/FiniteExceptions/Menu.lean
ef610730e60b35d1ff298ee9051ea580bbe79c58c5f226708fd80950f2de4827  formal/FrontierResearch/FiniteExceptions/Missing.lean
8bacf59540c2be5fe7f499a70b1f69b6b2defe1140cb52f8cea0cab152790703  formal/FrontierResearch/FiniteExceptions/Moving.lean
5a779b68c8f56a55997c63daf6c8d9220bd7adac68caf8a9f247fb69ccd09a30  formal/FrontierResearch/FiniteExceptions/Prefix.lean
510848524112a890e035845f644d322cef53b409a366880a8fb9222d10135929  formal/FrontierResearch/FiniteExceptions/Visits.lean
```

## Trial leaves and the whole H encoding

[C128](../../research/claims/C128.md) · [Review](../../reviews/successor-step.md) · formal commit `d0af4df46a5255b2cf8dd2751a98dd5052c0df04`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh
    python3 scripts/check.py --experiments

PASS for 35 workflow tests and E001 through E004. PASS for v4.33.1, 626 audited declarations, kernel replay and fresh replay of the root and all imports. All nine new audit entries report propext, Classical.choice and Quot.sound. The example excluding the projected step is specific to that step. The paired comparison in the review is an ordinary check.

```
e7e54351a3ef0424db918b9ca32bb6510ae7d3fd3d9ceb1b585bc1769fdc44f2  formal/FrontierResearch/SuccessorStep/Boundary.lean
cb80172f362a6eff68fec774ea8815bd0c7ea9b328ba43997740a9580d5276c7  formal/FrontierResearch/SuccessorStep/Descent.lean
b6e3953dfb229204b4ed450381fa6d241035c96471f030c4d1675e8f7531b322  formal/FrontierResearch/SuccessorStep/Fragments.lean
c26b44212b70217f8244b87aad6689c30cb842c0ec228f11dda66f8c453c605a  formal/FrontierResearch/SuccessorStep/Input.lean
a001af35014d2e6f3069c1a0c9dc09b5742c5421047c68d4428428afd55966e3  formal/FrontierResearch/SuccessorStep/Results.lean
f31a23e9a2bd719ef12df52ca41710689b4239121f64900aca9cd64ecbb28272  formal/FrontierResearch/SuccessorStep/Site.lean
abb2382b87807dbd36106b586671aaaffc5ffe65986272d135274314be1b26ee  formal/FrontierResearch/SuccessorStep/Step.lean
82d92fedaf8ef302abc046db422d00eafc3d5449858ef947dd3d6e9cbf870d46  formal/FrontierResearch/SuccessorStep/Typing.lean
5304ecaae7ac23388338e67f087d26cdbdc60f061ea67095a4e204b11ba81266  formal/FrontierResearch/SuccessorStep/Values.lean
```

## Whole selected trace families with constant outputs

[C129](../../research/claims/C129.md) · [Review](../../reviews/trace-subsets.md) · formal commit `0589028492472330a1e4b3a38107d7c8a79da38e`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh
    python3 scripts/check.py --experiments

PASS for 35 tests and E001 through E004. PASS at v4.33.1 for 636 audited declarations, kernel replay and fresh replay of the root and all imports. All ten new audit entries report propext, Classical.choice and Quot.sound. The smaller single-map example in the note is ordinary reasoning.

```
0cfc52bab5bcf22ad76153e53acbf6a094244be82bf279b819d5358f3b5e677e  formal/FrontierResearch/TraceSubsets/Deletion.lean
5149a8cde2480cb3f8102a1d39b7c68f1e6df2510afd9201961a9e986f27ec9c  formal/FrontierResearch/TraceSubsets/Dispute.lean
c57014d0c83ab7cf5cce616c2e5f7e053692977360d719257f20bc2a6fd3bf96  formal/FrontierResearch/TraceSubsets/Drive.lean
2d5c2411eb11a934e75e1ec07ea8236053583d93b3a526ac62f0fabe9e5327c2  formal/FrontierResearch/TraceSubsets/Exact.lean
1322cec064e1198f3981e7bb1580b8ac3f9ab4069d803f3659b3dcde8c5eea1c  formal/FrontierResearch/TraceSubsets/Heads.lean
dd97d288f39dba0d2bd37ca99611013f32ec5a781daf39c95b07fde987ae1543  formal/FrontierResearch/TraceSubsets/Locate.lean
9e6ffce1ca186dc0605be9d7e463dc8a80e870a66d13dd52d8822bc5090763cb  formal/FrontierResearch/TraceSubsets/Maps.lean
280b60129a6a35362d028cc3e602fb285b1ae19ab469737971097f16766292f2  formal/FrontierResearch/TraceSubsets/Menu.lean
5441f1e6f58b678f1d45e38f184d7a5ae3794948824358d61e49ad9cf62f8c3e  formal/FrontierResearch/TraceSubsets/Prefixes.lean
e6d596f6e4a228b685b82ad394059db450c62311cd83034ffbecfa0efbd9a578  formal/FrontierResearch/TraceSubsets/Reject.lean
b59f3686994f812a7941f537c5fe08cc872d906df7c319c2d6e97b1336fa4881  formal/FrontierResearch/TraceSubsets/Results.lean
f97703fdc729dff1cae97481f5bc261f2e6beb8ff70735fa084860ada7d5e8f2  formal/FrontierResearch/TraceSubsets/Sequence.lean
430663ac32447cd5cc4746d396e3aac868a26ee842c023f0894c4332d1785a35  formal/FrontierResearch/TraceSubsets/Thin.lean
5e2acca96e46e9b3deeca3672eaa00faa7aa908c00db6840c4019ae1974a7e5e  formal/FrontierResearch/TraceSubsets/Watch.lean
```

## Policy-independent child observations and joint demands

[C130](../../research/claims/C130.md) · [Review](../../reviews/child-choices.md) · formal commit `17ef598e93998d2c9dbf3c2add368ff2a9a77ab6`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS at v4.33.1 for 649 audited declarations, kernel replay and fresh replay of the root and all imports. The thirteen new declarations report propext, Classical.choice and Quot.sound. The identity split used as a boundary check in the note is an ordinary argument.

```
276f1fa52875c1fccdb6a142cfcd24e1063288eae7468d4d467bac5ffeb623b7  formal/FrontierResearch/ChildChoices/Balance.lean
d2824ede10ebf71e6c8d7da7f7e8cd71861a4113bb9296598e0923e5f3b6786f  formal/FrontierResearch/ChildChoices/Canonical.lean
31f9ca886546d71c2968443a53b5e0d3047fbf6256000a21303d5631b0055214  formal/FrontierResearch/ChildChoices/Copy.lean
ab1e59884a57b7f1eb1344e16f978edbafe71e15412850f1023652ac8b5e7973  formal/FrontierResearch/ChildChoices/Cost.lean
84299f0629730632e92659f94d35329c6d71c0d52f31ff38d6f63d7ccc8158d2  formal/FrontierResearch/ChildChoices/Cover.lean
1c0f95a93109723e049965c41bfe98b2a462d7407452cbe095b47a6802cddfd8  formal/FrontierResearch/ChildChoices/Drive.lean
88f277d1c6b34e5ffc70e86ad0de6a17b7434933332d2c5c63aecab1435fda23  formal/FrontierResearch/ChildChoices/Identity.lean
bd91321882b75b98f9b0b0f72e367e0280c24333ebf5453b15e1bb45eb4bc3d4  formal/FrontierResearch/ChildChoices/Joint.lean
14298dc2333be5109f5093a2b870195e006682f2a365f0ede8e39c7bdbd023fc  formal/FrontierResearch/ChildChoices/Maps.lean
ae3bc5e944b202e86049a0cacf362184db053a4299713cd4387f154d2a8b4aae  formal/FrontierResearch/ChildChoices/Matrix.lean
5aaec15cb704ee81aeddfc5c1f4d75fd1b73d0b3fc117224b1e823f5ba299c17  formal/FrontierResearch/ChildChoices/Menu.lean
d0d04a17f5b74fbfbb4c340bed11a50252d96fbb44338917dbd030db451b24a9  formal/FrontierResearch/ChildChoices/Reflect.lean
79b471a29dcc3e32d8d0f53f6cb925b8afa4c2fefe7d75d49e477e6c4b37f95f  formal/FrontierResearch/ChildChoices/Results.lean
7b5097133f1851c5072e790cd0675cd3baeee8f165b8f7a819f83fa55e1fdd7f  formal/FrontierResearch/ChildChoices/Selection.lean
491308d12d516ded655f0fde68b94ea2cd6f4905ad53e4b20eb9f958a9189a9e  formal/FrontierResearch/ChildChoices/Signals.lean
a0f23725208c92635b5516983e0012b6b8c324da464e4dab62ef6e7321f9c281  formal/FrontierResearch/ChildChoices/Square.lean
```

    python3 scripts/check.py --experiments

PASS for 35 tests and E001 through E004. The organizational command omits Lean, which passed separately above.

## One fixed variable occurrence for all sequences of failing sets

[C131](../../research/claims/C131.md) · [Review](../../reviews/proper-arguments.md) · formal commit `0a42439912a9b0f3c0a833dd4e23554396e3d28b`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS at v4.33.1 for 661 audited declarations, kernel replay and fresh replay of the root and all imports. The twelve new declarations report propext, Classical.choice and Quot.sound. Includes the two boundary examples and both reader controls.

```
63128ba792a892e5fbca5a2fec6b4c3598d75e8483ae865ba25561f86109ded6  formal/FrontierResearch/ProperArguments/Address.lean
ca95e7454ac43e4a4aa6981996d6968afb66de98d78bc8cc6fc3225c75cf3276  formal/FrontierResearch/ProperArguments/Boundary.lean
aea1ea2d5627ed8ea72f431d503c7271a6df62d70327f4382e1ece11caa7c5f9  formal/FrontierResearch/ProperArguments/Greatest.lean
07078b341a1a3e152d26e3e09c06c1d4f7cba84ec654e47cd29b464647f6e049  formal/FrontierResearch/ProperArguments/Locate.lean
92075e1d256bea826dbcf0bc97675a453ec311af55be67e54a970f0e2ba963a1  formal/FrontierResearch/ProperArguments/Menu.lean
604ca74d1e3c534540919ff0af9a6c31e22aec1028eb4ddbaaf1bb21ed83ce87  formal/FrontierResearch/ProperArguments/Projection.lean
55be889e293627510d6955969c8077cf5ce7777d7bc688809f7f1b9bef7487a5  formal/FrontierResearch/ProperArguments/Restriction.lean
896f6ce0fb043021fa4ab7473833cd8ebe083a529fdeab65657e8ce881ba9412  formal/FrontierResearch/ProperArguments/Results.lean
b6b9b52d602f9d4e0b7f0f35767c5a3b1a16cc403fe3a42f73fa1ec0da64fd80  formal/FrontierResearch/ProperArguments/Rows.lean
913bd83c9e67fc8aedcd404d50f85a602ecef9fdd22659d143b3f098ccbad80a  formal/FrontierResearch/ProperArguments/Spine.lean
aecfd5d8245007a674b4c8d575fd404380641cbb13f29bcdc23655c8e971ca8f  formal/FrontierResearch/ProperArguments/Stream.lean
```

    python3 scripts/check.py --experiments

PASS for 35 tests and E001 through E004. Lean was checked separately above.

## One fixed negative binder across the stream tests

[C132](../../research/claims/C132.md) · [Review](../../reviews/marker-changes.md) · formal commit `84f684d0c8dd070288a7872c024de467f641baa7`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS · Lean v4.33.1. The seven new marker declarations use propext, Classical.choice and Quot.sound. Rebuilt the prior C131 entry points. 668 declarations audited, kernel replay and fresh replay of the root and all imports passed. No new axioms. The later LocalCharges sources are outside this import closure.

Generalized C131 modules

```
3f68fa52370f624a234412a7cb470dbf90cc36ddc954da08b9a6c5494b6756c7  formal/FrontierResearch/ProperArguments/Stream.lean
494cd89fea415d8561f3342fb0cc45df2e34a370d0baa6207ccff93aef476c69  formal/FrontierResearch/ProperArguments/Projection.lean
a651ee9bbb44e1d83f982395b09d5ea68b1722b3cd812ffbd3a311619a33d1ae  formal/FrontierResearch/ProperArguments/Address.lean
4b48a0f0aa1c9bc2010c0ceaab43ded0c10ba186c7ef30c1ad445ed30f2611a1  formal/FrontierResearch/ProperArguments/Results.lean
```

New modules

```
017ef28eb5becb87c8b2728ecf70ff01b4513a14b5c8ce3667f90f3abcb0717c  formal/FrontierResearch/MarkerChanges/Background.lean
81896bc1b7360cd71c173a6fcc85b0c165440f88269c800bc106736f5ad48cd2  formal/FrontierResearch/MarkerChanges/Bag.lean
826e4339deaa8e9763a4710436f969c14eeb78fab20cb9dbfceacf30c56b743b  formal/FrontierResearch/MarkerChanges/Controls.lean
02393adb77c86e0792a377cd525f1350cc2c665897b4e942032446225a44abdb  formal/FrontierResearch/MarkerChanges/Count.lean
040a05c9e25bd8385a9cb7459b30716b525cd5aad59c0434a1618c8654d77acb  formal/FrontierResearch/MarkerChanges/Decrease.lean
c62b7ffb7f3c03f81b550317c6b77898960e70663b07bff301f5c4bb56cb10e9  formal/FrontierResearch/MarkerChanges/Forest.lean
753c75372f2b9a41989e3eaf61564fd8c5b84ba2d8674f170bc38900f7be65b8  formal/FrontierResearch/MarkerChanges/Invariant.lean
5ad85f976a1ee068537892e06646c3075d9eccc69e24235db2c60f77c6636969  formal/FrontierResearch/MarkerChanges/Members.lean
837e5eadabf05c5780577980d55f9bf2726b68742353cf14df6a3ec5311a308d  formal/FrontierResearch/MarkerChanges/Move.lean
928dc49417085273d8a0428dae96b8bfc159de099af1bc15a318da89262e210c  formal/FrontierResearch/MarkerChanges/Prices.lean
8f8bf6962219fdfa0995816f6e967651030e053c9c0fd2fbb7cf2f3f5b24ba60  formal/FrontierResearch/MarkerChanges/Results.lean
28e656983a72d4674dc556cc51fabe06c6d3a30d9c8e54d46a1b39ea498ed27a  formal/FrontierResearch/MarkerChanges/Route.lean
6da499640b0a7f8ce43fc58a693d7eb18e508779eb3feb525a67447792cae325  formal/FrontierResearch/MarkerChanges/Signals.lean
9198af1b04e27972a2b0cbefd74f1d4d2149bbd68a8ea0118800581130f7227c  formal/FrontierResearch/MarkerChanges/Single.lean
79929b529d42c925e01664945077615c974e43eb68627c8a0d3504b68d04ccbc  formal/FrontierResearch/MarkerChanges/Slot.lean
53f47d670c53a5e3c79c23b3febef3c5540cbe088e9fdb7418e1cd40737789a3  formal/FrontierResearch/MarkerChanges/Streams.lean
fa72d0b8e3a16e66a8ad2f8778978a77a58ea041a09d1c6eebdca7c09785d0ff  formal/FrontierResearch/MarkerChanges/Supply.lean
0f54a212980d0f11163b57ad1ea40eb9fec0e45e44d9d150e92f6e9e91953331  formal/FrontierResearch/MarkerChanges/Switch.lean
cc3d7bed7a337993b2c7e7162266afe125d9cb55785de9d0a0a1bf15f8d03137  formal/FrontierResearch/MarkerChanges/Target.lean
7fb5e25e1ce614182e0f19bc3fadea88c4743624fbc6c38d44c90b11df81cc41  formal/FrontierResearch/MarkerChanges/Terms.lean
a5276bf4c5810d00e2b5c5fb68b6f4f2d0d86674df22c381f8990e3bc7b0a253  formal/FrontierResearch/MarkerChanges/Transfer.lean
a4d6f7af9eeebf7cf1514537876898e99b64b87dd097a5d72aa948bdb00035fb  formal/FrontierResearch/MarkerChanges/Visible.lean
86cefdd5799a21811b7e6db726bf92f06ab912fb4d248063f4535ddc7289dddc  formal/FrontierResearch/MarkerChanges/Walk.lean
```

    python3 scripts/check.py --experiments

PASS · 35 tests, registry and index, E001–E004. The experiment gate is separate from the proof check.

## A separate charge on the same negative binder

[C133](../../research/claims/C133.md) · [Review](../../reviews/local-charges.md) · formal commit `cd16c726747403aa43720276720ece52092aeaaf`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS · Lean v4.33.1. Six new public declarations, each using propext, Classical.choice and Quot.sound. 674 audited declarations, kernel replay and fresh replay of the root and all imports passed. Later KeyChanges sources are outside this import closure.

```
5d3488700611a976d617f05e232d183acf0edd5dd30970c7510220748a87dffd  formal/FrontierResearch/LocalCharges/Balance.lean
e18e6f698b681cb602fb984d4897d290ac54d06aba297e18bf3422425abfffa0  formal/FrontierResearch/LocalCharges/Clean.lean
8b4852d7ad671f340d7b30ff7e6ce128b298d3d05a92c3cad29614cdf219e494  formal/FrontierResearch/LocalCharges/Common.lean
362b34333e29b764c595e8a08236562d272e16bee00a249cc70eee4c7ce53b1a  formal/FrontierResearch/LocalCharges/Controls.lean
b297188d10532b3210248e23cf58060663b2d98f1b7f4798d93dfce43c450038  formal/FrontierResearch/LocalCharges/Diagonal.lean
cdc2701502d135327971241c8dbebeff5ff358376a78f983eb73d12604068e53  formal/FrontierResearch/LocalCharges/Family.lean
66396fb5142213261f817c99db21ef9e8acb6841ace60c2a6d4340dfcd73a0aa  formal/FrontierResearch/LocalCharges/Fresh.lean
3e0782a2e391436b5a77024b61a5fde52a375a8d55a9c2830e641ad9932f9973  formal/FrontierResearch/LocalCharges/Offers.lean
d4a8f7cf2104860dd4ff35c3ee49bc5e6e6b59cf8981e384c919ca5fae557c19  formal/FrontierResearch/LocalCharges/Pair.lean
ed014ee0ae352dc5867a169aaf33269ad7feecb67ea2938f2e19ceed004b7123  formal/FrontierResearch/LocalCharges/Results.lean
25bd5051e50ef57f948a5150eb09b07271cf2c4397c886b0402be0f026a9a3f1  formal/FrontierResearch/LocalCharges/RowKey.lean
1036e55533e5036380f20bede996690b78d1a160fce9582c878d611ef33b858a  formal/FrontierResearch/LocalCharges/Same.lean
d5a52f918529ab35c6e57c55d64131465127ddc59af0b1d350edaa14cbe96a68  formal/FrontierResearch/LocalCharges/Shift.lean
12f1d71961ac5221a9a076e241e4a56b031d83e39ee6531cdbef4cec7f0b2616  formal/FrontierResearch/LocalCharges/ShiftAt.lean
336634c7f384b7a6f2de8e119bb5eaf7eaf2d1964a6858e796ae1c261de313d0  formal/FrontierResearch/LocalCharges/Source.lean
00f75304cae56cb58c2687de003d7f1248772073b5dba562f247fa2b1fddca2d  formal/FrontierResearch/LocalCharges/Witness.lean
```

    python3 scripts/check.py --experiments

PASS · 35 tests, registry and index, E001–E004. Separate from the proof check.

## One charged terminal for all rows and inclusion under fixed tests

[C134](../../research/claims/C134.md) · [Review](../../reviews/key-changes.md) · formal commit `113db3f723415cce0daa4ae16ec61a0231016bde`. Same pinned distribution and one thread.

    (cd formal && lake build +FrontierResearch)
    (cd formal && lake env lean -j1 AxiomAudit.lean)
    ./formal/check.sh

PASS with Lean 4.33.1. Kernel replay with 682 audited declarations and fresh replay of the root and all imports passed. The eight new public declarations beginning with key_ use propext, Classical.choice and Quot.sound. Later KeyBinding work is outside this import closure.

```
a165a00fdfa5a766239e8b63f1bf2741a43e236a51eaf74b3123a72c1f057f55  formal/FrontierResearch/KeyChanges/Agreement.lean
b6800513d0c8bc5520f84be87301671f97433ea7dd6183c1284893f193488a28  formal/FrontierResearch/KeyChanges/Choice.lean
2e592144b209a88671628aded9778ca845d7d4ed08736b941a58f3da84c222c4  formal/FrontierResearch/KeyChanges/Connect.lean
5bc991f1133d134655b687621359aa3022227e3d469922866c6ee16db3a4e9a8  formal/FrontierResearch/KeyChanges/Construct.lean
2bdf522cdf8113362e5eba9bedd813bbecfb8a754c5347a0e736b43995cfff8f  formal/FrontierResearch/KeyChanges/Controls.lean
d94070fbc62f9acf5410c0f79b973e96ae4653c9d3b6001019cd869d897f19c0  formal/FrontierResearch/KeyChanges/Copy.lean
b1ce58850c192b1404e4f8112d7c9adbadce40b1268d0e7bc6686bd435cde410  formal/FrontierResearch/KeyChanges/Data.lean
0f50ad567735ab4f57da36f0dd7b9d9698868117d8366c3dfbaea8479cd2ea2e  formal/FrontierResearch/KeyChanges/Forced.lean
824bd472b1680a3aea6932333af7a25384b9d8a2b64b18a38be92aeea3a292cd  formal/FrontierResearch/KeyChanges/Greatest.lean
49adc00027b1e310222ba97d0a4719f870d0ac36dea1b0ef1d4d0ed3f7b990fd  formal/FrontierResearch/KeyChanges/Outer.lean
14025c9be608f9a77d10a7da540d3dbeb4ee6f47462b5a5c7a80701e3b2ca803  formal/FrontierResearch/KeyChanges/Policy.lean
207b5c5bb1e7eeebf2c2a2cdd761ddf04846c6e684e6e73f7edc6e1a382887bd  formal/FrontierResearch/KeyChanges/Project.lean
f3681c39c9b950cbc1a5a74e5fd30645e0acd76006ec14d2d80b90bfc94226f0  formal/FrontierResearch/KeyChanges/Read.lean
2fcf5d6e9c696df4109feac1547aa0d439e4b34e166e3dcc71fe3ad5605a24ac  formal/FrontierResearch/KeyChanges/Recolor.lean
38369d7f8f93ece533788af29fdfdc26e55f43616ce0869120e8577c2b1e85c4  formal/FrontierResearch/KeyChanges/Request.lean
d9daecc7862d36093cfc5089007f62b0abb83c63e64f7e689a35f6d613dc4671  formal/FrontierResearch/KeyChanges/Results.lean
b90421a922b07f627d76589befe58444cb2b2f58542b0cea87e6984b8e44eae9  formal/FrontierResearch/KeyChanges/Route.lean
c192d5d102cb08f00045e1eda4c9a6ca59bf85ab8c622471ef7c5c918ef1fb6a  formal/FrontierResearch/KeyChanges/Rows.lean
f580d753d2ab8fa1635b11a1e32c007a6504b52ede1fe3e59868b9a2c1007578  formal/FrontierResearch/KeyChanges/Signal.lean
9e7213853ba7d6a08e1301a041f87a3b083b9a5b03267561a2165b65b6ab7f19  formal/FrontierResearch/KeyChanges/Source.lean
cf5977b394772232cc96eb7ec240d90d3e58e8b1d13a81c36f8768801ad0d878  formal/FrontierResearch/KeyChanges/Stable.lean
addd71520c06abf9296cdc383048f030bb2009abaf6a7221189d7cd4b801d235  formal/FrontierResearch/KeyChanges/Streams.lean
64285d038cc230e0342132a2c79684938a908d199132067c0b259bbb826c5d0f  formal/FrontierResearch/KeyChanges/Walk.lean
```

    python3 scripts/check.py --experiments

PASS on the local C134 records, 35 tests and E001–E004. No bounded run establishes the theorem.
