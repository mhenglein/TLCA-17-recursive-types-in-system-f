# Checks for issue 62

Base d5d403ae31ad5a7fe936cd0d9ef0944f9ee84022. Proof revision
4874bcf0371d6bb4d4f919527df1a1c7fab6465b pins all source files.
macOS arm64, Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6).
On a clean committed tree from the repository root, choose an unused
external output path. The last file is supplied in the evidence commit.

```sh
python3.12 scripts/reproduce.py --output /tmp/fs62-312-4874bcf
cd formal
lake build FrontierResearch.FiniteSpecialisation.Count
lake build FrontierResearch.FiniteSpecialisation.Separation
lake env leanchecker --fresh FrontierResearch.FiniteSpecialisation.Reader
lake env leanchecker --fresh FrontierResearch.FiniteSpecialisation.Count
lake env leanchecker --fresh FrontierResearch.FiniteSpecialisation.Separation
lake env lean ../results/finite-specialisation/Audit.lean
```

Fresh clone PASS with Python 3.12.5 including infrastructure and E001,
E002, E003. Default Python 3.9.6 failed the version precondition.
The registered experiments are regression controls. They do not test
these witnesses. The new modules are checked separately. No shared
imports, audit inventory or registry updates. Full aggregate NOT RUN.

Scoped builds PASS. Exact axiom output PASS. All six use propext,
all except recovery use Quot.sound, and only noSchedule, noPair,
obstruction and noRecursor also use Classical.choice. No custom axioms.
The conversion checker uses weak depth 64 and recursive depth 24.
Exhaustion returns a reflexive proof, so success still requires the
actual target by definitional equality. No random inputs or search.

Check.lean uses the two checker blocks of the local #55 Case.lean
(snapshot SHA256 6e435659a27f1dbbe5e604e866bdd4eb9e635411cbfb14fc06446b5c98864148).
Its only import is the base SystemF module. No sibling checkout needed.
The first typing run caught two incorrect type indices in up. Under
the outer package A is index 1+j, and inside the new package B is
index 1+2*j. Conversion alone would not have caught these annotations.

Fresh kernel replay PASS for Reader, Count and Separation (each exit 0).

## Joint constructor and relative step

On branch base 202f630ccd23d90bad70c5cc34a4f724388ec625, the joint
constructor and descent are pinned by 1a6ffa9a2140003fddf0d4f343b21278bdfa98a2.
The relative equation and clarified ordinary proof are pinned by
fdc5f04f7d7759cbbb23e9d674d7d205c4ed6c19. Both clean reproductions PASS
with Python 3.12.5 and the same three registered regressions. Scoped
Lean builds and exact audit PASS on the same toolchain. From formal run

```sh
lake build FrontierResearch.FiniteSpecialisation.Descent
lake build FrontierResearch.FiniteSpecialisation.Relative
lake env lean ../results/finite-specialisation/JointAudit.lean
lake env leanchecker --fresh FrontierResearch.FiniteSpecialisation.Descent
lake env leanchecker --fresh FrontierResearch.FiniteSpecialisation.Relative
```

All ten printed theorems use propext. Joint.unsafeCarrier, Joint.split,
Joint.iterateLaw and Relative.equation use only that axiom. The other
six also use Quot.sound. Only Joint.noPrefix adds Classical.choice.
Depth for recursive normalization is 32 in Joint and 24 in Relative.
Weak depth stays 64. These depths bound proof search only. The model
descent has no fuel bound. No shared audit or aggregate changes.

Fresh replay of Descent and Relative completed without diagnostics.

## Target carrier

Base 6a2ee43508b8efb9034c9812212174e270dfe8fb. Source revision
a68bc5d097479dcd749002a0ca5370b3f8e9727c. Python 3.12 clean reproduction
PASS using scripts/reproduce.py with output /tmp/fs62-target-a68bc5d.
From formal on the pinned Lean toolchain run

```sh
lake build FrontierResearch.FiniteSpecialisation.AtTarget
lake env lean ../results/finite-specialisation/TargetAudit.lean
lake env leanchecker --fresh FrontierResearch.FiniteSpecialisation.AtTarget
```

Scoped build and exact audit PASS. Each of rt, ct, law, exclude and
readers reports precisely propext, Classical.choice and Quot.sound.
The proof uses explicit conversions with no search fuel. The full
shared aggregate was not run.

Fresh kernel replay of AtTarget PASS (exit 0).
