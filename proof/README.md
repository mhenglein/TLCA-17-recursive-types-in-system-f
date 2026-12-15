# Word transfer in System F

The files in this directory are a standalone Lean proof for [TLCA 17](https://tlca.di.unito.it/opltlca/problem17.pdf). For one permitted positive body, a definition of the recursor would recover a free input of type `Z(S) = ∀A.(S→A)→A` through the type `S`. Every finite System F type fails this test.

Copy this directory alone to a machine with Python 3.12 and [Lean 4.33.1](lean-toolchain) including `leanchecker`. Run

```sh
python3.12 -B verify.py
```

No Lake project, Git checkout, Mathlib or network access is needed with that toolchain installed. Compilation uses one thread and treats warnings as errors. The checker writes all outputs to a new temporary directory, compares [40 module hashes](sources.sha256) and [85 exact axiom lists](axioms.txt), and runs `leanchecker --fresh -v Audit`. Inspect the printed hypotheses in `Audit.log`. A check with `--hashes` alone skips Lean.

For the four earlier H, F, N and D tests, run `python3.12 -B verify.py --guide`. This includes the core plus [Subformula](guide/Subformula.lean) and [GuideAudit](guide/GuideAudit.lean). The [two extra hashes](guide/sources.sha256) and [14 additional axiom lists](guide/axioms.txt) are separate. A single fresh replay from GuideAudit covers both sets. The supplementary result concerns closed maps and closed types with a free input.

## Read the statement first

* [Printed.lean](Printed.lean#L9-L27) spells out `TLCA17.transfer` and `TLCA17.noMendler`. In the second statement, `var 0` is the free constructor input and `var 1` the step. The fresh result type independently has type index zero. The recursor and constructor precede these three variables. [RuleTyping.lean](RuleTyping.lean#L20-L46) checks both endpoints.
* [SystemF.lean](SystemF.lean) defines the explicit calculus. The map typings are separate from the raw conversion relation. It permits both term and type β and η, and has no rule for observational or parametric equality.
* [OpenTarget.lean](OpenTarget.lean) tests a necessary consequence of a compositional definition that preserves System F. It even permits different finite common contexts and operators for each positive body. [Target.lean](Target.lean) checks occurrence polarity and gives the closed specialization. No embedded syntax of recursive types or assumption about nested fixed points is needed to exclude this one instance.
* [Example.direction](Printed.lean#L101-L115) checks both directions at the inhabited types I and Z(I). [Boundary](Boundary.lean), [TwoDemands](TwoDemands.lean) and [Compounds](Compounds.lean) check open equations, copying and private polymorphic inputs.

## Follow the proof

| Step | Declarations and inputs |
| --- | --- |
| Constructor and step | [Foundation](Foundation.lean), [Source](Source.lean), [Flexible](Flexible.lean) |
| Observe the reference and record the actual stack | [Observation.fromRaw](Observation.lean#L893), [Traversal.record](Traversal.lean#L391), [AllPasses.fromRecorded](AllPasses.lean#L85) |
| Preserve choices under copying | [Numbered](Numbered.lean), [Forest](Forest.lean), [Ages](Ages.lean) |
| Prove the two parity statements | [Sides](Sides.lean), [Shadow.suffix](Shadow.lean#L486), [Odd.fromEquation](Odd.lean#L185) |
| Transfer witnessed path lengths | [Components](Components.lean), [Projection.projectLength](Projection.lean#L218), [Node.lengthAt](Node.lean#L206) |
| Preserve nesting or obtain a strict increase | [Region](Region.lean), [Paint](Paint.lean), [Descent.transferWord](Descent.lean#L82) |
| Compare greatest words and discharge extra parameters | [Written.maximum and grow](Written.lean#L149-L169), [Descent](Descent.lean#L106-L135), [Parameter](Parameter.lean), [Ambient](Ambient.lean#L69) |

In this table, the first part of a link names the source file. Use the fully qualified names in [Audit](Audit.lean). The main declarations depend exactly on `propext`, `Classical.choice` and `Quot.sound`. The kernel replay checks the formal statements. The link to the [source convention](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/main/sources/word-transfer.md) is a separate mathematical judgment. [Development and reviews](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117).
