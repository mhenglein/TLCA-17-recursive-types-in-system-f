# The child can be fixed to bottom

14 December 2026 · 17-AV · [Issue 85](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/85) · [Base ad4e8d5](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ad4e8d5c0c46bb0f1402d7db80f3dbd183139e73)

**Theorem.** Fix P X = ∀Z.Z→X, the [constructor Cₘ](reply-functions.md#statement) and **any** typed reply m:H D in its [context ΓD](cofinal.md#the-exact-setting). Suppose a closed typed R satisfies the open equation

    R[Y] s (Cₘ p) =βη s[N] id (R[Y] s) p.

Then the [previous condition](paired-probes.md) holds with **n = ⊥ as a whole graph value**. More precisely, in the original lower interpretation,

    ∃ descriptions and tags for A,B and passing k,l,g,f,h,p with p = ⊥,
      ∀ descriptions T, positive tags j+1 and closed W passing H at ⟦T⟧,
        ∃ a passing extension by Z,n,z,a,b,l' with
          D described by T and tagged j+1,
          n = ⊥ and m = W.

Descriptions are finite type expressions with all free indices interpreted at the accessible trees. The original predicate for each description is unchanged. W can be bottom and need pass only at this particular T. Closed means closed under graph entailment. Neither W nor the other values need be denotations of terms. See [the statement and projection to the earlier result](../formal/FrontierResearch/BottomChild/Forced.lean).

This is a necessary condition for a single constructor family. It does not classify every constructor at N or decide TLCA #17.

**Consequence.** If each free h in m lies inside a term argument to an application headed by p or n, no such R exists. Any sequence of term and type applications from either head is allowed, including instantiation at a newly bound type. It suffices that m convert to a typed reply satisfying this condition.

## Proof

### One value with two typings

The lower graph interpretation ⟦U⟧π assigns predicates to type variables by π. Write δ for another assignment of the same kind. Modify only the upper membership test. At an arrow U→V require, for the **same** closed lower argument x,

    x ∈ ⟦U⟧π  and  x ∈ ⟦U⟧δ.

For every such x and every closed upper argument y passing U, the result on x,y must pass V. Each lower typing uses its own ordinary arrow clause throughout. We never take the intersection of the variable predicates before interpreting U. At a universal type, extend π by the predicate of a named description as before, δ by a further predicate and the upper assignment by an upper predicate. Quantify over all choices permitted below. All predicates contain bottom. The graph still receives only the lower tag and structural code at a type application.

[Substitution](../formal/FrontierResearch/BottomChild/Two.lean) acts on all three assignments. Write σ for the upper assignment and U⁺ for the predicate of upper values passing U at σ,π,δ. To interpret V with U substituted for its free index i, interpret V after inserting

    U⁺ into σ,   ⟦U⟧π into π,   ⟦U⟧δ into δ

at index i in each case. For a variable below i the assignments are unchanged. At i this is the definition of U⁺. Above i the insertion cancels the index decrement. At an arrow use lower substitution in each lower premise and induction on the two upper types. At a universal the set of permitted choices depends only on the fixed policy. For each such choice the new binder goes at zero, and insertion moves to i+1 with U lifted. Weakening gives exactly the same three inserted predicates, since the lifted U skips the new binder. This proves the formula without invoking any closure assumption on actual instances.

For [typing](../formal/FrontierResearch/BottomChild/Typing.lean) keep both lower typings of the same environment. At abstraction extend both by x. At application use ordinary lower typing twice on the same argument. At type abstraction extend all three assignments. For type application, if the operand is a variable, its structural code, lower tag and three predicates form a permitted choice from the environment. Otherwise, use its closed structural instance, tag zero and the three predicates in the formula. The first lower predicate has a name by the [description lemma](../formal/FrontierResearch/Layered/Policy.lean). The second needs no name. The policy check below proves this choice permitted once v passes. Graph evaluation has not changed, so the [βη soundness theorem](../formal/FrontierResearch/Layered/Sound.lean) is unchanged too.

### A permitted choice at the iterator

Keep [the records, markers and probes](paired-probes.md#record-the-two-replies). Let v be the upper output of Cₘ on two bottom inputs. The [policy](../formal/FrontierResearch/BottomChild/Policy.lean) has two restrictions.

1. At a positive lower tag use a structural marker for the named description T. Both lower predicates must equal ⟦T⟧. The upper predicate contains all records R₀(w,x) with w ≠ x.
2. At structural N either both lower predicates equal ⟦N⟧ and the upper one contains v, or the upper one contains some trial probe.

A probe fails upper N by its own marker with lower W and upper bottom. The **same W** passes both lower tests there. The output R₀(W,W) fails Apart even if W is bottom. Once v passes upper N, all actual instances are permitted. A variable reuses its choices. A compound receives tag zero and its two ordinary interpretations. If its structural type is N, rigidity makes it N itself. Since N is closed, both interpretations are ⟦N⟧. The upper test on N is likewise independent of the assignments. This verifies the first alternative.

Suppose the theorem fails. We prove that v passes without using upper typing of the constructor under this policy. Follow the [constructor applications](../formal/FrontierResearch/BottomChild/Admission.lean). The reader field returns bottom. On reaching k[N], keep the first of the two lower typings of the earlier inputs. This gives exactly the original six passing inputs with p = ⊥. Pick a trial T,j,W for which no extension as above exists. Select a marker for T different from the structural type of A, and let X be its probe.

Use the instance of the already passing upper k with code N, tag zero, lower predicates ⟦N⟧ and {⊥}, and upper predicate {⊥,X}. This replaces the earlier single choice ⟦∀X.X⟧ used in [the silence argument](paired-probes.md#make-the-child-return-bottom-at-every-legal-tag). Here Rule 2 permits {⊥} as the second lower predicate because the upper predicate contains X. That alternative imposes no restriction on either lower predicate. The actual lower view passes from ⟦N⟧ to the first B predicate by ordinary typing. Ordinary typing also gives the view from ⟦N⟧ to the second B predicate. Only its value on bottom is needed for this second check, since the selected domain is {⊥}. Both bottom inputs pass the required reader tests. Choosing this instance changes no graph argument.

The [upper view](../formal/FrontierResearch/BottomChild/View.lean) now receives one lower child in both predicates. Because the second predicate is {⊥} and the argument is shared, n = ⊥ as a graph. The upper child is bottom or X. Its direct call at A misses the chosen marker. On the indirect path, an exceptional hit fixes the positive tag and the description T. Forget the second typing. For the old lower tag and value stacks ζ,s, the new stacks put the tags of D,Z above ζ and l',b,a,z,n above s. Thus ζ'(i+2) = ζ(i) and s'(i+5) = s(i) for every i, including the unused tail. The first lower assignment extends the old B,A predicates by those of Z and D in that order. Its typing judgments and graph value of m use no second assignment. This is exactly the extension quantified over by the missing trial, with n at slot 4 equal to bottom. Hence m ≠ W there. Rule 1 accepts the record. Every miss gives bottom. This proves upper passage of v and completes the permission check.

### The open equation

Apply the [step test](paired-probes.md#test-the-recursive-call) at a different structural type with tag zero. Exclude just one value from the upper answer predicate, namely `record(code(N), upper identity, actual recursive call, ⊥)`. The predicate contains bottom because the record has a nonempty first field. The open equation says the call on the lower and upper constructor outputs gives that record.

If passing step arguments produced the record, projection would give the stated code and both maps. Lower bottom passes both selected predicates. Hence the upper identity forces the upper domain into upper N on closed values. This excludes every probe. Only the first alternative of Rule 2 remains. It forces **both lower predicates to be ⟦N⟧** and requires upper membership of v. The lower constructor value passes both. Applying the supplied recursive map to those constructor values would therefore pass the answer test, contradicting the equation. So the step passes. Upper typing of R on that step and those same constructor values gives the same contradiction. This [proves necessity](../formal/FrontierResearch/BottomChild/Criterion.lean).

For the [exclusion](../formal/FrontierResearch/BottomChild/Guard.lean), choose the [handler F](reply-finite.md#one-handler-for-every-finite-set) at D = A→trees and tag 1. Because p and n are bottom, their applications remain bottom even when a locally bound type variable is tested on an arbitrary closed graph. Induction over the guarded representative shows that replacing h by bottom leaves its value unchanged. Soundness transfers the comparison to m. The [fresh-tag test](cofinal.md#one-predicate-restriction) then forbids equality to F.

## Why silence was insufficient

Here is a [typed example](../formal/FrontierResearch/BottomChild/Local.lean) where deleting h can change the reply with the old silent n. Put E = ∀J.J→J, write I for its identity inhabitant, and set

    G[J] x = n[J] (λr:Q J. r[H A] (λ_.x) (λ_.h) (λ_ _.h))
    u(q)   = q[D] id id l'
    m(q)   = q[E] (λ_.u(q)) (λ_.G) (λ_ _.I).

G has type E. The new condition covers both uses of h. The constructor still recovers its input and iterates on open terms.

Use the tree predicate for A,B,Z,D. Give D tag 1 and the others tag zero. Set all term slots except n,h to bottom. For h take the [nonbottom reader](../formal/FrontierResearch/Layered/Lower.lean) and then bottom. Both pass. Let t be the point generated by the ground token. Define two closed graph operations on a tag and three arguments by

    inner[i] f g l = g ⊥
    outer[i] f g l = (g ⊥) t ⊥.

Let n at an argument containing ground return the operation taking a handler to its value on inner, and otherwise return bottom. This uses a single positive token test. No legal lower tag contains ground. Hence n passes N and is silent at every legal tag. But m(outer) gives G[t] ⊥, so the child applies its handler to inner. That selects the second map and returns h itself. The outputs differ. The observations are on closed graph inputs. They need no typing premise because the proposed replacement asserted equality of whole graph values.

The [calculation](../formal/FrontierResearch/BottomChild/Control.lean) also rules out every typed convertible representative satisfying the earlier syntactic restriction. Such a representative would be unchanged by the replacement in these two passing environments. This separates the syntactic conditions only. The example is also a [direct package call](reply-growth.md) covered by an independent exclusion.

**Limit.** This argument does not force h to be bottom. An unrestricted use of h might still allow the required copies. Other constructors, carriers and the [original problem](../research/problem.md) remain open.
