# One choice before every handler

14 December 2026 · 17-AV · [Issue 84](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/84) · [Lean statement](../formal/FrontierResearch/PairedProbes/Forced.lean)

**Theorem.** For the [fixed constructor Cₘ](reply-functions.md#statement), suppose the typed closed R satisfies the full open recursion equation

    R[Y] s (Cₘ p) =βη s[N] id (R[Y] s) p.

Then **one choice of the six earlier inputs must cover every lower handler**. In detail, take the [lower graph interpretation](layered.md#interpretation) with descriptions T denoting predicates ⟦T⟧ over accessible trees. The order is

    ∃ descriptions and lower tags for A,B and passing k,l,g,f,h,p with p = ⊥,
      ∀ descriptions T, positive tags j+1 and closed W passing H at ⟦T⟧,
        ∃ a passing extension by Z,n,z,a,b,l' with
          D described by T and tagged j+1,
          n[i] = ⊥ for every legal lower tag i,
          m = W as whole graph values.

Only the later extension can depend on T,j,W. The index j starts at zero. Legal lower tags include zero. A description is a finite type expression with arbitrary free indices. The lower interpretation assigns the tree predicate to each free index. Only the structural type used for the upper test must be closed. W may be bottom. It need only pass at this T. A graph value is closed if it is closed under token entailment. It need not come from a term.

Here P X = ∀Z.Z→X, K X = ∀Y.(Y→X)→P Y→X, L X = P X→(K X→X)→X, Q X = ∀J.(J→X)→(X→J)→L J→X, H X = Q X→X and N = ∀A.H A→A. The reply m:H D is in [ΓD](cofinal.md#the-exact-setting). The [previous condition](fixed-prefix.md) fixed a sample W first and used only tag 1 and a restricted family of descriptions. Its quantifiers cannot simply be exchanged.

## Proof

### Record the two replies

An upper application takes a lower argument and then an upper argument. The upper test for a universal type ranges over permitted choices of a closed structural type, a lower tag, a lower description and an upper predicate. As in [the two-level interpretation](layered.md#the-upper-test), each upper predicate contains bottom. Compound type instances use lower tag zero. The structural code is a separate argument.

Write R₀(W,x) for the four-field record of code(N), W, x and ⊥. [Projection](../formal/FrontierResearch/ExactStep/Record.lean) recovers the fields. The code ensures even R₀(⊥,⊥) differs from ⊥. The predicate Apart consists of values different from every R₀(y,y). Thus it contains bottom and accepts R₀(W,x) exactly when x ≠ W. The graph operation only builds a record. The equality test occurs solely in the mathematical predicate.

A trial consists of T,j,W as in the theorem. Give it a second index e and the closed arrow type

    mark(T,e) = stamp(T → var e).

For precision, Sᵢ is ∀X.X→⋯→X with i arguments. Encode syntax recursively by

    E(var i) = Sᵢ
    E(U → V) = (S₀ → E(U)) → E(V)
    E(∀U)    = S₀ → E(U)
    stamp(U) = S₀ → E(U).

The index e is data in this code. No variable remains free in the stamp. Its outer arrow distinguishes it from N. The three code forms are disjoint by their outer symbol and, for arrows, the domain's outer symbol. The number of arrows in Sᵢ recovers i. By induction the [stamp](../formal/FrontierResearch/Layered/Probe.lean) is injective on its entire syntactic argument. Thus the marks for e = 0,1 differ and both determine T. The probe X checks for the positive tag j+1 and the structural code of mark(T,e). It tests one token in each. On a hit its next application to lower x and upper y returns R₀(W,x), independently of y. On a miss it yields bottom. This operation uses finite evidence at each token and gives a closed graph value for every closed W. See [Record](../formal/FrontierResearch/PairedProbes/Record.lean).

### Use a single policy

Fix v, the actual upper output of Cₘ on the two bottom inputs. Graph evaluation uses no predicate or membership test. Thus v is fixed before choosing a policy. Impose the following [rules](../formal/FrontierResearch/PairedProbes/Policy.lean) on all type choices at once.

1. At **any positive lower tag**, the structural type must be mark(T,e) for some e with T the chosen lower description. The upper predicate must contain every R₀(w,x) with w ≠ x.
2. At structural type N, either the lower predicate equals ⟦N⟧ and the upper one contains v, or the upper one contains some trial probe.

The two restrictions are disjoint since N starts with a universal. Every trial probe fails the upper N test. Instantiate it at its own mark, positive tag and T, with Apart as the upper predicate. Supply lower W and upper bottom as handlers. Both pass, and the probe returns the excluded R₀(W,W). In particular any upper predicate admitted at N and contained in the upper N test on closed values must take the first alternative.

Once v passes the upper N test, the policy is ready for arbitrary type substitution. A variable reuses its permitted choice. A compound type has tag zero. If its closed structural type is N, [rigidity](../formal/FrontierResearch/FiniteSpecialisation/Descent.lean) forces that compound to be N itself. Its lower interpretation is then ⟦N⟧, and the upper one contains v. This verifies the first alternative without assuming readiness when proving that v passes.

### Make the child return bottom at every legal tag

Suppose the asserted order of choices fails. At every passing earlier choice with p = ⊥ some trial has no extension of the stated kind. We show directly that v passes.

Follow the [actual constructor](reply-functions.md#statement) through the outer handler, package and iterator field. Its reader field returns bottom. At k[N] the earlier lower inputs k,l,g,f,h,p and type choices for A,B have arrived. Choose a missing trial. Of its two marks choose one unequal to the structural type at A. Use this probe X in the **second** alternative at N. Choose the upper predicate {⊥,X} and lower description ∀X.X.

Membership in ⟦∀X.X⟧ means that for each legal tag i and every predicate S containing bottom, n[i] belongs to S. Set S = {⊥} at each i. Thus n[i] = ⊥, and applying it to any handler still gives bottom. This proves that n passes N. Hence the actual lower view, already typed from N to B, also works on these children. Both bottom inputs pass at the new reader type. There is no need for the lower predicate to equal ⟦N⟧ in the probe alternative, since this alternative already prevents containment in upper N.

The [upper view](../formal/FrontierResearch/PairedProbes/View.lean) receives upper child ⊥ or X. Its direct call at A returns bottom because the mark differs. The indirect call through the request introduces Z,z and then D,a,b,l'. At a miss it gives bottom. On a hit the tag is j+1 and injectivity gives description T. Write ζ,s for the earlier stacks of tags and values. Adding D,Z above ζ and l',b,a,z,n above s gives ζ'(i+2) = ζ(i) and s'(i+5) = s(i) for every i. This includes the unused tail. Thus the lower reply differs from W. The output record passes by rule 1. The remaining applications use the arrow clauses on the actual lower and upper arguments.

The [application at k](../formal/FrontierResearch/PairedProbes/Admission.lean) uses just one instance of a universal hypothesis already given. For each permitted choice, if the view and input pass, the **same** graph application at code(N) and tag zero passes B. No graph program computes the choice of trial. Neither the policy nor the arguments change. This proves that v passes.

### Test the recursive call

Here is the [open-step criterion](layered.md#use-the-open-equation) in this case. Choose a closed answer type different from N at tag zero. Give s the bottom lower value and the upper operation that records its structural code and its three upper arguments. Set both values of p to bottom. Let c be the lower output of Cₘ and let U be the upper value of R[Y] s on these choices. With I the upper identity, soundness of the open equation gives

    U applied to lower c and upper v = record(code(N), I, U, ⊥).

At the answer type take the upper predicate excluding just this record. It contains bottom because of the first field. Rule 1 does not apply at zero and rule 2 does not apply at the answer type.

To check the upper step, suppose passing arguments produced the excluded record. Projection forces the structural type N, the map I and the very same U. Apply I to lower bottom and each closed member y of the selected upper domain. The result is y, so this domain is contained in upper N on closed values. Every probe is closed and fails there. Rule 2 therefore gives the lower predicate ⟦N⟧ and an upper domain containing v. By lower typing c belongs to ⟦N⟧. Since the supplied recursive map U passes, its result on c and v must belong to the answer predicate. This contradicts the displayed equality, proving that the step passes.

Finally apply upper typing to R itself with this step and the passing constructor values c,v. The result must again belong to the answer predicate, contradicting the same equality. Classical negation gives the theorem.

## A new exclusion

Suppose each free occurrence of h in m lies in a term argument to a sequence of applications and type instantiations starting at either

* p, or
* n[U], where U is compound or a type variable already free in ΓD.

Then **no full R exists**. The same holds up to conversion to such a typed reply. Both kinds of calls have bottom graph value in the required extension. Replacing h by bottom leaves the whole reply unchanged. This follows by induction on the term, shifting indices for term binders and counting local type binders separately. Take the [tree handler F](reply-finite.md#one-handler-for-every-finite-set) at D = A→trees, tag 1. The [fresh-tag argument](cofinal.md) forbids copying it after this replacement. See [Guard](../formal/FrontierResearch/PairedProbes/Guard.lean).

Why exclude a newly bound variable U from the second clause? A whole type abstraction can be tested on arbitrary closed graph inputs. The point generated by the arrow token requiring ground and returning ground sends every legal tag to bottom. No legal tag contains ground. Yet on the point generated by ground it gives a nonbottom result. Thus silence on tags does not mean that n is the bottom graph.

## One reply with two different behaviours

Put V equal to the [pointwise reply](reply-finite.md#the-limit-and-the-combined-argument) and U(q) = q[D] id id l'. Consider

    m = n[H D] (λr:Q(H D). r[H D] id (λ_.U) (λ_ _.V)).

The [typed example](../formal/FrontierResearch/PairedProbes/Choice.lean) retains recovery and iteration on open inputs. For a non-silent lower child, let n at every type apply its handler to a package. On inputs f,g,l that package computes y = f(l ⊥ ⊥) and returns either y or f(g(y)), according to a fixed choice. Both packages pass by the arrow clauses, so each child passes N. The two children make m equal to V and U respectively.

1. At A = S = trees take the pointwise copying environment with p = ⊥ and replace only n by the first child. V does not use n. It still copies F. This rules out both the earlier transfer certificate and every typed representative whose uses of h are confined to arguments to p.
2. With the second child, set every other term value to bottom and tag D by 1. Take A,B,Z described by the tree variable and tagged zero. For every S with D = S→trees the same earlier inputs give U(q) = q[1] id id ⊥. This meets the previous condition for that one sample.
3. In the new condition n[H D] is bottom at tag zero. Thus m is bottom and cannot copy that sample. This separation for a single sample makes no claim that the older condition held for all samples together.

[Controls](../formal/FrontierResearch/PairedProbes/Control.lean) also check the all-bottom trial, the off-tag example and the earlier gated reply.

**Limit.** The necessity theorem ranges over all typed replies at this one position. The exclusion uses an extra syntactic hypothesis. It is unknown whether unrestricted use of h can supply all these copies. Graph equality is a consequence used to test a proposed law. No converse or new rule of System F conversion is assumed. Other constructors and the [original problem](../research/problem.md) remain open.
