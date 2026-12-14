# Testing the argument of the final map

14 December 2026 · 17-AV · [Issue 78](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/78) · [Base eeadc3f](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/eeadc3f634462032bbb39ccded28f1825e7cd297)

**The [pointwise replacement](reply-range.md) cannot support full recursion.** It defeats the earlier test at one choice of types by building a function one value at a time. We can test the entire function supplied to its last map. A second argument, using the type tag, also handles replies with a different form.

## Statement

Use the [types and fields of #73](live-package.md#the-term). In particular

    P X = ∀Z.Z→X                         K B = ∀X.(X→B)→P X→B
    L B = P B→(K B→B)→B                   Q A = ∀B.(B→A)→(A→B)→L B→A
    H A = Q A→A                           N   = ∀A.H A→A.

In the constructor C keep the reader field and the direct call unchanged. Replace only the reply m in the request. Write Cₘ for the result.

    Cₘ p[A] h = h (ΛB.λf g l.f (l reader (λk:K B.k[N] j p)))
    j n = l (ΛZ.λz:Z.g (h (request n))) (λk':K B.g (n[A] h))
    request n[D] a b l' = a (n[D] m).

The [context ΓD](../formal/FrontierResearch/Layered/Environment.lean) contains type variables A,B,Z,D and terms p:P N, h:H A, f:B→A, g:A→B, l:L B, k:K B, n:N, z:Z, a:D→A, b:A→D and l':L D. Require m:H D there. Either of these hypotheses suffices.

1. **Fixed final map.** For a type T(A) with no free type variable except possibly A, take e:T(A)→D in ΓD and u:T(A) in ΓD,q:Q D. Require m =βη λq.e(u). The map e may use D and n. The argument u may inspect q any number of times. T can have arrows, quantifiers, negative occurrences or no occurrence of A.
2. **Package called at D.** Require m =βη λq.q[D] x y l'' for any three argument expressions. They may themselves use q.

Then no closed typed R of the required recursion type satisfies the open equation

    R[Y] s (Cₘ p) =βη s[N] id (R[Y] s) p.

Here Y, p:P N and s:∀X.(X→N)→(X→Y)→P X→Y are free. The [general Lean statements](../formal/FrontierResearch.lean) even allow the body in the typing of R to vary while keeping the displayed raw conversion fixed. The instance for P gives the typed question above. The theorem fixes N and the rest of Cₘ. It gives no exclusion for every constructor at N.

## Proof

Use the [two interpretations](layered.md#interpretation) of #76. Every lower predicate contains bottom. Each lower type description d names a predicate by interpreting its free variables at the accessible trees. Write S for a chosen description and also for its predicate when unambiguous. The description S⁺ names S→trees. For a lower package q put

    read(q) = q[0] id id ⊥.

The zero is the lower tag. This reader is a legal lower handler. Equality of graph values can be tested on **all** closed graph arguments, including values outside the intended predicate.

### First case

Given a description d for A, use S = d → T[d/A]. The [substitution lemma](../formal/FrontierResearch/ReplyFunctions/Range.lean) identifies the predicate of the lifted T(A) under B,Z,D with the predicate named by T[d/A]. The extra arrow ensures d ≠ S⁺ by size even for a constant T. At the private hit for S take the lower D to be S→trees.

Fix any passing lower environment for ΓD. For a closed passing function v in S put

    b₀(v) = e(v ⊥).

This belongs to D. Every passing y:T(A) occurs as v ⊥ for the constant v with value y. However b₀ misses a passing element of D. Indeed set

    w(x) = grow (b₀(x) x).

Here grow forms a tree with the given child. The graph operation uses finite evidence at every output token. For passing x in S, b₀(x) x is accessible, so w passes D. If b₀(v) = w for any passing v, then w(v) = grow (w(v)). This contradicts accessibility. See the [omitted value lemma](../formal/FrontierResearch/ReplyRange/Boundary.lean).

The constant package c(w) returning w at every argument passes Q D. Lower typing gives u(c(w)) in T(A). Thus m(c(w)) lies in the image of b₀ and differs from w, whereas read(c(w)) = w. This argument fixes e before choosing the package. It needs no restriction on the graph operations used to obtain u.

### Second case

Use S = d. At a private hit, D has lower tag 1. Give m the closed graph package that returns its first tag and discards its three arguments. The result is tag 1, which has a private token. The result for read is tag 0, which is bottom. This package need not be definable or even pass Q D. It witnesses inequality of two closed graph functions. The [Lean proof](../formal/FrontierResearch/ReplyFunctions/Examples.lean) uses the tag condition only on a hit.

### Passing the actual constructor

For each m use the policy of [#76](layered.md#the-upper-test) with its distinguished value set to the upper output of **Cₘ** on two bottom inputs. That value is defined before the policy. At N permit a candidate containing that output or a probe. At the private tag 1 require a structural marker for some S, lower description S⁺ and an upper candidate containing every value different from read. The probe at S fails the N test on the lower handler read. These two restrictions are disjoint.

To show that the output passes N, at k[N] choose the candidate containing only bottom and the probe at our chosen S. Lower typing validates the actual lower view. For the upper view the direct call is silent since d ≠ S⁺. The indirect call either returns bottom or copies the lower m at a private hit. The corresponding case above proves this value differs from read. Hence it passes. The other arguments pass by the arrow clauses, and the reader field returns bottom. This proves admission without assuming the general upper typing theorem under the new policy. Now [rigidity and substitution](../formal/FrontierResearch/Layered/Admission.lean) give that theorem.

Finally [record the open step](layered.md#use-the-open-equation). An allowed domain producing the excluded record must be at N. Its identity argument puts every closed member inside the upper N predicate. This rules out all the probes and forces the actual output into the domain. The recursive map would then have to return an allowed value on that output, contradicting the equation. Thus the recording step passes. Applying R to it and to the passing output contradicts the same equation.

## Examples and limit

* [The original reply](live-package.md) ends in b:A→D. Take T(A) = A.
* [The replacement](reply-range.md#a-typed-replacement) ends in tab applied to a function A→A. Take that whole function as u and e = λt.tab(t). One β step gives the factorization. Its lower value still equals read at the old test. The new choice has D = (A→(A→A))→trees. The two weaker open equations still hold, and a closed term of the recursion type exists.
* The simple reply λq.q[D] id id l' satisfies the second hypothesis. It cannot satisfy the first for **any** T,e,u. In the all-bottom environment it returns w on every constant c(w). For any supposed first factorization the omitted value above gives a contradiction in this same environment.

The next case to test is a package called at a compound type containing D. A compound type has lower tag zero. The tag argument then gives no distinction, and a final map with input depending on D is outside the stated factorization.

[Constructor and test](../formal/FrontierResearch/ReplyFunctions/Shell.lean) · [Range argument](../formal/FrontierResearch/ReplyFunctions/Range.lean) · [Tag argument and controls](../formal/FrontierResearch/ReplyFunctions/Examples.lean) · [View](../formal/FrontierResearch/Layered/View.lean) · [Conclusion](../formal/FrontierResearch/Layered/Exclusion.lean)
