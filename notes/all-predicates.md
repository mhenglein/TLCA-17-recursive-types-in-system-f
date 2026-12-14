# No reply at the indirect request supports the full law

14 December 2026 · 17-AV · [Issue 86](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/86) · [Lean proof](../formal/FrontierResearch/AllPredicates/Exclusion.lean) · [Single observation](../formal/FrontierResearch/AllPredicates/Single.lean)

**Theorem.** Fix P X = ∀Z.Z→X and the constructor Cₘ below. For **every** System F reply m:H D in ΓD, there is **no** closed System F term R of the required type satisfying

    R[Y] s (Cₘ p) =βη s[N] id (R[Y] s) p

on the three independent variables Y,s,p. The reply may use h, n, p and every other input without restriction. Earlier exclusions needed a hypothesis on how m used these variables. The theorem fixes the rest of the constructor. It leaves other constructors at N and the [original question](../research/problem.md) open.

**Idea.** A recursor would force m to act like a particular reader in a graph interpretation. We can arrange that its argument a:D→A takes **every closed graph** into A. Now test D in two ways. First allow every value. Then require a function returning an accessible tree. This lets us test the full reply, including h, against a package on which the reader fails.

## Setting

Use the [fixed terms](../formal/FrontierResearch/ReplyFunctions/Shell.lean)

    K X = ∀Y.(Y→X)→P Y→X             L X = P X→(K X→X)→X
    Q X = ∀J.(J→X)→(X→J)→L J→X       H X = Q X→X
    N   = ∀A.H A→A
    Cₘ p[A] h = h (ΛB.λf g l.f (l reader (λk:K B.k[N] v p)))
    v n = l (ΛZ.λz:Z.g (h (request n))) (λk':K B.g (n[A] h))
    request n[D] a b l' = a (n[D] m).

The reader is the unchanged [joint reader](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean) called `keep`. Here ΓD has type variables A,B,Z,D and, in order from slot zero,

    l':L D, b:A→D, a:D→A, z:Z, n:N, k:K B, l:L B,
    g:A→B, f:B→A, h:H A, p:P N.

R has type ∀Y.(∀X.(X→N)→(X→Y)→P X→Y)→N→Y. We test precisely [the open equation](../formal/FrontierResearch/Algebra/Law.lean). No equation about an inverse in the other direction is assumed.

In the [graph interpretation](layered.md#interpretation), closed values are sets of tokens closed under entailment. Bottom ⊥ is empty. Top ⊤ contains all tokens. Both are closed under entailment. Application is monotone in both inputs since adding tokens preserves every finite witness for an output. A predicate is any set containing ⊥, including the singleton {⊥}. Write All for the predicate accepting everything. Arrow tests use closed graph arguments. Universal tests use each legal tag and every predicate. A variable receives a tag at its binder. Compound type arguments give tag zero. The ordinary predicate named by T interprets all its free indices as accessible trees. The graph operations do not inspect any predicate. Graph equality below is a necessary consequence of the open law, never a rule for inferring conversion.

## What the law would force

For a family of predicates R₀(X) indexed by predicates X, the following is a [necessary condition](../formal/FrontierResearch/AllPredicates/Exclusion.lean).

* There is one passing earlier choice of named descriptions and tags for A,B and values k,l,g,f,h,p with p = ⊥, and a bound M.
* For **each** description T, j ≥ M and closed W passing H at both the predicate named by T and every R₀(X), there is a passing extension by Z,n,z,a,b,l' with D described by T and tagged j+1, n = ⊥ and m = W as whole graph values.
* In that **same** extension, for every X, a maps R₀(X) into A, b maps A into R₀(X) and l' passes L at R₀(X). As always the map claims are on closed arguments.

In particular take R₀(X) = X. Then a maps every closed graph into A, b returns bottom on A, and l' works for every predicate. This conclusion applies to the reader

    W(q) = q[1] id id ⊥.

Indeed, at each predicate take that predicate as the hidden argument of q at tag 1. The identities and bottom pass. This reader is closed and nonbottom by [direct evaluation](../formal/FrontierResearch/FixedPrefix/Separation.lean). We will use T naming D = S→trees, for S any named predicate, and choose j ≥ max(M,1), so j+1 ≠ 1.

### Proof of necessity

**Lemma on a common lower argument.** Write π for the ordinary assignment. A row is a pair (i,X) of a natural number and a graph predicate. Let δ(i,X) be an assignment, initially π in every row. At a binder extend π by U and each row by a column c(i,X) such that

    ∃ M, ∀ i ≥ M, ∀ X, c(i,X) = U.

At an upper arrow V→V' test one closed lower x satisfying

    x ∈ ⟦V⟧π  and  ∀ i,X, x ∈ ⟦V⟧δ(i,X).

Then for every passing closed upper argument y require the result on x,y to pass V'. Thus at any finite sequence of such applications the primary environment and every row have the **same lower values**. Their assignments agree from one common index on, uniformly in X. For universal types test all permitted choices of structural type, tag, ordinary description, column and upper predicate. The graph program sees the tags and structural codes, never the row. This extends the [two-typing argument](bottom-child.md#one-value-with-two-typings).

**Proof.** Each term binder extends the one lower stack by x. For the assignment bound start at zero. If the old assignments agree from M on and the new column agrees from M' on, take max(M,M'). Above this bound, including the bound, the entire extended assignments agree. Hence so do the interpretations of **any** type, even one containing quantifiers.

For substitution by V at k insert the ordinary predicate ⟦V⟧π, the column (i,X) ↦ ⟦V⟧δ(i,X) and the upper interpretation of V. This column has the bound just proved. Induct on the receiving type. At variables the inserted entry replaces k and the shift cancels the index decrement above k. At an arrow apply ordinary substitution in each lower premise on the same x, and induction at the upper input and output. Under a universal the new entry commutes past insertion by raising k to k+1 and weakening V in every coordinate. The policy is fixed, so both sides range over exactly the same choices.

For typing use the given membership at variables. At abstraction extend the one environment by x. At application use ordinary typing of the same argument under π and in every row. The upper argument passes by induction. Type abstraction extends all assignments as above. Type application reuses the stored choice at a variable. At a compound use substitution and require permission for the compound. We verify this permission **after** proving passage of the specific output. See [Rows](../formal/FrontierResearch/AllPredicates/Rows.lean) and [Typing](../formal/FrontierResearch/AllPredicates/Typing.lean).

Keep the [marked trials, closed probes and paired records](paired-probes.md#record-the-two-replies). Only use trials T,j,W with W passing the stated tests, without requiring any bound on j in the policy. Fix the upper constructor output on two bottom inputs before choosing the [policy](../formal/FrontierResearch/AllPredicates/Policy.lean).

1. At tag j+1 require a structural marker for T. Use the predicate named by T everywhere except at i = j, where the extra predicate is R₀(X). The upper predicate contains every record pair(w,x) with w ≠ x, using the record of [#84](paired-probes.md). The marker of each pair also distinguishes it from bottom.
2. At structural N either all lower predicates equal the canonical predicate for N and the upper predicate contains the constructor output, or the upper predicate contains some trial probe.

**Why allow a predicate containing any trial probe?** When applying a polymorphic k we may select one permitted choice. When testing the open step we must instead handle **every** permitted choice whose upper predicate is contained in upper N on closed values. A single closed probe outside upper N rules out any such containment, however large the upper predicate is and regardless of its lower predicates.

Every probe fails upper N. Use its own marker, tag, family and the upper predicate excluding equal records. The one lower W passes every required test, so the probe on W and upper bottom gives the excluded record pair(W,W). Compounds have tag zero. If the structural type of a compound is N, rigidity gives the closed type N itself. Hence every predicate for that compound is the canonical lower one, and the upper interpretation of N is independent of the assignments. Once the output passes, this verifies permission for all compound instances.

Suppose necessity fails. In testing the output, follow the [actual application at k](../formal/FrontierResearch/AllPredicates/Admission.lean). The reader returns bottom. At this point A,B and all six earlier values have been supplied. Use a bound M for agreement at A. The negation supplies a missing trial at some j ≥ M for this particular prefix. Take one of its two marks different from the structural type of A. For k[N] use the upper predicate containing exactly bottom and this probe. Its presence permits the second alternative at N. Use ordinary N as the primary predicate. In the column use ordinary N except at i = 0, where we use {⊥}. This column has uniform bound 1. The field must pass for **every** passing k. For each such k its universal premise at the same structural code N and tag zero permits this particular choice. Neither the column nor the upper predicate is a program argument. We do not need the view to accept every other domain permitted at N. The lower view is typed from N in every assignment. At i = 0 only its value at bottom is needed. Both inputs p are bottom.

Thus the [upper view](../formal/FrontierResearch/AllPredicates/View.lean) receives lower n = ⊥ and upper child bottom or the probe. Its direct call at A misses. On an indirect hit the tag is j+1 and the marker fixes T.

**Extraction of the common extension.** In the primary assignment write the description for Z as U and the earlier descriptions as d,B. With newest entries first, the actual lower inputs at this hit are

    descriptions   T, U, B, d  followed by the original tree assignment
    tags           j+1, tag(Z) followed by the earlier tag stack
    values         l', b, a, z, ⊥ followed by k,l,g,f,h,⊥.

The arrow premises for z,a,b,l' extend the primary typing one argument at a time. This is a passing extension of exactly the earlier choices in the negated trial. Each premise also tests that very argument in every row. Thus we have one stack of values before considering any X.

The column for D at (i,X) is R₀(X) if i = j and the named predicate of T otherwise. At each (j,X), the domain D assigned to a is **R₀(X)** and the codomain A has its ordinary predicate because j ≥ M. The same lower values a,b,l' have passed the arrow tests in all those assignments. Their types do not mention Z. The predicate of Z can vary without changing their conclusions. Its tag and structural code are fixed. Thus the actual extension has every property required above except possibly the desired equality. Since the trial was missing, m differs from W. The probe returns a permitted unequal record. Misses give bottom. This proves passage of the constructor output.

Finally apply the [recorded open step](../formal/FrontierResearch/AllPredicates/Criterion.lean) as in [#85](bottom-child.md#the-open-equation). Lower bottom passes every coordinate. Hence the upper identity in the excluded record forces containment on closed values in upper N. This rules out the probe alternative. All lower predicates are canonical and accept the same lower constructor value. The upper predicate contains the upper output. The actual recursive call on these arguments gives the excluded record by the equation. As before, this first proves that the step passes and then contradicts typing of the recursor. This proves necessity directly, without exchanging a universal and an existential quantifier from an earlier result.

## Why a copy is impossible

Use the extension for W with D = S→trees and tag j+1 ≥ 2. We keep its graph values and tags. Change only the tests on types.

### A second test at tag 1

Give each variable an ordinary and an extra predicate. At D take All and S→trees respectively. At A,B,Z take the original predicate twice. To pass an arrow in the extra test, a function must send every closed argument passing **both** input predicates into the extra output predicate. An extra universal test uses any pair of predicates at a given tag, requiring equality of the pair only at tag 1. At every tag, including tag 1, the pair (X,X) is permitted for each X. Each ordinary test still uses the ordinary interpretation alone. Neither predicate at a general binder has to include the other.

Actual compound instances have tag zero. At any variable of tag 1 the two predicates agree, since D has a different tag. The property is preserved under the permitted binders. [Substitution](../formal/FrontierResearch/AllPredicates/Refine.lean) inserts the two predicates of the type argument. [Typing](../formal/FrontierResearch/AllPredicates/Sound.lean) uses ordinary typing on every argument as well as induction for the extra test. Consequently any typed reply passes the extra test if the environment passes both.

### Checking every input

For the ordinary test with D = All we need a to send every closed input into A. This is exactly what necessity supplied. For the extra test on a, restrict to S→trees. The original b already maps A to S→trees. Bottom works for n and p. The tests on z agree. For f,g and l the final variable is unchanged and both input tests are available at each arrow. Apply the original function to the ordinary inputs. For k use the iterator lemma below at B with the same result predicate in both assignments. For h the result A is unchanged. A package supplied to h must pass its ordinary Q A test, so the original h gives an A. This does not assume that h passes the earlier [small-predicate test](cofinal.md#one-predicate-restriction). See [Context](../formal/FrontierResearch/AllPredicates/Context.lean).

It remains to check l'. Write D₁ = S→trees. Its ordinary test at All is immediate. Three [transfer lemmas](../formal/FrontierResearch/AllPredicates/Transfer.lean) suffice for the extra test.

1. An extra reader of type P D passes ordinary P D₁. At each tag choose All twice, so every closed input is tested.
2. Any ordinary K D₁ passes the extra K D test. Let X,Y be the hidden predicates at a tag. Use X ∩ Y as the hidden predicate in the ordinary K D₁ test. The supplied function sends this intersection into D₁. The supplied reader takes values in the intersection, since it passes both tests and we can choose All twice at each of its tags. The entire application is unchanged.
3. Thus an argument passing the extra K D→D test maps every ordinary K D₁ to D₁. Indeed every such iterator also passes ordinary K All. By step 1 the first argument of l' passes ordinary P D₁. Original typing of l' at L D₁ now gives the required result.

### A package that distinguishes the two identities

Use the [signal package](cofinal.md#why-f-fails) active only at tag 1. It passes ordinary Q All. At its selected tag the two hidden predicates coincide, say at X. Thus the first map f sends X into D₁. The second map g sends **all closed graphs** into X by its ordinary test. In particular

    f(g(⊤)) ⊥

is an accessible tree. Recall the signal demands, one per graph token u with generated point [u],

    u belongs to f(g(const([u]))) ⊥.

If all demands held, monotonicity would put every token into f(g(⊤)) ⊥. This contradicts [the tree escape lemma](../formal/FrontierResearch/Cofinal/Bounds.lean) applied to a constant sequence of that one tree. Thus a demand fails. The [signal](../formal/FrontierResearch/Cofinal/Signal.lean) is then accessible. The package returns the constant function with that value, and returns bottom on every other tag. This proves passage of the extra Q D test. The calculation needs only one bound g(⊤).

Graph application is total. The constant tests in the demands need no typing at the changed domain. W applies this package at tag 1 to two identities and bottom. Both identities meet all the demands. The result applied to bottom is the nonaccessible signal, contradicting extra H D membership of the reply. The two identities here are a graph calculation. They need not pass the restricted pair of tests. This proves the [single-observation contradiction](../formal/FrontierResearch/AllPredicates/Single.lean).

## Controls and scope

A second [derivation](../formal/FrontierResearch/AllPredicates/Exclusion.lean) uses the family R₀(X) = All and the earlier handler F, which reads at every tag. After receiving the extension, choose a tag fresh for A,B,Z,D. The same package at this tag gives a nonaccessible child of the result of F. [Miss](../formal/FrontierResearch/AllPredicates/Miss.lean) gives this form of the obstruction.

The [pointwise example](reply-finite.md#the-limit-and-the-combined-argument) really copies F when n and p are bottom. Its map a evaluates a function at bottom. It does not send every closed graph into the tree predicate. The [controls](../formal/FrontierResearch/AllPredicates/Control.lean) check this failure, show the strengthened map and input assumptions are jointly inhabited, give a typed program of the required recursor type, and retain the open recovery and iteration equations. No contradiction follows from either of those equations alone.

The proof uses the unchanged reader, the direct call at A and the particular indirect request a (n[D] m). It quantifies over every m in that context. It does not establish that every constructor on N has this form.
