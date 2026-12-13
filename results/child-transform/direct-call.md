# An arbitrary supplied call at the word carrier

13 December 2026 · [issue 53](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/53) · 17-direct-call · base `a00ca119d10349c3dc8da27596d0dab94c0e334f`

## Route before implementation

Start with [the remaining case of issue 50](../../notes/child-transform.md). Fix its types W, N, K(A) and E. Start at direct J, so `s n[A] u l = l[N] (Q[A] n u l) (d[A] n u l) n`. Q may itself start with l, with arbitrary closed programs Q and d of the indicated types. Require both open [case equations](../../research/claims/C021.md). A positive result also needs a separate check with both maps of the [recursion step](../../sources/stream.md).

1. Try a second l invocation carrying the open handler and an extra word tag, both at W and at a changed reader type. Compare closed children with variables. Keep one-law examples and exhaustion controls.
2. Instead of tracking the call that supplied n, exclude the answer `n[A] b k` in a unary test on open terms. At the same atom A add tests excluding that answer and one fresh k application. Try to admit n when the first test is removed. Detect failure of membership of s n from the open successor law on f,n.
3. Removing the first test must preserve word membership where needed. Check the fresh hidden type of k even for a word run at A. For a handler L that returns the excluded n answer, use a second test with fresh parameters after L is chosen. Force L to return the excluded k application. Check all possible hidden argument types, especially the two restricted atoms and compound types containing them.
4. Transfer the two calls of L to an operation on open words, retaining the extra variable p. Check the endpoint against [the scoped Lean word proof](../../formal/FrontierResearch/ChildTransform/Point.lean). If the argument does not use the direct shape, check a general handler application at arbitrary hidden type. Treat the other two possible successor heads separately.
5. Keep written arguments, checked statements and bounded tests separate. An exhausted bound is UNKNOWN. Check the result against both directions of the stated reduction, the original open law and the controls.

## Claim

**Ordinary argument.** A call headed by l cannot work for direct J. In fact no closed successor at this carrier can satisfy both equations. The proof below does not assume a factorization of the call. The argument from open terms to word cases is on paper.

Use explicit System F and open term and type βη. Write

```text
W = ∀B.(B→B)→(B→B)→B→B
K(A) = ∀X.(X→A)→(X→W)→X→A
N = ∀A.A→K(A)→A
O = ∀B.B             P(O) = ∀B.B→O          E = P(O)→O

z : N                s : N→N                h : E→(N→E)→N→E
h a f z = a          h a f (s n) = f n .
```

The equalities use distinct variables a:E, f:N→E and n:N. The programs z,s,h are closed. We prove the sharper statement that the successor equation **alone** is impossible when the β-normal body on fresh inputs B, u:B and l:K(B) has the form

```text
s n[B] u l = l[V] R₀ D₀ y₀ .                                   (1)
```

Here V is any type in B, with R₀:V→B, D₀:V→W and y₀:V in the displayed context. This includes direct J at V=N with y₀=n and `R₀ = Q[B] n u l`, `D₀ = d[B] n u l` for any closed

```text
Q : ∀A.N→A→K(A)→N→A           d : ∀A.N→A→K(A)→N→W .
```
In particular no inspection of the head of Q is necessary.

For the deduction about both equations, the only other possible heads at B are n and u. For n use [notChild](../../formal/FrontierResearch/ChildTransform/Head.lean), which needs both laws. For u use notBase in the same file. The identity successor and `h a f t = f t` show why arbitrary successors need both laws. For the [natural-number operator G](../../sources/stream.md), full open recursion with both maps would give precisely these two cases by taking the result E. The conclusion is specific to this N. It does not decide [Problem 17](../../research/problem.md).

### Proof idea

A handler L that lets a program recover n must carry two kinds of answers. We force one answer with head n by testing h. We then force a second answer with head k by testing s at **another set of answers at the same atom**. The second answer mentions a fresh hidden type and an open word. Choosing the word after L is fixed matters. A single test chosen in advance might already occur in L.

Two transfers turn those answers into the stop and data equations on W, with the very same L on the right. This would give a case operation on W even when its answer type is W. [noWordCases](../../formal/FrontierResearch/ChildTransform/Point.lean) excludes this, including in the extra context needed here.

## 1. Open terms and choices

Use the [normal-form comparison](../../notes/child-transform.md#normal-forms-used-below) of issue 50. We use typed β-normal forms expanded at arrows and universals. At an atom, equality forces equality of the head and of the entire list of term and type arguments. The comparison is valid even for the repository's raw conversion between typed endpoints. In particular, when two neutral terms have different first type arguments they cannot become equal by altering their remaining arguments.

Work with terms in fixed ambient contexts modulo βη. The contexts may be infinite lists of available names. Each term, typing or equality uses only a finite part. Equality means equality in a finite common enlargement, independent of that enlargement by normal forms. Each new binder avoids the finite support in use. There is an additional supply of fresh names for local binders.

A unary choice is an ambient type with a set of its terms. A binary choice is a pair of ambient types with a relation on their terms. Interpret a type variable by its assigned choice. Interpret an arrow by testing on all members of its domain and requiring membership of the result. Interpret a universal by testing at every allowed choice, instantiating the term and extending the assignment. The binary version applies terms on their respective sides to related arguments, including at different types.

Each test specifies some neutral terms called inert. Inertness is preserved by further eliminations. All choices contain the inert terms, or all pairs with inert left term. We may restrict choices at specified **atomic** types. At a compound type allow every choice containing the required inert terms, using the left type for this condition in binary tests. This applies even if the compound type contains a restricted atom.

These interpretations respect typing. First, each interpreted type contains the required inert elements by induction on the type. At arrows and universals this uses stability under eliminations. The interpretation of a type expression with a type substituted is the interpretation of the body under the extended assignment, by induction on the body with fresh binders. The interpreted argument is an allowed choice. For a variable this holds by assignment, and for an arrow or universal by the inert property. Induction on typing now gives membership for substituted terms given admitted variables. Application and type application use their defining tests, and both abstractions use extension of the assignment and β. All types and terms substituted for free variables are supplied simultaneously. The induction uses a finite derivation even when its arrow test ranges over arguments of larger finite support. No conversion is inferred from agreement on closed inputs.

## 2. Force the n answer

Use distinct atoms A,Z and infinitely many further distinct atoms Xᵢ. The available term variables are

```text
a:E   f:N→E   n:N   p:P(O)   b:A   k:K(A)   xᵢ:Xᵢ   wᵢ:W    (i ∈ ℕ).
```

Define three kinds of forbidden answers.

```text
t   = n[A] b k                                         : A
gᵢ  = k[Xᵢ] (λ_:Xᵢ.b) (λ_:Xᵢ.wᵢ) xᵢ                    : A
e   = (f n p)[Z]                                       : Z
```

In all unary tests take the following neutrals and their further eliminations as inert.

* Heads a, p and all wᵢ.
* `n[D]` for any D other than A.
* `f v` when v is not convertible to n, and `(f v q)[D]` for any v,q when D differs from Z.

Here and below “differs” means the terms are **not** convertible. No further elimination erases a variable head or its earlier arguments. In particular none of t, gᵢ, e is inert.

Use the following full test. At A allow exactly the sets S and all Sᵢ. At Z allow only U.

```text
S   = all terms at A except t
Sᵢ  = all terms at A except t and gᵢ
U   = all terms at Z except e .
```

At every other type allow all sets containing the inert terms. The reduced test removes just the choice S at A.

In the full test k passes K at S, since its results have head k and t has head n. In both tests it fails K at every Sᵢ because the total set at Xᵢ admits xᵢ, the constant b passes, and wᵢ passes W by inertness. Hence n fails N in the full test using A,S,b,k. But n passes N in the reduced test. At D other than A its results are inert. At A,Sᵢ it cannot give gᵢ. To give t would require k as the actual handler, which is impossible at Sᵢ.

In the full test f therefore passes N→E. Every admitted argument differs from n. Also a and p pass by inertness. If s n passed N, typing h and using the successor law would make `(h a f (s n) p)[Z] = e` pass U. Thus **s n fails N in the full test**. In the reduced test it passes by typing s.

### Why removing S does not invalidate a handler

Every ambient term of type W passes the individual word test at A,S. To see this, open its normal form at a fresh D with j₀,j₁:D→D and r:D. Strip successive j heads. They are applied to strictly smaller bodies. After substituting functions preserving S, it suffices to handle the remaining body. Head r is immediate. Of the remaining possible heads a,p,f,n,wᵢ, only n could produce t. The variables b,k,xᵢ cannot head a result at D.

To yield t after D becomes A, a head n must have exactly a type and two term arguments, with first instance D. Its handler argument at K(D) would have to become k. Open this argument before substitution at a further fresh Y with inputs v:Y→D, m:Y→W and y:Y. Its body at D would have to become `k[Y] v m y`. The heads a,p,f,n,wᵢ,v,m remain different from k. Again b,k,xᵢ cannot head the original body at D, nor can y. The replacement of r is independent of Y. Each replacement of j₀ or j₁ is a function A→A independent of Y. Its normal body either returns its argument, in which case descend to the strictly smaller D argument, or keeps a fixed head. Substitution at atomic A creates no β-redex. A fixed k head has a first type argument independent of Y. This rules out the required application, including the case of an empty prefix. Hence the word cannot return t.

The body of W after its binder uses only arrows and its bound variable. At each retained choice its test is unchanged. The preceding argument therefore promotes membership at W from the reduced to the full test. Consequently, at any retained answer choice, a handler passing K in the full test passes it in the reduced test. Indeed for any retained hidden choice, the call and hidden input tests are unchanged. Each admitted reader still passes on its entire domain because each of its values passes W in the full test.

It follows that the failure of s n must use A,S. Otherwise it would persist in the reduced test. We have ambient terms u:A and L:K(A) with

```text
u ≠ t            L passes K at S in the full test
s n[A] u L = t .
```

Using (1) at these inputs gives

```text
L[V] R₀ D₀ y₀ = t .                                              (2)
```

We reuse the names V,R₀,D₀,y₀ for the instantiated arguments. V is a type expression in A alone. The terms can use all the ambient names in u and L.

## 3. Force the k answer at a fresh type

Choose i so Xᵢ,xᵢ,wᵢ are absent from u and L. Abbreviate them by X,x,w and write g for gᵢ. In particular u differs from g. In the reduced test n passes N and u belongs to Sᵢ. If L passed K at Sᵢ there, typing s would put t in Sᵢ. So L fails. Some retained choice (Y,H) and ambient terms R:Y→A, D:Y→W, y:Y witness the failure, with

```text
y ∈ H           R v ∈ Sᵢ and D v passes W for every v ∈ H .
```

The output `L[Y] R D y` is either t or g. These inputs also qualify in the full test at S, because Sᵢ is contained in S and every D v passes W there. Since L passes K at S, the output is g.

### The hidden type must be X

Suppose Y differs from X. Use a third unary test with the **same inert terms**.

* Allow no choice whose ambient type is exactly X. Keep all compound choices, including those containing X.
* At A allow both T, all terms except g, and the total set. At Z allow only the total set. At each remaining type allow all sets containing the inert terms.

Now k passes K at T. Equality of a k application with g would require first instance X. The child n passes N because at A it cannot give g, and elsewhere its results are inert. At the total set both n and k pass automatically. The variable f passes N→E even on n, since its final instance either gives an inert term or is at Z with the total set. The variables a,p,wⱼ pass by inertness and b belongs to T. Each xⱼ with j distinct from i passes at the total choice for Xⱼ. Thus **L passes K at T** by typing. Use the identity on its free variables, taking the total set at each Xⱼ in its support. The removed X is absent from L.

In this third test every ambient word passes W. Use the same open word analysis as above, stripping j heads and treating the seed by membership. The heads a,p,wⱼ are inert. A head n after its first type argument is inert unless the instance is A. In that case the result after the two terms has atomic type A and cannot equal g. A head f must have reached its final type instance to produce the fresh word result. It is inert unless that instance becomes Z, where all terms pass. This exhausts the heads.

If Y differs from A and Z, the original choice H is still allowed, so R,D,y contradict the membership of L at T. The two exceptional types require a further check.

* At Y=A we have H=Sⱼ for some j. If y differs from g, use T, which still contains y. If y=g, **use the total set at A**. This second case is possible when j differs from i. In either case the only possible newly admitted inputs are t and some gⱼ distinct from g. Indeed g was already admitted in the second case.
* At Y=Z replace H by the total set. The only newly admitted input is e.

In either case y still qualifies. Each new input is neutral at the atom Y. If the long normal body of R ignores its argument, use R y ≠ g. Otherwise substituting the new input leaves an occurrence of that input, since substitution at an atom cannot create a β-redex. None of t, e or the distinct gⱼ occurs in the long form of g. Thus R still avoids g. The word observation above handles D on the enlarged set. Again L would have to avoid g. This contradiction proves Y=X. In particular we have

```text
L[X] R D y = g              R y ≠ g .                            (3)
```

The input R may itself depend on x,w. We have given no restriction on the order or number of type applications in the programs.

## 4. Use the same handler twice

On the right use a fresh function F:W→A and write

```text
k_F[Y] r d v = F (d v)
c[B] u l     = u                  (c:N).
```

Define L′ by keeping A,b,p, sending k to k_F and n to c. Send Z and the Xⱼ in the support of L to N, xⱼ to c and wⱼ to nil, the empty word. Send a,f to fixed closed inhabitants, using `λq:P(O). q[I] id_I` at E with `I = ∀B.B→B`, and its constant function at N→E. Take the same assignments on any further names in the arguments being compared, except for the distinguished word w in the data comparison below. These are simultaneous substitutions. L′ has only A,b,F,p free. In particular the distinguished X,x,w do not occur in L.

We prove that some word z₀ in context p alone and some word v in context p,w satisfy

```text
L′[N] (λ_:N.b) (λ_:N.z₀) c = b
L′[N] (λ_:N.b) (λ_:N.v)  c = F w .                              (4)
```

### The stop input

Use a binary test whose inert left terms have heads a,p,f,xⱼ,wⱼ or begin with `n[B]` for B different from A, including further eliminations. At left A allow exactly two choices.

* At A,A require the right term to equal b when the left term is b or t. Impose no other condition.
* At A,N allow the total relation.

Elsewhere allow all choices containing the inert pairs. Under the first A choice the variables of L relate to their replacements. In particular k,k_F qualify because no result headed by k is b or t. For n,c, a left instance different from A is inert. At A,A the only case with a condition is `n[A] u l = t`. Then u=b, so the related right base must be b, exactly the output of c. The other A choice is total.

For the reader, take a second assignment in the same test. Keep the identity on the left. On the right send A to N, b to c and k to the handler constantly c. Keep the other replacements, taking total relations into N on the other atoms. All variables correspond, now using A,N. Denote this specialization by a bar. By typing, D₀ and y₀ are related to their barred versions. Use the following choice at V,N for the application of L. Relate an input r:V to every right input exactly when r is related to barred y₀ in the interpretation of V under the second assignment. This contains the inert pairs. If V is compound this is allowed. If V is A it is exactly the total relation at A,N. These are all possibilities since V uses only A.

This relates y₀ to c and R₀ to the constant b. Every admitted r gives D₀ r related at W to the same word `z₀ = (bar D₀) (bar y₀)`. The type W is closed, so the comparison is independent of the assignment. Thus the reader corresponds to the constant z₀. Apply the first comparison of L to these inputs. Equation (2) forces the first equality of (4).

### The data input

Retain w on the right and add infinitely many fresh atoms B to both contexts. For each B add the same fresh variables j₀,j₁:B→B and infinitely many eₘ:B on both sides. Each term uses only finitely many of these names.

In this binary test take as inert on the left the heads a,p,f,n, all xⱼ and wⱼ for j distinct from i, and applications of w whose first instance is outside the fresh B family. Include further eliminations. At A,A use the relation imposing only that left g forces right F w. Outside the following two exceptions allow every choice containing the inert pairs.

1. At each left B allow only the same B on the right. Require that a left expression of any of the forms
   ```text
   eₘ       j₀ eₘ       j₁ eₘ       w[B] j₀ j₁ e₀
   ```
   has the identical right expression. There is no other condition. The j functions and seeds relate to themselves. For example, if j₀ applied to an input gives a listed expression, the input must be eₘ and the right input is the same. Moreover w relates to itself at W. At a left instance B the only listed result it can produce forces the two left functions to be j₀,j₁ and the left seed to be e₀. The right functions agree with the corresponding j on every eₘ. Choose a seed fresh for the right function and use abstraction and η to get equality. Other instances of w are inert.

2. At left X allow only right N, relating an input r to every right term precisely if R r ≠ g. This relates y to c by (3). It contains the inert pairs even in the enlarged context. If R ignores its argument, use R y ≠ g. Otherwise substitution of a neutral at the atom X keeps the occurrence. The only subterm of g at type X is the bare x, which is not inert.

An important consequence is that **any** right word related to the left word w must be w. Choose a B and its variables fresh for that right word. Test with j₀,j₁,e₀ and use the displayed comparison. Abstract over the three arguments and B and use η. A single B fixed in advance would not justify this step.

The substitutions from L to L′ are related. For k,k_F the only case to check is when the left result equals g. Its spine forces the left hidden type X, the constant b call, the constant w reader and the argument x. Apply the related readers to the related arguments. The resulting right word must be w by the previous paragraph. The right answer is therefore F w. All other variables of L qualify by inertness or by the A,A choice. No comparison of x with c is needed for L.

R relates to the constant b by definition of the X,N relation. For D temporarily add the total choice at X,N. Use the identity on the left and the same specialization as for the barred terms on the right, except keep w. In particular x now relates to c by the **added** choice, A maps to N with the total relation and k maps to the handler constantly c. By typing of D, for **every** left input r:X the word D r is related to the fixed word `v = (bar D) c` in context p,w. Remove the added choice. The comparison at W persists because each retained instance still tests just the same arrows over the assigned relation. Thus D relates to the constant v in the original binary test.

Apply the comparison of L to R,D,y and the two constants and c. Equation (3) forces the second equality in (4). Both equalities use the identical L′ and have no auxiliary test names free.

## 5. Contradiction

Keep p:P(O) free. Set A=W and define

```text
push w  = v
H b F r = L′[N] (λ_:N.b) (λ_:N.r) c .
```

The two equalities in (4) give `H b F z₀ = b` and `H b F (push w) = F w` on variables. This contradicts [noWordCases](../../formal/FrontierResearch/ChildTransform/Point.lean) at the single extra variable p. No closed inhabitant of P(O) is required. This proves the exclusion in (1) and hence the two-law result for every successor at this N.

## 6. Attempts and checks

[Source revision](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/c481a83d4f955bd913b9298ad88ae0c655042770) · [programs](../../experiments/child-transform/direct_call.py) · [Lean](../../formal/FrontierResearch/ChildTransform/DirectCall.lean)

### Direct examples

Use a reading type V, two distinct stop values o and i, and an operation `pack : W→V`. Write Kᵥ for the handler whose reader returns V. For l:Kᵥ(A), put

```text
wrap(l)[Y] r d y = l[Y] r (λu:Y. pack (d u)) y
Q[A] n b l x     = l[N] (λt:N. t[A] b (wrap(l))) (λ_:N.i) x
s n[A] b l       = l[N] (Q[A] n b l) (λ_:N.o) n .
```

Thus the direct call really does start with l. To reconstruct the child, run the input at A,b with a probe. The probe follows the call on either stop. Otherwise it invokes k at the original hidden type with the reader unpacked pointwise. Use the input at E with base a and a handler returning f of this reconstruction. Test both equations on a,f,n. The two stops force two consecutive calls of the probe.

* For the positive control take V = ∀B.B→B→(W→B)→B, with the three injections for the two stops and a word. Both open cases pass. This maps N into a **different** carrier.
* At W use nil and R nil as stops and L w as the data code. Test the first letter, then use a pair fold to drop it. The open zero equation and three closed children pass. A variable child fails, as does a leaf with an open reader word. The pair fold leaves a residual fold on that word. The comparison of the entire restored handler with k also fails.
* Replacing the outer hidden type by A or A→A, with the call ignoring that hidden input and using n, gives the same outcomes. The identity successor outside (1) passes just the successor equation.
* A typed attempt at the full G computation with both maps fails on the variable and on each injection. The [earlier implementation](../../experiments/child-transform/check.py) now receives the new direct successor and reconstruction. As before, an open G input heads the left side while the step heads the right side.
* A word can reach e at Z. Thus the argument restoring S does **not** show that every word passes every test. Another word reaches the head n but fails to supply the required k through an endomorphism at A.

The initial attempt to force Y=X used only T at A in the third test. It wrongly assumed y would still be admitted at Y=A. When j differs from i, gᵢ itself belongs to Sⱼ and is absent from T. The last four comparisons exhibit this possibility for the input conditions. For the other excluded answer they use nil in place of the second word variable, with distinct first type argument. Section 3 handles this case with the total set, checked in `locate`. This example concerns the input conditions alone. It does not provide a handler giving (3).

### Executable evidence

Run `python3.12 experiments/child-transform/direct_call.py` from the root. No external data or seed is needed. This uses the two [prior evaluators](README.md), with common terms and expected outcomes. One checks types before and after named reduction. The other uses closures and erasure retaining both type constructors. Each Q also has its own head and argument check. Python 3.12.5 and 3.13.14 gave byte-identical output, with 48 equal pairs and 15 distinct pairs.

```json
{"status": "PASS", "summary": "63 typed comparisons and both Q heads checked", "checks": 63, "contractions": 1051, "limit": 20000, "untyped_visits": 30122, "untyped_limit": 100000}
```

On separate in-memory copies, setting either bound to zero returned UNKNOWN. Changing the count to 64, expecting equality for the identity zero law, or replacing the inner l invocation by the recursive call itself each returned FAIL. The 63 comparisons reproduced from the archived source revision. The previous 84 checks also retained the exact output hash in the earlier record. These are checks of particular programs. An exhausted bound is inconclusive.

### Scope of the Lean result

The namespace is `F17.ChildTransform.DirectCall`. The first three theorems use the repository's actual System F typing and raw congruence. `stepTyped` accepts any closed Q and d of the indicated types. `stepBody` verifies the open body with l, b and n in that order in the term context. `remaining` excludes the two other heads under the case hypotheses.

The main lemma `Tests.Model.sameHandler` checks the logic of sections 2 and 3 **conditionally**. Here is the intended interpretation of its arguments.

1. For each ambient type take the set of its open terms modulo conversion. Interpret child, handler, call, reader and word by terms of their declared types. Use actual application and instantiation for the operations. The predicate `wordAt` tests the three arguments of the word at one choice. Use the inert heads of section 2. Use absence of the three indexed names from a representative of L for `fresh`.
2. `Facts` states the head and subterm properties, the base and word probes, the two observations about word membership, and the fresh index property. These follow on paper from normal forms, sections 2 and 3 and finite support. In particular, if an endomorphism of A sends v to g but some y to a different result, its body uses the argument. The only subterms at A in the long form of g are b and g. There is no subterm at Z.
3. `Transfers` supplies the full-test implication obtained from h, closure under s in the reduced test, and typing of L under the third test given membership of n and k. Section 1 and the assignments above justify these implications on paper. `Outer` follows by substituting the inputs in (1).
4. The theorem produces one L with a fresh index i, a first application returning t, and a second application at Xᵢ returning gᵢ while the supplied call on its actual input does not return gᵢ. The proof does not require that application to have been a subterm of s. The binary transfers from these facts remain ordinary arguments.
5. `Tests.Control.inhabited` gives a concrete abstract structure satisfying all three hypotheses together. It uses numbers 0, 1 and i+2 for b, t and gᵢ. It can branch on a type name. It is a consistency check on the abstract lemma, with no claim to interpret System F.

No formal theorem in this file asserts the whole System F exclusion. The separate [word endpoint](../../formal/FrontierResearch/ChildTransform/Point.lean) is unconditional at W. The instantiation of the abstract structure and the transfers to that endpoint need the written proof.

### Reproduction

Use the clean source revision above or a descendant with the same source hashes. Run the commands below from the repository root with Python 3.12.5, Lean 4.33.1 and Lake 5.0.0-src+819816b. Choose an unused receipt path outside the checkout. The project script only covers shared infrastructure and registered experiments here. The new files are separate.

```sh
export LEAN_NUM_THREADS=1
python3.12 scripts/reproduce.py --output /tmp/tlca-direct-call-receipt
python3.12 experiments/child-transform/direct_call.py
cd formal
lake build FrontierResearch.ChildTransform.DirectCall
lake env leanchecker --fresh FrontierResearch.ChildTransform.DirectCall
{
  echo 'import FrontierResearch.ChildTransform.DirectCall'
  awk '
    BEGIN {base = "F17.ChildTransform.DirectCall."; prefix = base}
    /^namespace Model$/ {prefix = base "Tests.Model."}
    /^namespace Control$/ {prefix = base "Tests.Control."}
    /^theorem / {print "#check " prefix $2; print "#print axioms " prefix $2}
  ' FrontierResearch/ChildTransform/DirectCall.lean
} | lake env lean --stdin
```

The one-worker scoped build and fresh replay passed. I read the definitions, the hypotheses including `Facts`, `Transfers` and `Outer`, and the exact statements. I checked all 19 axiom sets. No shared imports or audits changed.

| Theorems, with namespace omitted | Exact axioms |
| --- | --- |
| `wordRestore`, `restrictHandler`, `nFails`, `nThird` | None |
| `kFails`, `nReduced`, `follows`, `outer` | `propext` |
| `stepTyped`, `stepBody`, `remaining`, `kThird`, `firstAnswer`, `locate`, `secondAnswer`, `sameHandler`, `facts`, `transfers`, `inhabited` | `propext`, `Classical.choice`, `Quot.sound` |

| Input or output | SHA-256 |
| --- | --- |
| [DirectCall.lean](../../formal/FrontierResearch/ChildTransform/DirectCall.lean) | `73c43b662dde93d39f28329ef655342665d70049b03cb5e17c256536f208acf1` |
| [direct_call.py](../../experiments/child-transform/direct_call.py) | `a57a04faa8d1d98f0f7457dc9bb1f1344ed6bb3ea60aa7fc41ed30879ace0bf9` |
| Standard output | `fdecaf59f78edb14f45f7c9177405a37dc9a66f7a6160e4c6f38ec650339b7c9` |

The hashes of both prior evaluators and the earlier runner are in the [previous record](README.md). This branch does not register another experiment, add shared imports or revise the article. See [issue 53](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/53) for the final revision and receipt.

**Next question.** Replace W in N by a Church type with a higher-order argument. For which such readers can one restore the missing choice S without letting a reader return `n[A] b k`? That property was essential in section 2.
