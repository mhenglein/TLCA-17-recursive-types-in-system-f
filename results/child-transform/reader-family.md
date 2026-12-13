# Open cases at N(Q) and an exclusion for higher-order Church readers

13 December 2026 · 17-reader-family · [issue 58](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/58) · [prior handoff](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/58ca146c276f8ede4ba3653db2493dbc70926feb)

## Answer for the lead

**The exclusion extends to all arrow types over one Church answer variable and to the whole [C022 grammar](../../research/claims/C022.md). The unrestricted exclusion is false.** Use S, the original inhabited Boolean-reader type in [#62](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/notes/finite-specialisation.md). Set **Q=S in the old carrier N(Q)**. Both open case equations hold at that one type. This works even when the supplied call itself has head l, with a marker depending on both the child n and the argument x. No change of carrier occurs between z, s, h, or the open equations.

This positive part was found after the negative work below. It uses a different fact from any finite transfer. The Boolean reader at S stores two arbitrary **open terms of S**. One supplies a readable tag. The other preserves the original reader value with no need to run it. [ReaderCases.lean](ReaderCases.lean) gives a joint check using the actual #62 definitions. [Reproduction](#joint-check-of-the-positive-result) uses a private combined tree.

The result concerns the open case test. One proposed **full** Mendler equation fails on a variable in the evaluator. [C045 at the pinned base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/d5d403ae31ad5a7fe936cd0d9ef0944f9ee84022/research/claims/C045.md) rules out the full rule at S, for any constructor. The new carrier N(S) contains S as a proper closed subtree and S is not a selector. Thus this application of C045 stops at S. The full rule at N(S) and [Problem 17](../../research/problem.md) remain unresolved here.

## Positive construction at one carrier

Use the types of the question, with Q the reading type.

```text
O = ∀Z.Z          P(V) = ∀Z.Z→V (fresh Z)          E = P(O)→O
K(A) = ∀Y.(Y→A)→(Y→Q)→Y→A                         N(Q) = ∀A.A→K(A)→A

z:N(Q)      s:N(Q)→N(Q)      h:E→(N(Q)→E)→N(Q)→E
h a f z = a                  h a f (s n) = f n
```

All proposed maps are closed. The equations are open at distinct variables a,f,n, with term and type βη. No observation on closed numerals is used.

### Get a readable tag and preserve arbitrary data

Write Bool = ∀A.A→A→A with selectors true and false. Avoid the clash between Q here and the package called Q in #62 by writing that package as J.

```text
J(A) = ∀B.(B→A)→(A→B)→B→Bool→A
S    = ∀A.(J(A)→A)→A
C    : (Bool→S)→S                 D : S→Bool→S
D (C v) = v                       for a variable v:Bool→S .
```

These are exactly `T false`, `C false`, `D false` and `recovery false` in [Reader.lean](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/formal/FrontierResearch/FiniteSpecialisation/Reader.lean). The other #62 instance recovers ∀Z.Z→T at its own type. No identification of the two carriers is used. Define

```text
pair x y = C (λb:Bool.b[S] x y)
L t = D t true                     R t = D t false .
```

Substitution into the open equation gives **L (pair x y) = x** and **R (pair x y) = y**. The identical pair appears in both equations. We need neither an equation for arbitrary Boolean values nor pair η.

There is also a discriminator at this S. The dummy argument b:B in the original J is useful here.

```text
yes[A] h = h (ΛB.λf g b z. f b)
no [A] h = h (ΛB.λf g b z. f (g (f b)))
neg u    = u[Bool] false true
flag t   = t[Bool] (λq:J(Bool). q[Bool] id neg true true)
```

Both terms ignore z:Bool. Substitution gives flag yes = true and flag no = false. Put Q=S, N=N(S). A basic marker suffices.

```text
stop   = pair yes yes              test u = flag (L u)
mark w = pair no w                 drop u = R u

test stop = true       test (mark w) = false       drop (mark w) = w .
```

These three equations on open data are a sufficient condition on **any** Q for the basic construction, taking the four maps above as inputs of the indicated types.

### Recover the actual child

For l,k:K(A) set

```text
wrap l [Y] r d y = l[Y] r (λv:Y.mark (d v)) y
probe k[Y] r d y = test (d y)[A] (r y) (k[Y] r (λv:Y.drop (d v)) y)

z[A] b l   = b
s n[A] b l = l[N] (λx:N.x[A] b (wrap l)) (λ_:N.stop) n
out t[A] b k = t[A] b (probe k)
h a f t = t[E] a (ΛY.λr d y.f (out t)) .
```

Here `test (d y)[A]` means `(test (d y))[A]`. Apply the composed handler to fresh Y,r,d,y. The false tag discards the call and gives

```text
wrap (probe k)[Y] r d y
  = k[Y] r (λv:Y.drop (mark (d v))) y
  = k[Y] r d y .
```

Both η rules recover k itself. At the outer layer test stop is true. Thus

```text
out (s n)[A] b k = n[A] b (wrap (probe k)) = n[A] b k .
```

Again η gives out (s n) = n on the variable n. Substitution into h yields a at z and f n at s n. The result would work at any case answer type by the same terms with E replaced throughout.

### Let both child arguments affect the transformation

The following variation answers the original question about a child-dependent transformation and the subsequent question about a second call with head l. Keep both inputs at N. Let `ignore` be the constant handler returning no at answer S. Replace the marker and decoder by

```text
aux n x = n[S] (x[S] yes ignore) ignore
mark n x w = pair no (pair (aux n x) w)
drop u = R (R u) .
```

Now wrap takes n,x as parameters, using mark n x. The handler can observe the auxiliary field as L (R (mark n x w)). Its open normal form contains both n and x. Varying either can change the value. Yet test gives false and drop gives w for **every** n,x,w. Consequently wrap n x (probe k) = k for arbitrary open n,x,k. Use the new probe for out and h. In the definition of s supply either of these calls to l at N.

```text
call₀ = λx:N.x[A] b (wrap n x l)
call₁ = λx:N.l[N] call₀ (λ_:N.stop) x
sᵢ n[A] b l = l[N] callᵢ (λ_:N.stop) n .
```

The second supplied call has head l on open inputs. Each stop layer invokes its call. After respectively one and two layers the computation of out reaches n[A] b (wrap n n (probe k)), hence n[A] b k. Both successors use the same z and the same revised h.

### Why the exclusion below survives

* As **outer carrier**, the #62 type S has no leading base argument A. Its outer argument is J(A)→A. Neither of the two #62 types has the syntax N(Q) for any Q.
* As **reading type**, S lies outside the sign condition below. In J(A) the private B first appears in the input B→A, two domains down from its binder, and also appears as the direct dummy argument, one domain down. The first occurrence alone violates the sign check. Lean verifies both syntactic distinctions for both #62 carriers.
* The transfer in §§4–5 applies to **every** closed Q once (2) and (3) hold. It would give cases on Q. At S those are allowed and indeed easy. Use stop, mark and the case expression `(test u)[S] b (F (drop u))`. Hence the positive witness is consistent with the transfer. It prevents extending the contradiction at its endpoint to arbitrary closed Q.
* The difference from the earlier fixed-word failure is the open equation drop (mark w) = w. A fold that merely rebuilds the same closed data was insufficient. The positive construction uses an actual split on arbitrary variables at S.

### Why the tested constructor cannot give the full rule

There is a uniform reason for one of the failed controls. Let G(N) = ∀A.A→(N→A)→A. At **any closed N**, take `ctor = λp:G(N).p[N] z s` with closed z,s of the usual types. This constructor computes correctly at each injection. Nevertheless no closed recursor r can satisfy
```text
r[Y] g (ctor p) = g[N] id (r[Y] g) p
```
at fresh Y, algebra g and variable p:G(N).

For an ordinary proof normalize r[Y] g u with fresh u:N before inserting the constructor result. Substitute the neutral term p[N] z s for u, with z and s in normal form. No β-redex starts at a substituted neutral head. Expand η as necessary. Every surviving occurrence of p is first instantiated at the closed type N. On the right g is neutral. Its last argument has long form ΛB.λb k.p[B] b k with fresh B. The first type arguments cannot agree. This proves the failure for every r at this constructor. The [normal-form convention](../../notes/child-transform.md#normal-forms-used-below) applies to both typed endpoints.

This obstruction also explains why a recursor attempt that fails even on the two injections is not the whole story. Improving those two computations alone cannot repair this constructor. A different constructor could use the layer at a bound answer type. The large open problem requires more than an operator on the two injections.

**Using the layer at the answer type.** To preserve a fresh type argument, the alternative `ctor′ p[A] b l = p[A] b (λn.s n[A] b l)` passes the same injection checks and avoids the fixed-instance argument. Expanding the naive choice `t[Y] u (ΛX.λr d x.f (out t))` at t = ctor′ p gives `p[Y] u (λn.f (out (ctor′ p)))`, which loses the branch variable n. This example concerns that particular attempted decoder. The next argument treats all decoders for this constructor.

### A sharper boundary for a layer used at its answer type

**Ordinary proof.** The alternate constructor above also fails, for a different reason. Here is a uniform reduction that explains which input would have to change. It uses the probe lemma of §4, independently of the sign condition.

Take any closed Q and N=N(Q). Write z for the canonical base `ΛA.λb l.b`. Fix a closed reader program d:∀A.N→A→K(A)→N→Q. With n,A,b,l in scope write d₀ = d[A] n b l. For each fixed positive integer m allow m calls to l on the same reader. The innermost call may change the inputs of x arbitrarily.

```text
r₀ x   = x[A] B(n,A,b,l,x) H(n,A,b,l,x)       B:A, H:K(A)
rᵢ₊₁ x = l[N] rᵢ d₀ x
s n[A] b l = rₘ n
c p[A] b l = p[A] b (λn.s n[A] b l)
enc n = d[N] n z (ΛX.λr d′ y.z) n .
```

All programs are closed after abstraction of the indicated arguments. Each of the three successful case examples has m=1 or 2 and d₀ constantly stop. Suppose there is a closed decoder dec:N→G(N) with **dec (c p) = p** on the variable p. Then there is a closed ψ:Q→N with **ψ (enc n) = n** on the variable n. In particular if d₀ ignores A,b,l and is given by `λx.e n x` with e closed, the condition on the diagonal `e n n` is also sufficient.

**Force one handler independent of n.** Open dec t[A] b f at fresh t:N, A, b:A, f:N→A. Its head must be t, as b and f cannot become p. After substituting c p, the first instance of t becomes the first instance of the neutral p. Matching p[A] b f forces that instance to be A with no further eliminations after the base and handler. Thus the body is t[A] u L. With c p substituted, the base agrees with b and the last argument agrees with f. Apply this latter equality to a fresh n, then substitute the zero layer for p. Since c on that layer gives z, we get

```text
s n[A] b L₀ = f n                     L₀ = L[z/t] : K(A).
```

Crucially L₀ has only A,b,f available. This reasoning would not follow from checking c on each closed injection separately.

**Eliminate the calls.** Use a binary test with identical names A,b,f,n on the two sides. Make n a probe of the closed type N as in §4, with fresh atoms disjoint from A. Make b and failed probe spines inert on the left, including all their further eliminations. At A allow the comparison at A,A imposing only that left f n forces right f n, and total at A,N. At family atoms use §4. At every other type allow all comparisons containing the inert pairs. Then n relates to itself and pins the right value at N. Therefore f relates to itself at the constrained answer, and L₀ relates to itself by typing.

At the compound hidden type N,N use the relation J that admits any right term exactly for left inputs v equal to n or inert. For every such v, the pair (v,n) is related in the **structural** interpretation of N by §4 or inertness. In a second assignment use total at A,N. Send b to z and compare L₀ to the constant handler returning z, valid since its answer test is total. By typing the closed d we have

```text
d[A] n b L₀ v   related at Q to   enc n        whenever J(v,y).
```

This uses the structural pair (v,n), independently of y. Both assignments use the same policy. Hence d₀ on the left, at l=L₀, compares to the constant enc n for the hidden relation J.

Define on the right in context A,b,f and w:Q
```text
a₀(w) = b
aᵢ₊₁(w) = L₀[N] (λ_:N.aᵢ(w)) (λ_:N.w) z .
```

On the left also put l=L₀. For each i, rᵢ compares on J to the constant aᵢ(enc n). For i=0 its result on n has head n, and on an inert v remains inert. Neither can give f n. For the step apply the self-comparison of L₀ to the preceding call comparison, the reader comparison, and (v,z) in J. This proves the induction. At i=m and v=n the constrained output forces aₘ(enc n) = f n. Set A=N, b=z and f=id, and abstract w in aₘ(w) to get the required closed ψ.

**Converse in the stated subfamily.** Given ψ (e n n) = n, define
```text
dec t[A] b f = t[A] b (ΛX.λr d′ y.f (ψ (d′ y))) .
```
At c p the outermost call immediately gives p[A] b (λn.f (ψ (e n n))). This is p[A] b f and η finishes. Both directions use only the single open cancellation, with no reverse composite assumed.

For a constant stop payload the necessary composite would be a closed term equal to the fresh n. This is impossible by normal forms. A full rule would give such an open decoder by [C025](../../research/claims/C025.md), so it too is excluded for these particular pointwise constructors. This result leaves arbitrary constructors at N(S) open. A useful next test is whether N(S) itself can be sent into S with an open left inverse, which would enable the pointwise Scott retraction by changing the payload. That retraction alone would still leave the recursive map to be supplied.

## Route before implementation

Fix the [two open equations](../../research/claims/C021.md). Replace the words W in the [direct-call proof](direct-call.md) by Q. Begin at all closed Q = ∀B.U(B) with U built from B by arrows of arbitrary order. Try the full [C022 grammar](../../research/claims/C022.md), allowing P(V) = ∀C.C→V with C fresh. Separate the assumptions on Q needed for each argument. Test both directions of any proposed transfer.

1. Replace the two word letters by fresh variables at the input types of the Church reader. Test at a fresh answer atom. Can the open syntax force equality of whole higher-order arguments? Try a family of probes indexed by their types. Add independent fresh atoms and seeds for P.
2. To restore the missing answer test, inspect the generic reader body before specializing its result to A. At higher order use induction on all the simple arguments of a neutral head. Under P, a hidden atom can be supplied to k. Test the **function** argument of k on a new variable. Seek a simultaneous exclusion of that application and of k with that function.
3. Falsify deleting a hidden type in a negative occurrence of P. For example an open reader can ask a P argument for the deleted type. Instead retain a total choice at **every** type. Give the distinguished k application a fresh call variable. Distinguish that call on a second point chosen after the evidence of failure. Check every possible hidden type, including the answer atom and compound types containing the fresh point.
4. Compare the two calls of a single handler directly under one binary policy containing all the required choices. Use the earlier formal endpoint with the reader itself as answer in context p:P(O). Check the other possible outer heads for the new N(Q). Look for a larger stable class or a concrete failure at the boundary.
5. Check higher-order, quantified, changed-carrier and excluded examples. Use one Lean worker, check the exact statements, axiom sets and fresh replay. Keep ordinary arguments, conditional checks and concrete inputs distinct. Exhausted bounds are UNKNOWN.

## Negative result and scope

**Ordinary proof, for review.** The exclusion extends to all arrows over one Church answer variable, to every reader of [C022](../../research/claims/C022.md), and further. The simplest version through C022 uses §§1–3 up to the extension heading, then §§4–6. The additional negative-binder argument and §7 give further classes for review. The proof factors into three results of different scope. Sections 1–5 use explicit System F with open term and type βη. Section 6 has a separate Lean proof.

```text
O = ∀Z.Z       P(V) = ∀Z.Z→V (fresh Z)        E = P(O)→O
K(A) = ∀X.(X→A)→(X→Q)→X→A                     Q closed
N = N(Q) = ∀A.A→K(A)→A

z:N           s:N→N           h:E→(N→E)→N→E     closed programs
h a f z = a                   h a f (s n) = f n
```

The variables a:E, f:N→E and n:N are distinct. For the family below no such triple exists. Even the successor law alone is impossible if the open normal body has head l,

```text
s n[B] u l = l[V] R₀ D₀ y₀                                 (1)
```

for fresh B, u:B, l:K(B). Here V is any type in B and the arguments have types V→B, V→Q, V respectively. This includes a direct call at V=N with y₀=n, arbitrary child-dependent inputs, and any number of nested calls. The other heads are u and n. The base head makes s constant and the child head contradicts the two laws by [the head argument](direct-call.md#claim). The latter needs both laws.

| Part | Range of Q |
| --- | --- |
| Extract two applications of a single handler, §§2–3 | Two stated unary properties. Proved here for the family below |
| Convert those applications into cases on Q, §§4–5 | **Any** closed System F type. No inhabitant, order or variance assumption |
| Exclude cases on Q with answer Q, §6 | A larger grammar with a sign condition alone |

Thus no full open recursor for [the natural-number operator G](../../sources/stream.md) can use these carriers. Specializing the result to E, use the base a and the child map f, ignoring the recursive result where appropriate. This implication is one way. Neither a case operator nor a changed carrier would by itself supply both maps at the required carrier. [Problem 17](../../research/problem.md) remains open here.

### Which readers?

Write Q = ∀D.U. Call D the answer name and the other bound type variables private. In a type T, walk through arrow **results** and universal bodies until reaching an atom. Write T ↓ C if it is C, free in T. All binders use fresh names. For the full range see the [extension across a negative quantifier](#extension-across-a-negative-quantifier) and the [additional argument in §7](#a-repair-using-the-support-of-the-argument). The following starting grammar checks U starting at +, with empty lists Γ and Δ. Γ records private names introduced at +. Δ records the current names introduced at −. A negative argument in the first line starts with empty Δ.

```text
U⁺(Γ)    ::= D | U⁻(Γ,∅) → U⁺(Γ) | ∀C.U⁺(Γ,C)   | T → U⁺(Γ)    if T ↓ C and C ∈ Γ
U⁻(Γ,Δ)  ::= D | U⁺(Γ) → U⁻(Γ,Δ) | ∀C.U⁻(Γ,Δ,C) | T → U⁻(Γ,Δ)  if T ↓ C and C ∈ Δ
```

The free type names in each production must be among D and the lists shown. The last alternative on each line permits **any** well-formed T with the specified end. We call this an opaque input. In particular, in the second line a U⁺ argument is independent of Δ. This last restriction matters for a substitution in §3. No restriction applies to type applications in candidate programs.

* All arrows over D work. For example take `((D→D)→D)→D→D`, or iterate the higher-order domain any finite number of times.
* In either sign, P(V) adds a fresh C and one opaque input C. The continuation V is independent of C. Hence arbitrary nesting and polarity of P work.
* The grammar also accepts `∀C.((∀R.(R→D)→C)→D→D)` and `∀C.((C→D)→D)→D`. In the second example the private argument is two more arrow domains down. In the first, the opaque input has its own quantifier and may use D.
* It accepts `(∀C.(D→C)→C→D)→D` with a negative quantifier. The starting grammar misses `(∀C.((C→D)→D)→D)→D`. The [extension in §3](#extension-across-a-negative-quantifier) also excludes N(Q) in this case.

## 1. Interpretations and a simpler test for U

Use [the open syntax construction](direct-call.md#1-open-terms-and-choices) and [the normal-form conventions](../../notes/child-transform.md#normal-forms-used-below). All terms use finite support in the specified contexts of available names. Arrow tests range over admitted inputs. Universal tests range over allowed pairs of an ambient type and a set of its terms. A binary test instead uses a pair of types and a relation. Type variables in a source derivation are assigned **choices**, so two variables specialized to the same type can have different tests. Choices must admit specified inert neutrals, stable under further eliminations. Binary choices admit every pair with inert left side. Restrictions beyond this rule are only on atomic types (on the left for binary tests). Thus every interpreted type is allowed. The usual type substitution identity and induction on typing apply as proved in the linked construction. Inertness and all tests are on conversion classes.

At an atom use β-normal η-long forms to compare neutral heads, type arguments and term arguments. A neutral substituted into a long form cannot start a β-redex if we use its neutral representative first, then expand η. If used, its head survives. In particular substitution at an atom retains the entire inserted term as a subterm. Fresh bound names cannot be identified with free names.

All **unary** policies below admit the total set at every type. Simplify the reader body test as follows. Keep the assignment of D. At every inner universal use all types, but only the total set at each. At each opaque input accept every well-typed term. To justify the last rule, if T ↓ C and the assignment to C is total, every typed term passes T. At C this is the assignment. At an arrow, apply the induction hypothesis to the result for each input. At a universal, rename the binder apart from C and apply the induction hypothesis under each extension. This proof also works for pairs, without any assumption on the paired input types inside T. The simplified test depends only on the answer choice and the underlying types of the private variables.

**Comparison.** In the positive direction the simplified test implies the ordinary test on U⁺ with Γ arbitrary. In the negative direction the ordinary test implies the simplified test on U⁻ with Γ arbitrary and Δ total. Prove both together. At an arrow, reverse the direction for the input. An opaque input at + only needs inclusion in the set of all terms. At − the ordinary input is total by Δ. At a positive universal take any ordinary choice. At a negative universal specialize the ordinary test to total. At D the tests coincide.

The reverse inclusions hold with Γ total and Δ arbitrary. The same induction now picks total for positive universals and arbitrary choices for negative ones. Equivalently, for either desired inclusion at the root, a private name is fixed to total if we used its ordinary universal by specializing to total. Where we must send **all** inputs to an ordinary opaque domain, the even number of arrow-domain crossings since that binder guarantees precisely this case. This proof also works with Δ retained across further crossings, provided each opaque input is taken in the same sign as its binder.

Consequently the tests agree at a whole U for every answer choice. We also need one stronger contextual fact. At U⁻(Γ,∅), ordinary membership implies simplified membership **whatever** the assigned choices for Γ. This holds even when their underlying types are compound or coincide with the answer type.


## 2. Extract two calls

Use distinct atoms A,Z,Xᵢ for i natural, with the following ambient variables. The index j also ranges over the natural numbers.

```text
a:E   f:N→E   n:N   p:P(O)   b:A   k:K(A)
xᵢ:Xᵢ   wᵢ:Q   rᵢ:Xᵢ→A   zᵢⱼ:Xᵢ

t = n[A] b k                 gᵢ = k[Xᵢ] rᵢ (λ_:Xᵢ.wᵢ) xᵢ           e = (f n p)[Z]
```

Take as inert the heads a,p,wᵢ, the terms n[B] for B different from A, the terms f v for v different from n, and (f v d)[B] for any v,d with B different from Z. Include their further eliminations. All equality and inequality here use conversion. At A let S omit only t and Sᵢ omit only t and gᵢ. At Z let U omit only e.

| Policy | Choices at A | At Z | At the selected Xᵢ |
| --- | --- | --- | --- |
| Full | total, S, all Sⱼ | total, U | all |
| Reduced | total, all Sⱼ | total, U | all |
| Third, after selecting i,j | total, T, T₀ | total | total |

Here “all” means every set containing the inert terms. Use all choices everywhere else, including compound types containing these atoms. In the third test put X=Xᵢ, x=xᵢ, w=wᵢ, r=rᵢ, g=gᵢ, z*=zᵢⱼ. T omits g and r z*, and T₀ omits only r z*.

We use precisely two reader properties, proved in §3.

1. Every ambient q:Q admitted by the reduced test is admitted by the full test.
2. Every ambient q:Q is admitted by every third test.

**First call.** In the full test k passes K at S by its head. In both full and reduced it fails at every Sᵢ. Take the total choice at Xᵢ. Every rᵢ v avoids t and gᵢ, wᵢ is inert, and the result gᵢ is forbidden. Hence n fails in full at A,S,b,k but passes in reduced. A result of n at A cannot be gᵢ, and matching t requires exactly k. Other instances are inert.

In full, f passes N→E since n fails. The variables a,p pass. If s n passed, typing h and applying its successor law at p and then Z,U would admit e. Thus s n fails. In reduced, s n passes by typing s. At each retained answer choice, full membership of a handler implies reduced membership. Indeed for each reduced hidden choice its call and input tests are unchanged, and each admitted value of the reader passes in full by property 1. Thus the failure of s n must use S. Some ambient u:A and L:K(A) satisfy u ≠ t, L passes in full at S and, by (1),

```text
s n[A] u L = L[V] R₀ D₀ y₀ = t .                              (2)
```

The names on the right denote the specialized inputs. In particular V uses at most A as a free type name.

**Second call.** Select i with its entire group of names absent from u,L. Then u belongs to Sᵢ. In reduced, L must fail at Sᵢ, since s n passes. Hence for some choice (Y,H) in reduced and terms R:Y→A, d:Y→Q, y:Y,

```text
y ∈ H     R v ∈ Sᵢ and d v passes in reduced for each v ∈ H
L[Y] R d y ∈ {t,g} .
```

Full membership of L at S and property 1 exclude t. Now select z* fresh even for R,d,y **after** obtaining this witness. In particular R y ≠ r z*.

In the third test, k passes K at T. It cannot return r z*. To return g would require instance X and call r. The only choice at X is total and r fails on z*. At A the child n cannot return either forbidden head, and elsewhere it passes by inertness. Also f passes even on n, since Z now has only the total choice. Type L at A,T. The remaining free variables pass by inertness, by their heads at A, or by taking total for the other X indices. In particular no free r of index i is needed. Thus **L passes K at T**.

Suppose Y ≠ X. Keep the term y and replace H by an allowed third choice H′ on Y such that R takes H′ into T. Property 2 handles d even on new inputs.

* If Y is neither A nor Z, intersect H with the inputs v for which R v ≠ r z*. This retains y. It retains every required inert v, even at a compound Y. If R ignores its input use R y. Otherwise the head of a substituted inert neutral survives, and neither r nor z* is such a head.
* At Z use total. R cannot hit r z* since its argument, if used, would survive as a Z subterm. The only possibly new input is e, absent from g.
* At A use T if y ≠ g and T₀ if y = g. Both retain y. Only the hidden choice changes. The answer choice for L is always T, so g remains forbidden. If R uses its argument and returns r z*, that argument has to be r z* itself, the only A subterm. Both choices exclude it. Any newly admitted input is t or some gₕ different from g. In the T₀ case H already contained g. None of these new inputs occurs in g. In the long expansion of r inside g the argument is a **bound** variable, never z*. As at Z, a constant result is handled by R y.

This contradicts the observed g. We have proved

```text
L[X] R d y = g                  R y ≠ g .                       (3)
```

The quantifiers matter. L is fixed before X, r, x and w are selected. The point z* is selected later still. We used typing of L alone in the third test. Its supplied arguments may contain the entire selected group.

### Why a change from the word proof is needed

Deleting the choice of X altogether as in [the earlier test](direct-call.md#the-hidden-type-must-be-x) loses property 2. Use Q = ∀D.P(D)→D and q = ΛD.λj:P(D).j[X] x. With the old g = k[X] (λ_.b) (λ_.w) x, take j = ΛC.λu:C.k[C] (λ_.b) (λ_.w) u. At A with g forbidden, j passes P(A) if X is deleted. But q[A] j returns g. This refutes that test. The new proof keeps a total choice at X and separates the call r at a second point.


## 3. Prove the reader properties

Open a long normal q:Q at a fresh answer name D. Use the simplified test of §1. Each retained answer choice has exactly the same simplified test in full and reduced. For property 1 it suffices to pass the test at D assigned A,S. For property 2 fix any answer choice in the third test.

### Induction on the generic term

Check a positive term **before** substituting for D or the private type names. The context may contain these additional variables.

* Ordinary bound arguments j of negative shapes U⁻(Γ,∅), with substitutions of the indicated specialized types passing their simplified tests.
* Opaque variables whose declared result path ends at a private type name introduced on the positive path. Substitute any typed terms for these variables.

At an arrow introduce the corresponding variable and take any allowed argument. At a universal introduce a fresh private type name and specialize it to any type. At D the term is neutral. For a head j use the simplified membership of its replacement. Traverse its spine. A negative universal can be instantiated at **any** type, including one containing D. An opaque argument is already admitted. An ordinary argument has positive shape independent of the types chosen at the negative universals. Check it recursively by the same induction on its strictly smaller original long form. This handles quantification inside arguments and arrows of arbitrary order. It makes no descent on instantiated types or normal forms of substitutions.

An opaque variable cannot head a result at the generic D. Its path terminates at a distinct atom. Neither can b,k,xᵢ,rᵢ,zᵢⱼ. Ambient heads a,p,wᵢ are inert. In the third test a head n is inert unless its first instance becomes A. Then it ends at A and cannot return g or r z*. A head f has reached its final type application. It is inert unless that instance is Z, where the only set is total. This proves property 2. For property 1 the sole remaining risk is the exact spine n[D] u J becoming t. At generic result D, spelling the two term arguments without further eliminations forces the first instance D. Thus J:K(D) must specialize to k. This is a subterm of the unrestricted program. Its type is outside the grammar. In particular the private X occurs at both signs in K(D). We open J separately.

### The handler cannot specialize to k

Fix any such occurrence of J and the finite substitutions made so far. Open its long form at a further fresh atom Y with

```text
v:Y→D       m:Y→Q       y:Y .
```

If the specialization were k, the body at D would specialize to k[Y] v m y. After D becomes A, add Y,v:Y→A,m:Y→Q,y:Y and a further free point z′:Y to the ambient context. They are all fresh for the substitutions. In an auxiliary unary test allow only total at Y. At Z allow only total as well. At A allow total and the set S′ excluding

```text
v z′               and every k[Y] v d₁ y₁ .
```

Use all choices elsewhere. Retain the inert terms of §2 and add head m with its further eliminations. In particular v and k are not inert.

**Recheck the old arguments.** Every variable of the old ambient context passes with A assigned S′ and all other old atoms assigned total. The only delicate variable is k. To return a forbidden k term it would need instance Y and call v, impossible at z′. The child n cannot give either forbidden head. The final Z instance of f faces only total. All rᵢ return their own heads. Consequently every actual replacement of j chosen before opening J passes at its own specialized type by typing. This assertion uses its derivation as an ambient term, without changing the replacement.

For clarity, interpret each earlier private type by the interpretation of the actual type substituted for it under these assignments. The type substitution identity gives ordinary membership at U⁻(Γ,∅), with D assigned S′ and Γ assigned those possibly non-total interpretations. The contextual inclusion of §1 gives the needed simplified membership. No assumption that an old argument preserves an arbitrary smaller set is involved. The independence from Δ ensures this assertion also applies to variables introduced while checking arguments to other j's.

**Recheck the body.** Repeat the generic induction, now with answer A,S′. This is a separate induction with no recursive insertion step. All old ambient heads possible at D avoid the exclusions, as does m. The new y cannot head D. The one new possibility is v u′ with u′:Y. In the original long form a result at Y can have head y or one of a,p,n,f,wᵢ,m. The latter retain their neutral heads. A j ends at D and every opaque variable ends at a private name distinct from Y. Private binders introduced below this point are renamed apart from Y, even when later specialized to Y. An opaque substitution might reduce when used. Here it never occupies the head position in the original term of type Y. All possible heads at Y are unchanged variables, and reducing their arguments cannot replace the head. Thus u′ cannot specialize to z′. This proves membership at S′, excluding k[Y] v m y as required.

The argument tests J on fresh inputs **after** the substitutions. It never requires the displayed v to pass Y→A in that test. This proves property 1.


### Extension across a negative quantifier

We now remove the independence condition on ordinary arguments in the second line of the grammar. This step needs its own proof. An example in §7 shows why simply dropping the condition in the induction would be invalid.

Use one answer D. Give the root sign +, flip at every ordinary arrow domain and preserve sign at the result and under a quantifier. Every ordinary node ends at D. An arrow can instead have an opaque domain T ending at a private variable C precisely when the arrow and the binder of C have the **same** sign. Stop the grammar check at such a T. This is the **sign condition**. Equivalently each private terminal is an odd number of arrow domains below its binder. The terminal here refers only to the end of an opaque input, ignoring the inside of that input.

For the N(Q) conclusion use one further condition on dependencies inside opaque types. Group negative binders on a single result path together. A new group starts when we enter a negative ordinary argument from a positive node. All universals reached along that negative path by following results are in that group, even with intervening arrows. In an opaque input T ending at C, consider any free name B bound by a negative group **other than the group of C** (all negative groups if C is positive). Require each occurrence of B in T to be negative relative to its binder, counting **all** arrow domains, including the one leading into T. There is no such requirement on D, positive private names or members of the terminal's own group.

This includes the earlier grammar. A negative group in that grammar cannot enter an ordinary argument on its path. It also covers the whole sign condition when opaque inputs are single atoms. In particular it covers `(∀C.((C→D)→D)→D)→D` as a body, including as a subexpression with further arrows. Condition 2 of §2 and the agreement of tests in §1 work under the sign condition alone. In the generic induction the negative private names can now denote arbitrary type expressions chosen by a negative head. Opaque variables **introduced** in a positive term still end at distinct generic atoms from positive binders. Ordinary variables still end at D. It is the second check of a substituted argument at S′ in property 1 that requires a repair.

#### A substitution on arguments

Write δ(T) = (p[I] id)[T] as in §5. It is inert in the unary tests. For a set M of already instantiated negative names define a typed operation on a term u of a shape W, denoted by [u]ₘ below. Use the shape **before** substituting types for these names. The operation uses their actual types in all term annotations.

```text
D                        [u]ₘ = u
∀C.V                     [u]ₘ = ΛC.[u[C]]ₘ
V→W, ordinary            [u]ₘ = λx:V.[u ([x]ₘ)]ₘ
T→W, opaque ending C     [u]ₘ = λx:T.[u e]ₘ
                         e = δ(T) if C ∈ M, and e = x otherwise .
```

**Typing and composition.** For any type substitution θ on the free names of W, the operation maps a term at Wθ to one at Wθ. All terms may use p. It commutes with further capture-avoiding type substitutions, leaving the marked positions in the original shape fixed. For sets M,L of free negative names, [[u]ₘ]ₗ = [u]ₘ∪ₗ by βη. The empty set gives identity.

Prove these claims simultaneously by induction on W. D is immediate. At a universal choose its binder fresh for the maps, p and all free names in use. Apply induction under the extended substitution, and contract the inner type β in the composition. The binder does not enter M or L. We are only changing positions associated with **already opened** names. At an ordinary arrow, induction types [x]ₘ at Vθ and then the applied result at Wθ. After one term β the input in the composition is [[x]ₗ]ₘ and the output uses the opposite order. Both yield the same union. At an opaque arrow, δ(Tθ) has type Tθ by instantiation of p[I] id:O and commutes with type substitution because p and I have closed types. In the composite the inner function either ignores its argument or uses the outer replacement. Hence either mark gives δ(Tθ). With no marks, term and type η remove precisely the introduced binders. Congruence gives the claims for terms modulo conversion.

The operation is part of the proof about arguments. No restriction or extra primitive is added to the language.

There are two comparisons.

**Unary comparison.** At a negative ordinary node let M include all the free negative private names in its shape. Any ambient term u there passing the ordinary test at arbitrary assignments of the private types gives [u]ₘ passing the simplified test. Use the two simultaneous directions of §1, applying the operation to the term on the premise side in the conclusion. In a negative node send ordinary to simplified, and at a positive node send simplified to ordinary. For each internal negative binder and each ambient type required by the simplified target, select the total choice in the ordinary source. This is why these binders need no new mark. For a negative opaque input ending at an earlier negative name we now supply the inert δ(T), so no totality of that earlier assignment is needed. For an internal negative name we have total. Positive opaque inputs go into an unrestricted simplified domain. Ordinary domains use the opposite implication on the argument, exactly the inner operation in the arrow clause. Positive universals take arbitrary choices, and the answer assignment agrees.

**Binary comparison.** We require a test in which every old ambient term relates to itself by typing and a left answer t forces the identical right t. Furthermore a newly instantiated negative group must be allowed the **total** relation at each of its actual types. Here is such a test.

Use the fresh atoms and probes of §4, adding A as an allowed free name in probe types and b,k as probes. Keep **only** the fresh atoms as legal type arguments on clean spines. In particular n is not a probe, and here none of the wᵢ is designated as a probe. At fresh atoms use the test in §4. At A allow both total at A,A and a relation at A,A requiring identical right terms on clean left terms and on t. All other left terms there impose no condition. Take the old heads except b,k,n as inert, also n[B] for B different from A, and failed probe spines. At other types allow all comparisons admitting inert pairs.

For each use, fix the finite terms, substitutions and the actual types selected on the negative spine **first**. Choose the whole new family disjoint from this support. The proof of §4 works at types over the fresh atoms and A, with A assigned the constrained comparison. Its atomic step uses only the constraint on clean terms. A probe instantiated at A has failed the clean condition, so the extra total choice at A does not affect the universal step. Thus b and k are each self-related and each forces its own right value. Now n relates to itself. At A the only constrained output of n is t, whose base and handler force b and k on the right. All other instances are inert. **Self-comparison of old terms.** Give A the constrained assignment, every other old type name its total comparison with itself, and every old term variable its own value on both sides. The cases for b,k,n have just been checked. The other old variables qualify by inertness at their entire types. By induction on typing (§1), every old term u, including an arbitrary witness j₀ to a simplified arrow test, relates to itself at the interpretation of its actual type. Cleanliness of u is unnecessary. If a private name had been specialized to τ, type substitution gives that same comparison with the private name assigned the interpretation of τ. Even for τ=A this is a separate slot. A new private instantiation at τ can instead select total at τ,τ. This is allowed at A, at all other old atoms, and at every compound type. No choice of total at a fresh probe atom is required or permitted.

Suppose a negative head is being used and M is the **new** group of private names instantiated along its spine. At an ordinary positive argument V to this head, let a be any old ambient term at the actual type of V. Then
```text
               a   relates to   [a]ₘ   at V
```
with the private names in M assigned total at their actual types. Other free names have the interpretations of their actual types. To prove this, begin with (a,a) from typing and type substitution before the change to total. Transfer pairs from old to new at positive nodes and from new to old at negative nodes, applying the operation to the right member. The direction reverses in an ordinary domain. At a universal take exactly the same test on both sides of the implication, and at D nothing changes.

At an opaque domain ending in M the arrow node is negative. Given old related inputs, the left input and right δ(T) qualify for the new domain since it ends at total. In every other opaque domain the operation is identity on the input. The required inclusion for that domain follows from the additional occurrence condition above. Indeed each name in M occurs positively relative to V, since V is one arrow domain below that negative group along its result path. Replacing its relation by total enlarges it. An arrow reverses inclusion in its domain and preserves it in its result. Under any universal use the very same test on both sides. More precisely, for any type expression with all occurrences of the changed names positive, the old relation is included in the new one. If all are negative the inclusion reverses. Prove these two statements together. At a changed variable use the assumed inclusion, and at an unchanged variable use equality. At an arrow the input implication has the opposite direction, so the hypothesis for its domain sends each tested input pair to the comparison needed by the original function. Apply the hypothesis for the result in the original direction. At a universal extend both assignments by the same arbitrary allowed comparison and use the hypothesis for the body. This proof works inside arbitrary T, including alternating domains and quantifiers. This is the **only** use of the additional occurrence condition. Section 7 dispenses with it for a class of whole arguments by a different proof. For an opaque argument supplied directly on the negative spine, the new domain is either total, or the same variance argument gives inclusion from old to new. In the latter case the occurrences are positive relative to that argument.

#### Descent in the original term

To prove property 1 at S, strengthen the induction at a generic positive term a. Prove that its specialized value with the operation for **all previous negative groups in its shape** passes the simplified test. On each path retain the original shape with the chosen type substitutions. At an ordinary lambda binder, choose any j₀ passing the simplified domain test. The actual substitution for its bound variable is j₀ with the operation for all earlier negative groups. This follows from the ordinary arrow clause. At a positive opaque lambda the argument is unmodified. At a positive universal take any type. The root has no earlier groups.

At D, the case of head n uses the same argument about J as before. In the auxiliary test, first use typing of the old terms j₀ at their actual types, then the **unary comparison** to obtain the simplified test for the actual substitutions. In the separate induction inside J we need only simplified membership, so the original direct argument works even as negative names are instantiated. No second appeal to property 1 occurs.

For a head j, unfold its substitution. We are applying j₀ to its spine. At each ordinary input a the earlier operation is already present, by the arrow clause. Suppose the result were t. Use the self-comparison of j₀ just proved, choosing total at every instance of the new group M. These types were chosen in the old ambient context, **before** the fresh probe family. At each ordinary input use the binary comparison on the actual input with its earlier operation already applied. For an opaque input use its self-comparison as described above. The result on the right must still be t. But its ordinary inputs now carry the operation for the union of earlier groups and M. Each passes the simplified test by induction on the strictly smaller original argument. Opaque inputs need only be typed. This contradicts simplified membership of j₀ at S.

Thus the descent is on the original long form throughout, even though the inserted terms may be larger. Only the names in scope at an argument matter. If a type chosen at a negative universal already contains D or a previous name, the comparison changes the **new source name's** relation at that whole type. It never changes the prior assignments. The remaining heads and property 2 use the earlier argument unchanged. This completes the extended extraction.

## 4. Recover a variable at any closed System F type

The remaining transfer uses **no** grammar of Q. First isolate a property of binary tests. In the data comparison below we have one distinguished free w:Q on both sides. We need it to be related to itself, and we need every term on the right related to w to equal w. Reading only a closed list of examples would give neither conclusion.

Add an infinite family of new atoms on both sides. At every type whose free type names are in this family, including closed types, add infinitely many fresh variables of that type on both sides. Call these probes. Also count the distinguished w as a probe. Use these common names only for the comparison. Call a neutral clean if it has a probe head and every elimination on its spine is either

* instantiation at a single family atom, or
* application to a single probe variable, up to η.

An empty spine qualifies. A failed condition on a probe spine persists under further eliminations, by injectivity of neutral spines modulo βη. Make all such failed probe spines inert. Other inert heads used below are disjoint from probes.

At each left family atom B allow only the same atom B on the right and exactly the relation

```text
if the left term is clean, the right term is equal to it .
```

All clean terms can be written on both sides. Use the **structurally interpreted** relation at T over the family, assigning the indicated tests to its free atoms. We make no claim for an arbitrary allowed relation chosen directly at a compound T. For every clean c:T,

1. c relates to itself.
2. If c relates to d:T, then d = c.

Use simultaneous induction on the number of nodes of T. At an atom both assertions are the test.

* At an arrow, for 1 take any related inputs. If the left input is not a single probe, the new spine is inert. Otherwise 2 on the domain forces the same right input, and 1 on the result applies. For 2 take a fresh probe of the domain type. It relates to itself by 1 on the domain. Apply 2 on the result and abstract the fresh variable using η.
* At a universal, for 1 consider any allowed type comparison. If the left type is not a family atom the new spine is inert, even at a compound type containing such atoms. Otherwise both the type and the relation are forced. Use 1 on the body instantiated at that atom. For 2 instantiate at a family atom fresh for c,d,T and their finite supporting contexts. Apply 2 on the result, generalize over that atom and use type η. In both cases replacing a bound variable by an **atom** makes the resulting type strictly smaller than the universal. Its interpretation agrees by type substitution.

The fresh names can be abstracted because unused names may be dropped from the ambient context first. Thus both conclusions hold for w at Q. The proof is compatible with other restrictions at atoms outside the family provided all inert pairs remain admitted.

## 5. Transfer to cases on Q

Write I = ∀B.B→B and id = ΛB.λx:B.x. Keep p:P(O) free. There is a term δ = (p[I] id)[Q] of type Q in this context. Even an uninhabited closed Q is allowed. On the right use a new F:Q→A and define

```text
c[B] u l = u      (c:N)                 k_F[Y] h₁ d₁ y₁ = F (d₁ y₁) .
```

In L keep A,b,p. Send n to c, k to k_F, Z and every Xₕ to N, every xₕ and zₕⱼ to c, rₕ to the constant b and wₕ to δ. Send a to λq:P(O).q[I] id and f to the corresponding constant function. Call the result L′. It has at most A,b,p,F free. The distinguished group is absent in L.

A second substitution, denoted by a bar, instead sends A to N, b to c, and k and every rₕ to constant handlers or functions returning c. Use these substitutions simultaneously on the union of the finite supports of L and both sets of arguments in (2) and (3). They cover every available free name in §2, including types without a closed inhabitant since δ(T) is available in context p. Thus no assumption of closed inhabitants is implicit. The comparison probes of §4 are added afterwards. In the data comparison alone keep the selected w on the right of the barred substitution. We prove the following equations with exactly the same L′.

```text
L′[N] (λ_:N.b) (λ_:N.q₀) c = b            q₀ = (bar D₀) (bar y₀)
L′[N] (λ_:N.b) (λ_:N.q₁) c = F w          q₁ = (bar d) c
```

**Stop.** On the left take as inert heads a,p,f,xₕ,zₕⱼ,rₕ,wₕ and instances n[B] for B different from A, with further eliminations. At left A allow only the following two choices.

* At A,A require right b if the left is b or t, with no other constraint.
* At A,N allow the total relation.

Elsewhere use all relations admitting inert pairs. With the first A choice, L corresponds to L′ by typing. The handler k never produces b or t. For n,c the sole constrained result of n is t, forcing left base b and hence right base b, which c returns. All remaining free variables qualify directly.

With the second A choice, all variables of D₀,y₀ relate to their barred replacements. Use total also at Z,N and all Xₕ,N. Distinguish the two relations
```text
Iᵥ : V × (bar V) → Prop       interpretation of V under the second assignment
Jᵥ : V × N → Prop             Jᵥ(v,r) iff Iᵥ(v, bar y₀), for every r:N .
```
These are relations on terms at the displayed types. Jᵥ ignores r entirely. An inert v relates by Iᵥ to every term of bar V. Thus Jᵥ contains every required inert pair. For compound V this suffices. For V=A it is the allowed total relation, and V has no other possible atomic value.

Use Jᵥ for L at V,N. Typing gives Iᵥ(y₀, bar y₀), hence Jᵥ(y₀,c). R₀ corresponds to the constant b since right b is always allowed at A,A. For each Jᵥ(v,r) apply the typing comparison of D₀ to the **Iᵥ** pair (v, bar y₀). Thus D₀ v relates at Q to (bar D₀) (bar y₀), which is (λ_:N.q₀) r. Q is closed, so the comparison is independent of the assignment. For example V=A→A gives bar y₀:N→N. Only the argument of bar D₀ needs that type. Apply the comparison of L and use (2).

**Data.** Use §4. Take also as inert the heads a,p,f,n, every rₕ,zₕⱼ and the xₕ,wₕ for h different from i. At left A allow the total relation at A,N and at A,A require only that g forces right F w. Outside A and the family atoms allow **all** relations containing inert pairs. In particular at X,N the same policy allows both total and the choice

```text
v relates to every right input precisely when R v ≠ g .
```

This contains every inert pair. If R ignores the input, use (3). Otherwise an inert left input would occur in the long form of g at X. The only free input there at X is x. Expansion of r introduces a bound variable. The constant reader body w has closed type Q and its η-expansion introduces no free X. No inert input can occur. This check includes the new failed probe spines.

By typing L corresponds to L′ at the first, constrained A,A comparison. To check k against k_F, a left output g forces hidden type X, call r, constant reader w and input x. The compared readers applied to the compared inputs now give w related to a right result at Q. By §4 that result is w, so k_F returns F w. This check works for **every** hidden comparison, even one with a different right type. It uses the supplied comparison of inputs, without asserting that x itself always has a partner.

For the actual call take the displayed restricted relation at X,N. It relates y to c and R to the constant b by (3) and its definition. To check d against the constant q₁, take the barred assignment with total at X,N and A,N. The variable w relates to itself by §4. By typing d v relates to q₁ at Q for **every** v:X, hence in particular on the restricted domain. Both choices are in the same policy, so this uses no monotonicity assumption on Q. Apply the comparison of L and use (3).

Thus q₀ has at most p free and q₁ has at most p,w free. Specialize A to Q and abstract the indicated variables to get

```text
push w  = q₁
H b F q = L′[N] (λ_:N.b) (λ_:N.q) c

H b F q₀ = b                         H b F (push w) = F w .       (4)
```

These are open equations with variables b:Q, F:Q→Q and w:Q in the one extra context p:P(O). The arity is H:Q→(Q→Q)→Q→Q. The first equation follows from the same assumed **successor** equation at N as the second. No assumption on z was used for head l.


## 6. Exclude (4)

[ReaderFamily.lean](../../formal/FrontierResearch/ChildTransform/ReaderFamily.lean) proves `noReaderCases` for **the sign condition alone**. Its conclusion is the negation of [Cases](../../formal/FrontierResearch/ChildTransform/Point.lean) with input and answer both Q = ∀D.U, for any extra term context, including [P(O)]. Here H, push and q₀ are represented by h,s,z of Cases. The terms in the open equations are lifted over the displayed variables. These are the two conversions in (4). Together with the preceding ordinary argument this proves the claimed exclusion at N(Q).

The following is a guide to that check.

1. In `Shape d p t`, d counts private binders inside the answer binder. It is the index of D. The bit p j says whether private binder j was introduced at the current sign. Ordinary domains flip all bits. A new binder gets true. An opaque domain may be any type ending at an index j below d with bit true. The rule does not inspect its own domains. Well-formedness of a reader used here follows from its typing, or can be imposed separately when generating examples.
2. `compare` checks the change of policy in the [finite-row model](../../formal/FrontierResearch/Positions/Relation.lean). Keep the answer assignments equal. At equal signs require total on the premise side, at opposite signs require total on the conclusion side. At a private universal specialize the premise to total at the same tag. At an opaque input the needed premise test is then total. This argument works for any two sets of allowed comparisons containing total at both tags. In particular `collapse` identifies each original body test with one using only total at every inner binder. Only the original policies are used for typing.
3. A row is the set of right values related to one left value. At the bit or total assignments there are finitely many rows. At arrows use [fewArrow](../../formal/FrontierResearch/Fibre/Rows.lean). After collapse an inner binder only intersects observations at two tags. This gives `rows`. To separate bottom at the answer, feed greatest values at arrow domains and the greatest tag at universals. They pass the simplified tests. The result path ends at the answer bit. This gives `separates`.
4. `joinTests` combines the smaller policy on the whole reader with the answer observation in the larger one. Apply it to the orbit from [Positions](../../formal/FrontierResearch/Positions/Bound.lean), starting at bottom and repeatedly applying the interpretation of push between masking and reading. Every orbit point relates to itself. Equal rows yield a related pair at different indices. The second equation of (4), with identity as F, reflects this relation one step back. Descent reaches bottom related to a positive iterate. Separation and monotonicity force push to send bottom to bottom. Now compare (4) with b bottom and F greatest. The second right side is greatest and the first is bottom, contradicting monotonicity. Extra variables were interpreted at bottom. No closed term at their types is needed.
5. `child` and `base` check the other two heads at the actual carrier N(Q) and answer E. In the child case the [semantic consequence of both equations](../../formal/FrontierResearch/Positions/Mask.lean) requires a nonempty value of s at bottom. But the child head evaluates to bottom even on three greatest inputs. Repeated detection contradicts this. For the base case the value of s at bottom and greatest agrees by extensionality. The second equation with the identity interpretation for f distinguishes the two. `stopSlice` checks just the change of right input type in §5 for abstract relations.

In particular the statements in this file do **not** assume a case operator on Q can be extracted. There is also no Lean derivation here of the open-normal-form arguments or of (4) from (1).

### Two ordinary corollaries

**Arbitrary closed result R.** Suppose the equations at the same z,s hold for a selector hᵣ with answer R. This would give the equations at E. Given o:O, form iᵣ(o):R by following the right spine of R. Abstract at every universal and arrow, ignore the term arguments, and at the final atom C use o[C]. Given p:P(O) and a fresh Z, observe R by instantiating **every** spine binder at Z and supplying δ(T) to each arrow of current domain T. R is closed, so the terminal atom was bound on that spine and becomes Z. The observation of iᵣ(o) reduces to o[Z]. Define

```text
h a f t = λp:P(O).ΛZ.observeₚ,ᶻ (hᵣ (iᵣ(a p)) (λn:N.iᵣ(f n p)) t) .
```

The two laws reduce to the required equations by β and the two η rules. The successor law transports by itself, leaving s unchanged. There is no need for a closed input of any arrow domain.

**Reader isomorphism.** Suppose i:Q→Q′ and j:Q′→Q are closed with both open composites equal to identity. Lift i to N(Q)→N(Q′) by feeding the original term a handler that postcomposes every reader with i. Lift j likewise. Their open composites cancel by the given laws under the reader lambdas and then η at the handlers and carriers. Thus any two cases can be transported by conjugating s, mapping z and precomposing the branch and scrutinee with the appropriate maps. This allows, for example, moving the terminal answer binder to the front past other universals and arrows whose domains do not use it. The maps for `∀C.C→∀D.D→D` in the controls permute these arguments to `∀D.∀C.C→D→D`. Both directions are used.

## 7. Boundaries and failed approaches

### A genuine obstacle under a negative binder

Take Q = ∀D.(∀C.((C→D)→D)→D)→D→D. Use

```text
V(D) = ∀T.(∀Y.(Y→D)→(Y→Q)→Y→T)→T
box[Y] v m y = ΛT.λk₁.k₁[Y] v m y      : V(D)
aᴰᵘ h = n[D] u (ΛY.λv m y.h (box[Y] v m y))
q[D] j u = j[V(D)] (aᴰᵘ) .
```

The input h has type V(D)→D. At D=A the particular h₀ = λc:V(A).c[A] k takes **every** ambient c into S. Indeed open c at a fresh T and a callback returning T. To obtain t the normal head must be n[T] with first term argument becoming b. That argument also has generic type T. Its possible heads are the callback, which specializes to k, and the old ambient heads a,p,n,f,wᵢ. None gives b. Nevertheless aᴬᵇ h₀ = t because the handler reconstructs k by η. This disproves the naive induction claiming that the supplied positive argument itself always passes S. It does not construct a polymorphic j that produces h₀ for this type choice.

In §3 the operation sends h to λ_:V(A).h δ(V(A)). With h₀ the rebuilt handler is now constant at δ(V(A))[A] k. It misses k. The protected binary comparison is why this modification is legitimate when testing the **whole application of j**. It does not assert equality of the two supplied arguments.

### Where the new comparison stops

A useful stress test Q★ has body
```text
(∀C. ((C→D)→D) → (∀B.((C→B)→B)→D) → D) → D → D .
```
Here C has a valid terminal on the first branch. In the second branch the opaque input T=(C→B)→B ends at B, but its C occurs four domains below the binder of C. The sign-only test accepts it. Lean proves `crossCases` on Q★. The variance argument for N(Q★) fails, and a separate argument below handles this example.

In fact the variance inclusion used in §3 fails here. Choose C=A and a fresh family atom B in the protected comparison. Let f₁:A→B, g₁:(A→B)→B, b′:A, e₁:B be fresh probes. Initially f₁ is related to itself. With the C slot changed to total, **no** probe of type A→B on the left can relate to anything on the right. Its two clean outputs on b and b′ would force different values at the same right input. Thus g₁ now relates at T to λ_:A→B.e₁. Any admitted left argument is not a probe, so that application of g₁ is inert. With the old test this fails on the pair f₁,f₁. Therefore the new domain need not be included in the old one. This is a counterexample to an inclusion used in the proof, leaving open the possibility of a more specific argument for terms arising in the old context.

A different boundary already fails the sign condition. For ∀D.∀C.(C→D)→C→D, Lean proves `mixedRejected`. Testing only total at the inner binder can lose information. At fresh atoms A,Y take j:∀C.(C→A)→C→A, h:Y→A and distinct y,y′:Y. At A exclude exactly h y′ and j[Y] h y, with these heads outside the inert set. With only total at each C, j passes. The sole bad j application needs h, which fails on y′. At Y allow also the singleton y, taking no inert requirements here. Then h passes on that input and j fails. This example concerns comparison of tests only.


### A repair using the support of the argument

The failed inclusion is stronger than the required comparison of an actual term. Here is a further ordinary extension. In the binary comparison of §3, exempt a **whole ordinary argument** on a negative spine from the extra occurrence check if it has shape

```text
V = ∀B.T₁→…→Tₘ→D                 Tᵢ ↓ B for every i .
```

The Tᵢ can otherwise be arbitrary and m can be zero. This suffices for the second branch of Q★, so **N(Q★) is excluded too**. The sign check and the Lean endpoint do not change.

We must compare an old ambient a:V (after all earlier substitutions and operations) with its modified value. Every opaque input ends at the new positive binder B, so the operation for the negative group is just η on V. We need (a,a) under the changed group assignments. It holds under the original assignments by typing. To test the new relation, let the two instances for B and all input pairs be given.

* If the left instance is not a family atom, total is allowed at the same pair of types. In the **original** comparison of a use that total choice for B. It admits all input pairs since each Tᵢ ends at B. The resulting A test is exactly the required one.
* If it is a family atom, the right instance must be the identical atom B. Open a there, using fresh variables xᵢ:Tᵢ before substituting the compared inputs. The only free probes of the old a are possibly b and k. No xᵢ can head the result at A since each ends at B. All other old heads except b,k,n impose no condition at A. A head b is fixed.
* A result with head k cannot be clean. Its first type would have to be a family atom. The only one in the opened syntax is B. Its call argument would have to be a single probe r:B→A. Open that argument on a fresh z:B. The long body at A cannot have head z or any xᵢ. An old head stays fixed and is not the fresh r. So it cannot become r z.
* For a result with head n the only constraint is t. If any xᵢ occurs in the original long form, choose an occurrence with no xₕ above it as a neutral head. Its full application ends at B. Substituting all inputs can reduce this application, yet its resulting term still has type B, and its enclosing heads remain neutral. A B subterm therefore survives. The long form of t contains none. If no xᵢ occurs, the two outputs coincide.

Thus the required test holds even for arbitrary supplied pairs at a fresh B. This uses the absence of the fresh probe family from a. It does not restore the false inclusion for arbitrary inputs. It applies to multiple exempt arguments separately. The condition concerns the whole positive input to a negative head. One cannot assume the same support for a subterm under arbitrary newly supplied functions.

### Adding simple higher-order inputs to that repair

Here is a further argument, offered separately for review. We can also allow any Tᵢ in this **same single block** to be a simple type over D (arrows of arbitrary order, including D alone). The other inputs still end at B. The operation is still η. If the left instance is outside the family, use the same total choice for B and the given comparison of each simple argument. Their tests depend only on the unchanged answer relation.

At a family B, fix the actual compared substitutions for the simple variables and allow **arbitrary** substitutions for the variables ending at B. Induct on the original long form of a subterm of simple type over A. The context is the old one with these two kinds of variables. An arrow introduces another pair of related simple inputs. At A a simple variable head preserves the comparison by induction applied to each smaller argument. A variable ending at B still cannot head A. Only k and n require new checks.

**Head k.** For a clean k output we would need a single fresh probe r:B→A in the call slot. Open the call on a z:B fresh even for the chosen substitutions. Its body cannot become r z. To see this, use just the simple-type arrow test over the set of all A terms except r z. Every actual simple replacement passes. Indeed **every** term at a simple type over A, formed without z, passes this test in the enlarged context with z. Check its long form by induction with additional simple variables replaced by admitted terms. At A an additional variable head uses the smaller argument checks. Other heads persist. The only risk is the head r on a B argument. That B argument cannot acquire head z, since the additional variables all end at A and the original term lacks z. This proves the assertion even if r occurs in a chosen replacement.

Now check the original body of the call by the same simple induction with z available. Here r itself is absent from the original old syntax. The simple replacements pass by the preceding assertion, and neither z nor any opaque variable can head A. So the result avoids r z. The argument works for every proposed probe r. Thus k still cannot yield a clean result.

**Head n.** A left result t requires n[A] u J. The smaller argument u gives b on the right by induction. For J we need to preserve exact equality with k, without assuming a comparison already proved at K(A). On either side separately fix all the simple substitutions and normalize J, leaving the variables of types ending at B free. If some tuple of values for those variables gives k, **every** tuple gives k. Otherwise an outermost occurrence of a variable ending at B would leave a subterm at B in the long form of k, whose type K(A) uses no B. Here B is free and all binders of k are renamed apart. This argument first normalizes after the simple substitutions so that any erasing uses of those substitutions have already been discharged.

Replace all those variables on both sides by δ at their actual types. They compare by inertness of p. The original J is now related to itself under the two substitutions by typing, with the supplied pairs of simple values, the old free variables and the common family assignment to B. Its left value is k by the preceding observation. The protected comparison at K(A) forces the right value k. Apply the same observation on the right to restore the actual inputs. We have proved equality with t as required. This argument also handles simple binders introduced recursively during the induction.

**Several positive binders.** This repair also works for a finite sequence of universals and arrows ending at D, provided each input is simple over D or ends at one of the type names introduced **in this sequence**. This is still a whole ordinary argument V to a negative head. As before the operation for the negative group is η on V.

Open the old ambient argument generically along this sequence. Fix the tested choices and supplied pairs. Each positive type name is either assigned a fresh family atom on the left, hence that same atom on the right, or assigned some other left type. For the old comparison choose total at the same pair of types for each name in the second class. This is allowed even at A,A. Keep the required comparison for each family atom. Inputs ending at a name in the second class now qualify regardless of their values. Simple input comparisons are unchanged. Use the same simple induction **before** substituting for the positive type names. Each opaque input variable ends at its own generic atom distinct from A, so cannot head the result. A clean k result requires a first instance that is a family atom. Its generic first instance must be one of the local type names assigned that atom. Open its call there. The preceding r z argument applies with the corresponding fresh z, since no opaque variable can head A generically and the simple substitutions are fixed before z.

For head n, substitute the actual types and all inputs **except** those ending at names of the first class, leaving these variables fresh for every supplied value. Normalize J first on each side. Any surviving outermost occurrence of one of those variables ends at some family atom, none of which occurs in the long form of k. Thus the replacement by δ and restoration from δ work simultaneously. In between, typing compares J using the old choices described above. The non-family opaque arguments qualify by totality at their terminal and the others by inertness. This proves the multi-binder version without identifying two source names just because they denote the same type.

**Next question.** Replace the second argument on the negative spine of Q★ by `∀B.((C→B)→B)→((B→D)→D)→D`. The terminal of B still has the allowed sign. The new functional input depends on B. It can head the body and is outside the simple types over D used in this repair. Can the comparison exploit its syntax as well? More generally the full sign-only extraction, both signs of a private terminal, and unrestricted Q remain open here.

## 8. Verification and handoff

[Positive check revision 71a3ec3](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/71a3ec361f7daf06ebee0a55d969606b4d63bc49) · [Negative check revision 9ee35bf](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/9ee35bf21cdee84cd7dd1040e2ee8326862a792b) · [programs](../../experiments/child-transform/reader_family.py) · [Lean](../../formal/FrontierResearch/ChildTransform/ReaderFamily.lean)

### Concrete checks

For Q = ∀D.(V(D)→D)→D→D take a seed as the stop code. Form a new reader by applying the step to an injection into V of the old fold result. Decode by a fold computing a pair of the rebuilt reader and the previous one. Test these five choices independently.

| V(D) | Injection of t | Projection from v at seed e |
| --- | --- | --- |
| D→D | λ_.t | v e |
| (D→D)→D | λ_.t | v id |
| ∀C.C→D | ΛC.λ_.t | v[Bool] true |
| ∀C.(∀R.(R→D)→C)→D→D | ΛC.λ_ _.t | v[D] (ΛR.λ_.e) e |
| ∀C.((C→D)→D)→D | ΛC.λ_.t | v[Bool] (λf.f true) |

For each Q the proposed successor calls l twice at N. The second call returns to the child at the current answer with a handler that marks every reader value. The case program tries to recover the original child using an inverse on the marker. As a positive control use a new reader type ∀D.D→(Q→D)→D with a separate stop and an injection of Q. This makes the successor type **N(Q)→N(Q′)**. The test checks the outer and inner heads independently.

| Comparison in each of five families | Same carrier | Changed carrier |
| --- | --- | --- |
| Step and case program typing, stop and marked tests | Pass | Pass |
| Open zero equation | Equal | Equal |
| Open successor equation on n | Distinct | Equal |
| Recovery on w and on the whole variable handler | Distinct | Equal |
| Successor on zero, a leaf at the seed, a leaf marked twice | Equal | Equal |
| Successor on a leaf at variable w | Distinct | Equal |

The first family and the two positive variants in the runner also test one form of constructor and recursor attempt at G, with both the map back and the recursive map in its algebra. Both constructor computations pass. Comparing the proposed recursor with the required full equation gives distinct normal forms on a variable layer and on each injection. That is a result about this candidate. The general implication from a full rule uses [the specialization](../../sources/stream.md).

The baseline has 143 typed comparisons, 117 equal and 26 distinct as expected. The final runner adds 47 checks of the positive example, including both open projections on the same pair, all three fixed-type successors, child dependence and the proposed two-map step. The combined total is 190. An independent [closure evaluator](../../experiments/child-transform/untyped.py) agrees with every comparison. The compound stop control separately rejects using N as the input of a barred function expecting N→N. The two directions of reader and carrier transport and observation at E are checked on variables. The private replacement check compares both the old t and the actual residual, without inferring a universal test from this example.

The first 143 comparisons at 9ee35bf and the complete 190 at 71a3ec3 each reproduced with identical output on Python 3.12.5 and 3.13.14. The earlier typed and closure limits there were 20,000 and 100,000. For the additional terms the runner allows 100,000 contractions and 1,000,000 visits. No random seed or inputs are used. The previous 84 and 63 comparisons retained their exact output hashes on Python 3.12.5.

```json
{"status": "PASS", "summary": "Five control pairs and a positive case at the same N(T) using #62", "checks": 190, "contractions": 6239, "limit": 100000, "untyped_visits": 177046, "untyped_limit": 1000000}
```

On in-memory copies of the 143-check baseline at 9ee35bf, setting either limit to zero gave UNKNOWN. Six mutations yielded FAIL. They required the fixed candidate to work, required the changed candidate to fail, required 144 comparisons, removed the nested call, supplied the wrong barred input, or required the replaced handler to give t. These are regression controls. Exhaustion gives no exclusion.

| Input or output | SHA-256 |
| --- | --- |
| ReaderFamily.lean | `e217fa7df9c78eebd282fa42154cbc63a80588fc1b2992d8b9565dcdb97c8807` |
| ReaderCases.lean | `92ae568c7da02194a24f71f27d24058b01ca08cae87a943bb378444db78b27d5` |
| reader_family.py | `d55d8bdb1fe6ea03557d0131107f2c9358f9c8cfdfba599490196c0e01d0b711` |
| Standard output | `89356ef91516bfc9cba73e215a3b72e4051736031f9dee9f2af6460a6e806dc8` |

The hash of each unchanged evaluator is in the [first handoff](README.md). The [second handoff](direct-call.md) records the word checks. This work leaves shared records, imports and audits to the integrator.

### Checked declarations

Built the scoped module from a clean archive with Lean 4.33.1 and Lake 5.0.0-src+819816b, one worker. Fresh kernel replay passed. I checked the statements and axiom sets in `F17.ChildTransform.ReaderFamily` against §6.

| Theorems | Exact axioms |
| --- | --- |
| flatAll, extend, smallBits, nestedReader, deepReader, nestedBeyondP, crossReader, stopSlice | None |
| ordinary, terminal, compare, collapse, flatHigh, flatEmpty, mixedRejected, carrierOK | propext, Quot.sound |
| Shape.ends, flatFew, joinTests, rows, separates, strict, noReaderCases, deepCases, crossCases, bodyValue, child, base | propext, Classical.choice, Quot.sound |

Run these commands from a clean committed checkout containing the scoped sources, with an unused receipt path. The shared reproduction script covers registered experiments only. Run the scoped commands explicitly.

```sh
export LEAN_NUM_THREADS=1
python3.12 scripts/reproduce.py --output /tmp/tlca-reader-receipt
python3.12 -B experiments/child-transform/reader_family.py
python3.12 -B experiments/child-transform/direct_call.py
python3.12 -B experiments/child-transform/check.py
cd formal
lake build FrontierResearch.ChildTransform.ReaderFamily
lake env leanchecker -v --fresh FrontierResearch.ChildTransform.ReaderFamily
{
  echo 'import FrontierResearch.ChildTransform.ReaderFamily'
  awk '/^theorem / {
    print "#check F17.ChildTransform.ReaderFamily." $2
    print "#print axioms F17.ChildTransform.ReaderFamily." $2
  }' FrontierResearch/ChildTransform/ReaderFamily.lean
} | lake env lean --stdin
```


### Joint check of the positive result

[ReaderCases.lean](ReaderCases.lean) depends on [#62 at 202f630](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/202f630ccd23d90bad70c5cc34a4f724388ec625). Its proof sources are unchanged from [4874bcf](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4874bcf0371d6bb4d4f919527df1a1c7fab6465b). I used the original Boolean telescope with its dummy argument. This makes the discriminator in the positive construction available. Replacing it by the dummy-free variation is not justified here.

The isolated joint source is [main at d5d403a](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d5d403ae31ad5a7fe936cd0d9ef0944f9ee84022) plus that worker's FiniteSpecialisation folder and the two Lean files of this attempt. I also checked that the 113 local Lean sources in the ReaderFamily import closure agree with the independent archive of 9ee35bf. The main-based build and fresh replay of ReaderFamily passed with the same 28 statements and axiom sets.

The joint check is separate from the ordinary module tree. The `formal/` tree at 202f630 differs from d5d403a only by those four #62 sources. Commands below assume both Git objects are available. The only copies and build outputs are in a new temporary directory.

```sh
set -eu
export LEAN_NUM_THREADS=1
joint=$(mktemp -d)
fs=202f630ccd23d90bad70c5cc34a4f724388ec625
src=71a3ec361f7daf06ebee0a55d969606b4d63bc49
git archive "$fs" | tar -xf - -C "$joint"
git archive "$src" -- formal/FrontierResearch/ChildTransform/ReaderFamily.lean \
  results/child-transform/ReaderCases.lean | tar -xf - -C "$joint"
cd "$joint/formal"
cp ../results/child-transform/ReaderCases.lean ReaderCases.lean
lake build FrontierResearch.ChildTransform.ReaderFamily
lake build FrontierResearch.FiniteSpecialisation.Separation
lake env lean -o .lake/build/lib/lean/ReaderCases.olean ReaderCases.lean
{
  echo 'import ReaderCases'
  awk '/^theorem / {
    print "#check F17.ChildTransform.ReaderFamily.Check62." $2
    print "#print axioms F17.ChildTransform.ReaderFamily.Check62." $2
  }' ReaderCases.lean
  echo '#check F17.FiniteSpecialisation.noRecursor'
} | lake env lean --stdin
lake env leanchecker -v --fresh ReaderCases
```

The namespace is `F17.ChildTransform.ReaderFamily.Check62`. The two main results are unconditional in the joint tree.

```text
exactCases : Stream.Case N N zero successor select
dependentCases (nested : Bool) : Stream.Case N N zero (step nested) casesN
```

Here N unfolds to carrier (T false). The flag nested is a **Lean** Boolean choosing call₀ or call₁. The **System F** Boolean selectors are the two closed terms choose 1 and choose 0. [Case](../../formal/FrontierResearch/Stream/Case.lean) includes the closed typings, both carrier checks and both open raw conversions. `restore` and `dependentRestore` check the open predecessor computation directly. `data` checks the variable marker in context [S,N,N] and the two projections needed to remove its extra field. `both` uses the same pair for the two projections in the order x at index 1 and y at index 0. `outside` is a syntactic distinction. It asserts no impossibility of a type isomorphism.

The proof uses the sound typed and conversion checks from #62. The largest normalization depth in this file is 32, with weak reduction depth 64. A smaller budget can leave a term unreduced. Each successful result still requires a proof of the specified equality, including the displayed η expansions for S, K and N. The checker returning a reflexive proof on exhaustion cannot by itself prove the goal. An inconclusive bounded computation would remain UNKNOWN.

| Joint declarations | Exact axioms |
| --- | --- |
| recoverXY, both, restore, dependentRestore | propext |
| maps, outside, codes, types, exactCases, dependentTypes, data, dependentCases | propext, Quot.sound |

I read back all 12 statements and these axiom sets. The joint build and fresh kernel replay of ReaderCases passed with Lean 4.33.1 and one worker. The two evaluator outputs on the exact committed positive source agree byte for byte. The side controls on in-memory copies set each reduction limit to zero (UNKNOWN), swapped the right selector, removed x from the extra field, used only one drop, or required 191 checks (each FAIL). The registered repository experiments are separate.

I compared [#62 at 6a2ee43](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/6a2ee43508b8efb9034c9812212174e270dfe8fb) with 202f630. The later revision adds separate results and leaves all four earlier Lean sources unchanged. Its sufficient condition for the full law at T(U) uses a different type and layer. The diagonal calculation here concerns recovery of a G layer from a pointwise constructor at N(Q).

### Review status and what to integrate

1. The positive construction and its three same-type open case examples are a direct joint check with #62. It uses none of the negative extraction argument. The application of C045 is the **separate** theorem `FiniteSpecialisation.noRecursor` at T p. Do not apply that statement at N(S).
2. The higher-order Church and C022 exclusions are ordinary arguments plus the 28 scoped Lean results. Read-only checks queried the exceptional A input and the types in the stop transfer. The hidden choice can be T₀ while the answer choice remains T. The two right types in the stop transfer need not agree. Section 5 and `stopSlice` make the distinction explicit.
3. The additional negative-binder proof is offered separately. Read-only checks asked for the substitution, old-context comparison, and variance lemmas. Section 3 gives those arguments explicitly. The further syntax argument in §7 and the two constructor obstructions in the positive section also require integration review. No claim of external review, full aggregate CI or publication is made.

See [issue 58](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/58) for the final revision, clean-checkout receipt and ownership handoff.
