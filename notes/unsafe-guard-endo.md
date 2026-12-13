# A shared value, endomorphism and function

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · parent df3392a8b717ba099b93be7865007546c150ac36. Ordinary proof with [scoped Lean checks](../formal/FrontierResearch/UnsafeGuard/Endo.lean).

## Result

The argument now covers **(∀Y.Y→(Y→Y)→(Y→B)→B)→B**. The three slots share one tag and one predicate. The key is to change the test at B even when its original predicate is still available. Leave one position unconstrained, far enough out to preserve the supplied function and the reply.

    V(B)   = ∀Y.Y→(Y→Y)→(Y→B)→B
    J(Z)   = ∀A.A→∀B.(V(B)→B)→Z→B
    K(X,D) = ∀Z.(Z→Z)→Z→J(Z)→X→D→Z
    N      = ∀X.X→∀D.(D→D)→K(X,D)→D.

For every closed explicitly typed constructor c with any closed input type and output N, the constant sequence of w = c applied to semantic bottom passes N in the large policy below. In particular no closed typed pair for this N satisfies the [full source law](../sources/diagonal.md) for any source body F.

    c : F(N)→N
    r : ∀D.(∀X.(X→N)→(X→D)→F(X)→D)→N→D
    r[D] g (c p) =βη g[N] id_N (r[D] g) p.

Conversion is raw open term and type βη in D,g,p. The programs have unrestricted well-scoped type applications. The negative Z binder in K is unsafe by [C031](../research/claims/C031.md) because of its Z→Z argument.

## Sequences and policies

Use sequences of closed [filter values](../formal/FrontierResearch/Model.lean) indexed by natural numbers starting at 0. Admit only sequences that are **eventually constant**. The bound can depend on the sequence. Write δx for the constant sequence of x. Let 0 denote bottom, H the greatest value, e₀ and e₁ distinct closed type codes, C = {0,e₀,e₁} and Δ = {δx | x ∈ C}. In C only eⱼ shows its [key](../formal/FrontierResearch/Diagonal/Code.lean) aⱼ and no member shows ground.

Application is pointwise. An arrow tests every admitted sequence passing its domain. A universal tests every common closed type tag with every allowed predicate there. Every candidate contains δ0. All interpreted types contain δ0 by induction. Application preserves eventual constancy by taking a common bound for the two operands.

Choose three private tags i₀,i₁,i₂ and a separate private tag T as below. Define the large policy W by these additional conditions.

| Common tag | Condition on the predicate |
| --- | --- |
| Each of the three spares and T | Contains Δ |
| N | Contains δw or at least one δvᵢ |
| Other | None |

Here w is computed by raw evaluation and vᵢ is the probe defined below. For one spare i the small policy Wᵢ adds just one requirement at i. Some admitted member of the predicate must have e₀ at one position and e₁ at another. This member need not be constant. In particular Δ is legal at every spare in W and at T in both policies.

## Omit one position

Let Pₙ delete position n, shifting later positions down one. Put Lₙ q = {u | Pₙ u ∈ q}. Deletion commutes with pointwise application. It has a section on admitted sequences, for example by inserting a duplicate at n. If u is constant from k onwards, Pₙ u = u for all n ≥ k.

1. **Every large predicate lifts to a small one at the same tag.** Deletion fixes every constant sequence, preserving all large conditions including the guard. At i take δe₀ with just its nth entry replaced by e₁. This admitted sequence passes Lₙ q and witnesses the extra condition.
2. **Arrows commute with lifting.** For all predicates q,b,

       (Lₙ q → Lₙ b) = Lₙ(q → b).

   From left to right test on the section of each argument passing q. From right to left delete position n in each argument passing Lₙ q. Both operations preserve eventual constancy.
3. **Projection of the family.** If d passes V(Lₙ b) under Wᵢ then Pₙ d passes V(b) under W. For any large Y test t,q take the small test t,Lₙ q. The type tag is constant. Applying the arrow equality throughout the body gives exactly the desired test after deletion. In particular the same Lₙ q handles the value, its endomorphism and the function to Lₙ b. No invariant proper subset of q is required.

Now let f pass V(b)→b in W. Choose n in its constant tail. Then f passes V(Lₙ b)→Lₙ b in Wᵢ. Indeed for every small d as in step 3,

    Pₙ(f d) = (Pₙ f)(Pₙ d) = f(Pₙ d) ∈ b.

The middle equality needs the choice of n. Unrestricted copying onto disjoint halves would shift f too. For example take f alternating between the zero and identity functions, and b requiring bottom at even positions. This f sends every argument into b. Restricting f to the odd half gives identity, which fails on a constant nonzero argument. This is a control on the projection inference for arbitrary sequences.

### Transfer of the reader

Fix any Z predicate. Suppose j passes J(Z) under Wᵢ. Give it any large tests and inputs, including a direct A argument x, the B predicate b, the function f above and the final Z argument u. For A use the lift of its predicate at a position in the constant tail of x. The input x still passes and A occurs nowhere else.

Write v for the actual sequence of replies. It is eventually constant by pointwise application. Choose n in the common constant tail of **f and v**. Use the small B test Lₙ b with the original tag. By the preceding result the very same f passes. The tag and term arguments are unchanged, so the reply is still v. It belongs to Lₙ b and thus v = Pₙ v ∈ b. This proves small J membership implies large J membership. No closure assumption on b beyond the policy is used.

The [old counterexample](unsafe-guard-shared.md#more-slots-and-a-boundary) still refutes transfer at unchanged B = Δ at T. In the new proof use Lₙ Δ there. At Y tag i, Lₙ Δ now admits the shared zero value, the pointwise swap fixing zero and the identity into Lₙ Δ. The old diagonal witness fires on that required small test and emits δH, which fails Lₙ Δ. Thus it cannot refute the new transfer.

## Why the policy admits both programs

On local inputs t,x,s,h,k let vᵢ return H if s shows key(i) and

    k[T] 0 0 0 0 eⱼ shows aⱼ for j = 0,1.

Return 0 otherwise. These are positive finite observations at fixed inputs, realized by [finAp, closedAbs and eval](../formal/FrontierResearch/Tags/Meaning.lean). The tag s is D. We no longer need to observe h.

In Wᵢ firing requires D at i. For its assigned predicate q the tuple of maps y ↦ k[T] 0 0 0 0 y sends q into Δ. Test K at T with Δ, using bottom for all other arguments. Testing δe₀ and δe₁ shows each color has a constant reply in C. If any coordinate fires both replies must fix their respective colors everywhere. The mixed member of q then gives two different outputs, contradicting Δ. Thus δvᵢ passes N in Wᵢ before typing c.

Use the [pointwise typing argument](unsafe-guard.md#three-copy-interpretation-and-site-check) with the following details.

- At each local judgment only finitely many term variables occur. Their assigned sequences have a common constant tail. Type tags are common at all positions. Thus raw evaluation gives an admitted sequence, also for abstractions, since the environments agree on all relevant variables after that bound. At an abstraction each new argument may increase the bound. The arrow and universal clauses follow by coordinatewise evaluation, extending the term assignment or the common tag and predicate. The type substitution identity follows by induction, using the same extended assignments on both sides at a universal.
- Use [Supply](../formal/FrontierResearch/Probes/Supply.lean) to choose the four distinct private tags wider than N, R = other N and all type arguments in both fixed programs. They and N have no detached closed proper subtree. In N the Y body retains B even with its endomorphism slot, both quantified parts of J retain Z, K retains X,D and the D suffix retains X. Substitution at a used free variable would insert a closed proper subtree into a nonvariable argument, even beneath binders. Thus a compound filling to a private tag or N must be literal. Width excludes private literals. Variables have assigned predicates. Every remaining tag except N allows every candidate. This leaves only literal N, whose interpretation is independent of the assignment.
- In Wᵢ admit literal N using δvᵢ. Typing c and applying it to δ0 gives δw passing N in every Wᵢ. Now take an arbitrary large main test of N. Choose i different from its X and D tags. The assigned predicates there stay legal. Its large K input passes in Wᵢ because all small Z choices remain large and every small reader passes the large tests just proved. The other inputs are unchanged. Hence δw passes this test and therefore N in W. This admits literal N for typing r.

## Separation and the full law

For each i take X at R with {δ0} and x = δ0. Take D at i with Δ, the zero endomorphism and the diagonal handler

    k*[t] s z d x y = y if t shows key(T), and 0 otherwise.

This passes because every choice at T contains Δ. On this test vᵢ emits H. No large N member can show ground in position 0 on this test since its reply belongs to Δ. Denote the local ground observation at this test by Oᵢ.

Use the result predicate of accessibility in position 0 at R, with the [finite step](unsafe-guard.md#separation-without-communication-between-coordinates) returning grow(u w) when the hidden tag shows key(N) and all three Oᵢ(j vᵢ) hold. Otherwise return 0. Here j is the supplied map into N, u the recursive function and the layer is ignored. Each coordinate acts locally. If position 0 fires the hidden candidate can contain none of the δvᵢ, since j would map it into N. The guard supplies δw, so u w is accessible there, as is its growth. Silence is accessible too. The identity fires every test. At p = 0 the [raw open equation](../formal/FrontierResearch/Joins/Criterion.lean) makes the accessible first result equal to its own growth, contradicting [noFix](../formal/FrontierResearch/Diagonal/Test.lean).

## Extension and a boundary

Replace V(B) by any type over B with all its universal binders in positive positions. Count polarity from the root of V, reversing in each arrow domain. Bound **variables** may occur at either sign. Keep the no-detached-closed-proper-subtree hypothesis for N. In particular arbitrary simple bodies over Y and B work under the displayed ∀Y, including any finite number of endomorphisms and higher-order inputs.

For clarity, lift all free assignments by Lₙ at unchanged tags. Simultaneously prove two inclusions by induction on the type S.

- If every quantifier in S is positive, the small interpretation at lifted assignments is contained in the lift of the large interpretation.
- If every quantifier in S is negative, the lift of the large interpretation is contained in the small interpretation at lifted assignments.

Variables give equality. At arrows use the opposite inclusion on the domain and the same inclusion on the result, then use the arrow equality. A root universal only occurs in the first case. For each large test use its small lift, then the body inclusion and commutation with application to the constant tag. This gives step 3 for the replacement V. The same argument works with a finite list of such V(B)→B inputs by choosing n after all their bounds and that of the reply.

**A failure of reader inclusion for this policy.** Replace the entire input V(B)→B by S(B) = ∀U.(U→B)→U. The root universal of S has the opposite sign to that of V inside V→B. Take B at i. A semantic reader ignores the A and Z inputs. It returns H when the B tag shows key(i) and both

    f[T] (λ_.eⱼ) show aⱼ for j = 0,1,

and returns 0 otherwise. Here f is the supplied S(B) input. This is again a positive finite gate.

In Wᵢ let b be any B choice at i. For every admitted y in b, the sequence of constant functions returning the local y entries maps Δ into b. Hence f at T with these functions returns a member of Δ. On the two constant color sequences, firing anywhere would force both colors to be fixed everywhere. The mixed y in b would then give a nonconstant reply, impossible. Thus the reader passes in Wᵢ for every Z predicate.

In W use B at i with Δ and supply the diagonal of

    f*[t] h = h e₀ if t shows key(T), and 0 otherwise.

This passes S(Δ). At T every U choice contains Δ, so h applied to δe₀ gives an element of Δ and therefore of U. The reader fires, returning δH outside Δ. The other arguments can be bottom. Thus even the full small-to-large J inclusion fails here. The counterexample concerns this policy and this different S. It gives no typed constructor or solution of the open law.

## Checks and scope

[Endo.lean](../formal/FrontierResearch/UnsafeGuard/Endo.lean) uses arbitrary total application on a type D and common tags T. Instantiate D with the subtype of closed filter values. Predicates in the file are written on raw sequences with eventual constancy required separately at every argument. Their restriction to admitted sequences suffices. The policy parameter tests constant members, with the extra small witness required to be eventually constant.

- policyLifts proves the policy implication. Its spare premise follows from inclusion of Δ.
- liftArrow, project, transfer and readerTransfer check the argument up to the full J implication at arbitrary fixed Z predicate. The proof of readerTransfer derives eventual constancy of the actual reply.
- silent checks the mixed-color contradiction given the fixed-color consequences of the local observations.

From formal/ the command `lean -j1 -DwarningAsError=true FrontierResearch/UnsafeGuard/Endo.lean` passed on Lean 4.33.1. Axiom readback gave propext and Quot.sound for readerTransfer, also Classical.choice for policyLifts, and no axioms for silent. The carrier application, generalization and counterexample are ordinary proofs pending independent review.

The [issue 62 control](unsafe-guard-shared.md#positive-control-from-issue-62) still applies. I rechecked [typed and recovery](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/6a2ee43508b8efb9034c9812212174e270dfe8fb/formal/FrontierResearch/FiniteSpecialisation/Reader.lean) for both readers. In particular the Boolean reader gives shared open pairing by applying recovery to λb.b[T] x y and selecting true or false. This proof excludes the full recursion equation for the displayed unsafe carriers. It leaves general pairing intact and the unrestricted problem open.
