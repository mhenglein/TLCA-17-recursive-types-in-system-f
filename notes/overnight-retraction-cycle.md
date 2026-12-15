# What can pass through one whole-carrier variable?

15 December 2026 · 17-RETRACTION-CYCLE · [#117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7720099719) · Draft ordinary proofs on 3db4f6d. No formal replay.

**Result.** At a reached step whose index is a variable, one negative occurrence in one local argument must suffice to recover an arbitrary open map. This works through mixed signs. A typed example below explains why there need be no decrease in the size of the resulting type. A single-call argument gives strict descent for carriers G(B) with B closed and rules out **all** pairs in the [one-map equation](global-one-map.md) at the type of the [compatibility example](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/5d84a80/notes/global-compatibility.md#a-finite-encoder). The general question remains open.

## Test

Try to split the hidden index before filling it with T. First try a projection without an inverse, then a projection with a section. Check that contraction and copying cannot turn several labels into one. Test the surviving pattern in an actual recursor. For the one-map test try to separate a single call by giving all other calls a different index. Challenge this with later type arguments containing earlier indices and with the actual transport at a fixed answer.

Use [explicit System F](../research/problem.md), with arbitrary capture-free instantiation. Equality means raw open βη. Compare well-typed endpoints by [normal forms](diagonal-argument.md#normal-forms). In particular both sorts of η are allowed. One justification is to erase lambda annotations, encode the two binders by lambdas, both eliminations by applications and arrow and universal types by distinct rigid heads (a lambda for the universal body). Substitution commutes with this coding, even through raw conversions. Untyped confluence, typed β normalization and the types at the common neutral head then give the same typed long form and hence the same short form.

## One negative occurrence

Here is the local statement, independent of the origin of the arguments. Let T be finite and closed, V fresh. Work in a fixed external context Γ independent of V. Suppose

    v₁:A₁(V), …, vₙ:Aₙ(V) ⊢ J : V→T
    aᵢ : Aᵢ(T)                         J[T,a] = id.

Allow Γ throughout. Other local type variables have already received their actual types, renamed away from V. Mark **each occurrence** of V of negative sign in the Aᵢ by its own pₑ:V→T. At positive occurrences use b:T→V. Move each aᵢ to Aᵢ(V) by the usual type recursion. At V apply its indicated map, at other variables use identity, at arrows precompose in the opposite direction on the input and postcompose on the output. At ∀Z instantiate at fresh Z, move the body and abstract Z again. Call the resulting tuple a*.

There exists a fixed negative occurrence e such that

    J[V,a*] x = pₑ x                                    (1)

for **all** substitutions with pᵣ ∘ b = id for every mark r. Here x:V is open. This is a statement about actual substitutions satisfying the equations. There is no new reduction rule for System F.

**Proof.** Temporarily normalize the left side with pᵣ,b free by β and the auxiliary contractions pᵣ (b u) ↦ u. Collapse V to T and all the new maps to identities. Every step simulates one or more typed β steps after collapse, giving termination. Collapse of the transported tuple is the original tuple up to β and both η rules, by induction on types. Hence the collapsed result must be convertible to x.

For clarity, in the resulting auxiliary normal form collapse and contract the identity applications at **applied** marks. This already yields a β-normal form. A fully applied b has atomic type V and cannot be further applied. An argument of pᵣ is neutral at V and cannot have head b by the auxiliary rule. Such a neutral stays neutral on collapse. To see this induct on the spine and its subterms. Ordinary heads stay variables. A p-headed spine with at least one argument starts by removing p at a strictly smaller neutral argument of type V, then keeps the remaining eliminations. A bare map gives an identity lambda only where it has no argument. No new function redex is left. This reasoning includes a p-headed spine ending at V after impredicative instantiation.

The collapsed β-normal form is an η expansion of x:T. In such an expansion every argument and every abstraction body strictly below the root has type smaller than T, except for the bare head occurrence itself. Indeed η on a universal uses only a fresh variable and η on an arrow introduces its domain. Equivalently expand fully and inspect the subtypes. No proper argument can have type T and no subterm has type T→T. Thus there is no bare map. A b application cannot collapse to the root or the head of an elimination, since its local type is V, and the only wrappers removed on collapse are applied maps. Adjacent wrappers could only be pᵣ (b u), already absent. Hence no b remains. An applied p must collapse to the root or lie on the head spine, since its result has type T. Its argument must be x itself. There are no eliminations at x:V, and any other surviving head or extra argument at that position would remain after collapse. More explicitly, the only x in the collapsed expansion is its head. Before collapse that x cannot be applied, so it must first be wrapped by p to occupy this position. All surrounding surviving eliminations and introductions are precisely the η expansion at T, unchanged on lifting back since its proper subtypes do not contain T. This proves (1) by substituting the actual maps in the reduction and contracting η.

**Consequence.** Let S = X + T = ∀D.(X→D)→(T→D)→D. Take b the second injection and pᵣ w = w[T] jᵣ id, with jᵣ:X→T independent. Apply (1) to the first injection of a fresh x:X. The result is jₑ x. Keep all jᵣ except jₑ fixed, for example by using o:∀Z.Z in the external context. Then

    (X→T) retracts into Aᵢ(S)                           (2)

for the one field containing e. The encoder is just that field's transport with jₑ variable. The decoder plugs the field back, using the other fixed transports, and precomposes J with the first injection. If there are no positive occurrences in the entire list, b is unused and S can be replaced by X with arbitrary pᵣ. Dropping the section requirement in general is false. With v:V→V and w:V→T both assigned id, J x = w (v x) transports to p₂ (b (p₁ x)).

### Applying it to the cycle

Use [the recorded environments](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/267f619a672f689ce7f4d074f2ad3048ef20c65c/notes/global-continuation.md#separate-argument-lists-and-their-evolution). For a prospective open recursor at a fixed body D, the equation is

    F (C p) = g[T] id F p        F = R[Y] g,
    g : ∀Z.(Z→T)→(Z→Y)→D(Z)→Y,  p:D(T).

In the long F mark each saturated g site separately, supplying its local binders Δᵢ as extra arguments to the marked head. Erasing just these extra arguments after normalization at C p restores the long law. The head and each site in the returned F therefore have a source site and an actual tuple for its binders. Plug constant steps returning fresh y:Y into the marked arguments. They remain constant after any tuple substitution. Writing Jᵢ for the resulting first maps gives

    Jₐ[ρ] = id,       J_{φ(i)}[Uᵢ] = Jᵢ,       V_{φ(i)}[Uᵢ] = Vᵢ.

Here Vᵢ is the type operand and the last equality is syntactic. In particular a finite walk from a along φ gives actual assignments making each reached J the identity at T. A variable operand forces the next source operand to be a variable, since substitution cannot destroy a compound root. At such a site use (1) with exactly those assignments, keeping the external inputs independent.

The **same** chosen open projection then survives any further walk. Start the walk with the transported tuple and apply the open U equations, with arbitrary fresh payloads at each edge. The type at every next index is S and the first map is still pₑ. This argument neither inverts U nor treats it as a permutation. Later tuples can duplicate, discard or exchange fields. It need not be the same field number at the next site. The transported starting tuple need not itself be a constructor history.

### Why size need not decrease

Take P(V)=∀B.B→V and ordinary Church pairs with projections left and right.

    H A = ∀V.(V→A)→P(V)→A        T = ∀A.H A→A
    C q[A] h = h[T] (λx:T.x[A] h) q
    W = Y × T
    h[V] u q = pair (g[V] (right ∘ u) (left ∘ u) q)
                    (C (ΛB.λb:B.right (u (q[B] b))))
    F t = left (t[W] h).

There is one g in F. Its binder V takes the whole T, and the local first map is right ∘ u with u:V→W. If one substitutes u* x = pair (F x) x and q=p then both projections and the payload are exact. The local test (2) genuinely works here since W contains the whole T. A size comparison with the formal slot V→A misses the impredicative choice of A.

The **actual** assignment is u₀ x = x[W] h. Thus F (C p) = g[T] (right ∘ u₀) F p. The returned F repeats the site with unchanged local V,u,q and a new input in place of the old one. On fresh x:T the first map has head x with first operand W, whereas the long identity starts with x[L] for fresh L. This candidate fails the full law, including the local identity at the actual assignment. Extra occurrences inside the failed first map cannot be ignored. This only refutes descent from the type pattern and the alternative assignment.

## One actual field for every one-map carrier

For the [necessary one-map equation](global-one-map.md#necessity) write

    c : ∀X.(X→T)→T              d : T→∀Y.(∀Z.(Z→T)→Y)→Y
    d (c[X] j)[Y] s = s[X] j.

Take arbitrary closed T,c,d with fresh X,Y,j,s. Normalize d t[Y] s with t:T free to long form first. Substitute t:=c[X] j and reduce by head β to the outer s. It comes from a particular site s[U] J of that long form, since the substituted term contains no s. The resulting arguments are instances by a typed substitution for the site's local binders and t. Indeed head β substitutes in the whole body without reducing inside an argument of s. Copying a closure just supplies that instance again. The resulting U is X, so U was a variable. The resulting J is convertible to j.

Fix the actual type substitution. Call the local term arguments aᵢ:Aᵢ(X,Y), including t. Keep external s fixed. In each aᵢ replace free j by a separate fresh jᵢ:X→T, including in any copied expressions. Then the instantiated J must be convertible to one particular jᵢ. Identifying all the jᵢ preserves β-normal η-short forms, as it identifies only free variables. There is no other possible preimage of the short form j.

**A fixed sequence of crossings.** In this one field only, change X,jᵢ to fresh X′,j′:X′→T. Transport its type back from Aᵢ(X′,Y) to Aᵢ(X,Y) as above. At each negative occurrence use a separate free arrow X→X′, at each positive occurrence a separate free arrow X′→X. Apply the resulting J to a fresh x:X. Its value by open βη must be

    j′ (w x),

where w is a nonempty finite chain of these particular arrows, starting and ending with a negative occurrence in order of application. Repetition is allowed. Thus the **same field supplying j** must have a negative X. The original t:T is excluded.

To prove this, identify X′ with X and set the arrows to identity. The field collapses by η and the required answer is j′ x. Before identification, normalize with all the arrows free. After identification, removing applied arrows leaves a β-normal form since both endpoints are atomic. Their arguments are neutral and no result takes eliminations. Bare arrows would give lambdas of type X→X, absent from an η expansion of j′ x at closed T. The only subterm of type X in this expansion is the argument x. Thus every removed arrow must have wrapped that argument, possibly through other such wrappers. The head is j′ and all the η expansions at T are unchanged. Typing before identification gives the claimed alternation. This proof would fail with an arbitrary compound type in place of the fresh X′.

**A retraction.** Set X=Y=I=∀R.R→R, take s constantly the polymorphic identity and give each unselected jᵣ a constant value at the closed inhabitant c[O] (λo:O.o[T]), O=∀Z.Z. Use the separated jᵢ = λ_:I.z in the selected field for free z:T. The rest of J, applied to the polymorphic identity of type I, is a closed decoder for that field. Hence T retracts into Aᵢ(I,I) with closed maps. For Aᵢ(X,Y)=X→B(Y) one can even take B(I) by the input removal argument below, keeping X fresh until after removal. This does not bound the size of B(I). The **actual** field types already include all the type substitutions, which can contain T or something larger.

An alternating sequence need not have length one. For the local expression v x with v:X→T it does. A genuine mixed field is

    a(X,j) = λf:X→X.λx:X.j (f x),           J(a) = a id.

The three arrows on the input of a, in order of application to x, are X→X′, X′→X and X→X′. This only tests the local calculation.

## A single call at a fresh index

We now impose a shape on the carrier, but leave **both programs arbitrary**. Use new local names. For any finite System F type V(A) with at most A free put

    K(A) = ∀Z.(Z→V(A))→A         N = ∀A.K(A)→A.
    c : ∀X.(X→N)→N              d : N→∀Y.(∀Z.(Z→N)→Y)→Y
    d (c[X] j)[Y] s = s[X] j.                              (3)

Assume closed c,d and genuinely fresh X,Y,j,s. A full open Mendler rule at G(U)=∀Y.(∀Z.(Z→U)→Y)→Y with this very N as carrier implies (3) by [necessity](global-one-map.md#necessity). This use of G crosses two domains and does not assume a rule at P alone implies (3).

**Isolation.** Equation (3) implies that for some fixed closed W and closed h₀:K(W) there are terms

    E : N→∀A.K(A)→V(A)
    D : V(W)→N

closed, satisfying D (E z[W] h₀) = z for fresh z:N. Here E is uniform in A and h, and D has no z. It matters that the choice of W,h₀ precedes every observation of z.

Normalize c[X] j[A] h at fresh A,h. Its head must be h, as a j head would need a term of type X. Such a term is impossible by interpreting arrows as implication and ∀ as conjunction over both truth values, with X false and A true. N is true since at false A, choosing false Z makes K(A) false. This interpretation respects unrestricted type substitution by induction. Thus the normal form is

    h[U(X,A)] n(X,j,A,h).

Start d t[Y] s with t:N formal. At every demanded t[Wᵢ] hᵢ replace just this prefix by hᵢ[Bᵢ] vᵢ for a new independent type Bᵢ and variable vᵢ:Bᵢ→V(Wᵢ). Keep any trailing eliminations. Record the previous Wᵢ,hᵢ. The actual assignment in order is Bᵢ:=U(X,Wᵢ) and vᵢ:=n(X,j,Wᵢ,hᵢ), expanding t as the displayed normal encoder. Each opening or ordinary head β step simulates at least one β step after expansion, so this stops. No vᵢ can be called. Its argument would inhabit Bᵢ when all B's are false, Y true, and t,s and all v's true. No computation under a binder is required. At atomic Y the stop is therefore s[B] J and B must expand to X. No compound or Y works. If U were A, all assignments would use earlier types only and could not introduce X. Hence U is X and B is one specific Bᵢ.

Give **every other opening** the new free X′,j′:X′→N and use c[X′] j′ for any remaining t, including in earlier saved handlers. At the chosen opening retain X,j. Evaluate W and h arguments with their earlier assignments, even if a later W mentions Bᵢ. This is typed since the parameter to h at each individual opening is universally bound. Coalescing X′,j′ back to X,j restores the actual J, which by (3) is convertible to j. Coalescing free names preserves β-normal η-short form. It creates no application redex and cannot remove a bound variable from a freshness test. The separated J must therefore shorten to j or j′. Only j has type X→N. In particular later copies of the chosen field are allowed.

Its Wᵢ,hᵢ were fixed before the selected opening and are independent of X,j. Abstract its vᵢ from the rest of the recorded calculation, replaying later assignments with this variable. This gives a decoder D₁:(X→V(Wᵢ))→X→N. Take j = λ_:X.z, so E₁ z[A] h is n(X,j,A,h):X→V(A). Close the remaining Y,X′ by I=∀R.R→R, s by the constant identity answer, and j′ by a constant at the closed inhabitant ΛA.λh.h[O] (λo:O.o[V(A)]) of N, O=∀Z.Z. Write W,h₀ for the resulting closed choices. We have D₁ (E₁ z[W] h₀) x = z for x:X, still with X free. Merely renaming j without its type would not select the call.

### Drop the last input

Insert a fresh r:X→X to form

    D₁ (λu:X.E₁ z[W] h₀ (r u)) x.

At r=id this is z. In a β-normal form before substitution, an applied r takes a neutral argument of atomic type X and cannot take any further eliminations. Replacing r by id and contracting just these applications leaves a β-normal form. In particular, nested r applications still return neutrals. A bare r produces a lambda of type X→X where it has no argument. The resulting η expansion of z:N has no subterm typed at X or X→X, since N is closed and all freshly introduced names are distinct from X. Thus there was no r at all in the normal form. Use r constantly x and then X=I,x=id. Set E z[A] h = E₁ z[A] h x and D v = D₁ (λ_:I.v) x at those choices. This proves isolation without any principle that all I-terms are equal. It uses no parametricity axiom.

### A strictly smaller carrier

If V(A)=B with B closed, write G(B)=∀A.(∀Z.(Z→B)→A)→A. **The open one-map equation at N=G(B) holds if and only if G(B) retracts into B on an arbitrary free input.** Indeed e z = E z[W] h₀ and D give necessity. Conversely, given e:N→B and D:B→N with D(e z)=z, set

    c[X] j[A] h = h[X] (e ∘ j)
    d t[Y] s = t[Y] (ΛX.λm:X→B.s[X] (D ∘ m)).

This gives (3) by the retraction on j x and η. In particular B itself supports the one-map equation by encoding X,j:X→B as e (ΛA.λh.h[X] j) and decoding by D. So no smallest one-map carrier can be syntactically G(B). The reverse argument at N assumes the full retraction at B, not just its law on packages. When V uses A the fixed W can expand V(W) past N. Finiteness alone does not give descent there.

## The fixed observation cannot suffice at the compatibility carrier

Take specifically

    V(A) = ∀B.(B→A)→(A→B)→B.

Suppose the isolated equation holds. Test it at fresh L,k:K(L). The required head and arguments are z[L] k. We show that this forces a retraction of arbitrary L into the old W. The following is a one-reading version of [the head procedure](open-residual.md#a-typed-procedure-for-following-the-head). The field here ends in B and has no P input, so the returns differ.

### Keep the answer types apart

Use blue for D,L,k and q:V(W) standing for E z[W] h₀. Use red for E,z:N and A,h standing for W,h₀. New names below use the sending term or type as their expansion. Save each definition once in its sending context, using only previous names. Different names stay distinct locally even if the expansions coincide.

Evaluate blue D q[L] k at atomic L. Each request has an atomic local result type. Use ordinary head β and the following instructions. Save any more eliminations around the requested expression.

* At blue q[C] f d, start red E z[A] h[B] f̄ d̄. Here B is a new red atom naming C, and f̄:B→A and d̄:A→B name f,d. Request the result at B and resume in blue at C.
* At red h[U] n return to blue the term h₀[Zᵢ] nᵢ at W. The fresh blue atom Zᵢ names U and nᵢ:Zᵢ→V(W) names n. This is a return at A.
* At blue nᵢ a[C] f d use the first instruction with red n ā in place of E z[A] h. Here ā:U names a:Zᵢ. Give the request a new B,f̄,d̄ even if C was used earlier.
* At red f̄ u return to blue f u′ at W, where u′:C names u:B. At red d̄ v return d v′ at C with v′:W naming v:A. These are returns at A and at that particular B, respectively.
* When blue u′ or v′ is demanded, request its red definition at its own atom, then resume with the saved eliminations. When red ā is demanded, request its blue definition at Zᵢ. There is **no** return instruction at this blue atom. Any such request must end at a real neutral head, with the saved eliminations still pending.

The listed prefixes are mandatory by typing at a local atom. In particular the only returns at a red B are those for its own creation, except for an actual neutral stop. A red ā may have compound type U and carry a stack, but the blue subrequest is still at Zᵢ. The atom Zᵢ cannot be the result of the blue k, which ends at L.

For a termination check expand the names at their actual types. At a crossing use the following η expansions with counting identities (write id(S) for identity at S). For t:V(W) and a:S→V(W) set

    relay(t)[C] f d =
      t[C] (λv:C.f (id(C) v)) (λw:W.d (id(W) w))
    field(a) u = relay(a (id(S) u)).

In the measuring term replace h by ΛZ.λn.h₀[Z] (field(n)) and expand q by relay of E z[W] at this modified h. The new names for arguments stand for the displayed identity redexes, the two function names for the displayed lambdas, and nᵢ for field(n). These changes are βη identities. Opening q,nᵢ,h, applying a function name or demanding a delayed argument consumes at least one β step in the expanded typed computation, including under suspended eliminations. A transfer just re-presents the resulting expression in its receiving context. Thus each run terminates by strong normalization. The unmodified expansions preserve the actual result by ordinary head calculation. No choice is made by comparing two expanded types.

### Test the returned handler

The only possible source of the required head z is red. At an atomic red result, z must already have a type and handler. Since z[L] k has exactly those two eliminations, all pending stacks there are empty. The local head must be z[B] K with B expanding to L and K expanding to k up to conversion. A compound cannot expand to L. The old A does not, so B is one of the fresh red atoms above.

Apply K to a new type Z and m:Z→V(B). Its expansion must give k[Z] m. Run in red at B, stopping at its outermost return. A fresh m or z would be a wrong head. A request at blue Zᵢ cannot stop at k. The other red functions except this B's d̄ return A or a different atom. Hence the outer return is d̄ v. Its expansion gives

    d₀ v₀ = k[Z] m,          d₀:W→L, v₀:W.

The function d₀ was fixed when B was created, before Z,m. In particular it may depend on k but cannot depend on either new input. Now use fresh o:O and ℓ:L, substituting throughout

    k = ΛZ.λm:Z→V(L).m (o[Z])[L] id id
    Z = I
    m = λ_:I.ΛC.λf:C→L.λg:L→C.g ℓ.

The right side becomes ℓ. Abstract ℓ in v₀. This gives d₀ (e ℓ) = ℓ for e:L→W with d₀ independent of ℓ. But W was fixed before L. Put L = W→W and choose fresh s:W→W. With u = λw:W.s ((d₀ w) w), we get u (e u) = s (u (e u)). Finite normal forms cannot have one more free occurrence of s than themselves. This contradiction excludes (3) for all closed c,d at this N.

The order of choices is essential. At a preselected L one really can take W=L and both maps identity. An extra argument returning the fresh B from some larger type mentioning B would also invalidate the last inference. The proof uses no assumption that a supplied function evaluates its input or that it is used once.

## Limits and checks

[C152](../research/claims/C152.md) gives one finite type passing every stated depth test. [C153](../research/claims/C153.md) gives a typed pair with links at all depths but no decoder for its encoder. Neither supplies an equality on a free child. No argument here bounds the number of sites visited by the size of a type, or infers a split from links. The [compatibility result](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/5d84a80/notes/global-compatibility.md) concerns one encoder and semantic tests. The exclusion above uses the specific K and V but no formula for c or d.

Run [the bounded controls](../experiments/overnight-retraction-cycle/check_cycle.py) with `python3.12 -B experiments/overnight-retraction-cycle/check_cycle.py`. On Python 3.12.5 the 30 conversion comparisons and one expected typing rejection passed in 253 cached contractions. The [explicit checker](../experiments/positive_encoding/check.py) at base 3db4f6d (Git blob 6bf029285287336ae1f994bddf31c462a94987df) limits contractions to 20,000. The tests are deterministic. They cover selected terms only. The converse calculation uses a real split into a Church pair with an independent smaller input type. It supplies no recursive split.

In particular the two terms of C153 give d(e p) = D(λz.e(d z)) p by direct normalization, using D for that record's action. The check distinguishes e(d z) from z on a free child and d(e p) from p on a free input. The identity action itself does return p. The all-depth results are taken from the records, with no Lean run here.

**Open.** Can one isolate a single observation before the fresh child test when other handler arguments can already supply terms at a newly opened index? The simultaneous-false argument for K fails, for instance, with an additional P(Z) field. This is precisely a place where the local projection and a real constructor history differ.
