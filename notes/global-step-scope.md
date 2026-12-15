# What has to cross the local scope of a step?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7736049076) · local 7bf6e9dc320e5559672e431d5503acf0111e6a43, main 0a0336f.

## Route

Return to an arbitrary closed finite T, constructor C and recursor R satisfying the full open law at E(X)=N→Option(Z(X)), Z(X)=∀A.(X→A)→A. Use the [previous definition of N](global-typed-lists.md#a-fixed-positive-body-with-a-uniform-observation). The [one producing call](global-actual-step.md#which-methods-can-contribute-to-the-recursor) was obtained in a chosen presentation. Take the actual λ binders around the step in the long form of R[Y] g instead. At a site used after an arbitrary finite history, the [scope equation](global-continuation.md#retaining-the-entire-scope-of-each-site) gives actual assignments to those binders making both j the identity and q the current arbitrary payload. Test j at an independent fresh variable of T. Test q on the same assignment at fresh eliminations, in particular after the initial payload has been fixed. Seek a joint requirement on the types of those binders which cannot be met by passing T privately as a type parameter.

The plain iterator uses a direct E(X) field. It has the entire payload without any first-map obligation. Check this case first and compare the two reader controls. Keep actual local term arguments distinct from instances supplied in their types. Check independent readback and pivot at the exploration limit if the origin in the carrier remains uncontrolled.

## One occurrence supplies each whole payload

Use the notation of [the scope equation](global-continuation.md#retaining-the-entire-scope-of-each-site). In particular the kᵢ are fresh, independent steps receiving **every** binder Δᵢ above their sites, and the final three arguments are still the first map, recursion and payload. Write

    k⁰ = k,     kᵐ⁺¹ = Ψ(kᵐ,pₘ),     iₙ = φⁿ(a).

Each step has result Y. Given the earlier payloads p₀,…,pₙ₋₁ and the current payload p, let δⁿ(k,p) be the tuple at the outer k head in F⁺(kⁿ)(C p). Start with ρ(kⁿ,p) for site a and apply the context changes ρᵢ at kⁿ⁻¹,pₙ₋₁ through k⁰,p₀, in that order. This supplies Δ at site iₙ. The image of V there is T. In particular

    F⁺(kⁿ)(C p) = k_{iₙ}·δⁿ(k,p) id (F⁺(Ψ(kⁿ,p))) p.              (1)

Put a fresh y:Y in place of all fully applied steps by using constant functions. Use superscript 0 on j,q,ρ to mean this substitution and write Uᵢ for the corresponding context change. Until specializing an equation keep Y free. The local argument identities of the [scope proof](global-continuation.md#what-follows-just-from-the-recorded-tuple) are

    jᵢ⁰(δⁿ(k,p)) = id             qᵢ⁰(δⁿ(k,p)) = p,                i=iₙ
    q_{φ(i)}⁰(Uᵢ(w,Δᵢ)) = qᵢ⁰(Δᵢ).                               (2)

In the first line one may change just the step names in the argument expressions. On merging them with the ones in δ the two normal forms contain no step. The second line uses that Ψ preserves the vector of constants. The type image of V_{φ(i)} in Uᵢ is Vᵢ.

Take the long normal form of qᵢ⁰. At **each free occurrence** of a term variable from Δᵢ use the corresponding term entry of δⁿ with separate names for the current p, all the earlier inputs and the vector k. The type entries agree because type expressions have no term dependence. The result is exactly one of these fresh p's, up to conversion. Indeed identifying free names preserves long normal form, and the expansion of the free p in (2) has just one p, no earlier input and no k. Denote the selected occurrence by hₙ. This is an open equation at independent previous inputs. It persists after any specialization, also when Y becomes a function type. The first equation of (2) for j remains an identity even with all the occurrences separated, since neither p nor k occurs in its long answer.

**The pairs (iₙ,hₙ) are eventually periodic.** To compute their transition use just the second line of (2). Give each free Δᵢ term variable inserted by Uᵢ a name marked with the occurrence in q_{φ(i)}⁰ which received that copy of Uᵢ. The long normal form gives qᵢ⁰ with one such mark at each free Δᵢ occurrence. Read at hₙ to get hₙ₊₁. To see why this works, use the constant steps. Prepending an **older** payload w to the history gives the tuple Uᵢ(w,δⁿ) since this change acts last. In the marked form substitute the entries of δⁿ with the p name for each mark. By separation at n the answer has the name marked at hₙ. By separation at n+1 the same answer has the name of hₙ₊₁. The transition is on finite lexical occurrences. No assumption of a single dynamic use, or of a permutation of fields or sites, is involved.

In particular, for every n there is an open retraction of E(T) into the type of this **one** field after its actual type substitutions. Encode by its term entry at constant steps, and decode by qᵢ⁰ with just that occurrence given the argument. Other term entries can be fixed at any payload. The type can vary with n.

## Replaying a different payload at a live call

**Ordinary result.** At every pair in the periodic part, let A be the type of its selected term variable in Δᵢ. It is impossible that

    A = H(Y,Vᵢ)

for any type template H with just Y and its distinguished parameter free, in which that parameter occurs only negatively or is absent. This includes a closed field of **any size**, and includes all types using only Y. There is no restriction on the other variables of Δᵢ or on how their values depend on earlier calls. In particular, for Vᵢ=X with only X,Y free in A, a positive X is necessary in the very field carrying the payload. The argument uses j on the live input even when the other fields are held fixed.

### One finite state and a count

Use an answer type Y=L→B where B is a fresh type and L=∀R.(R→R)→R→R is the Church numeral type. Use a fresh y:Y for the constant steps. The state for an auxiliary calculation is the finite sum, indexed by all sites i, of the packages

    ∃(type entries of Δᵢ). (term entries of Δᵢ, d:T→Vᵢ).

For example the sum can be ∀R.K₁(R)→⋯→Kₘ(R)→R, where Kᵢ(R) abstracts the original mixed Δᵢ, then d, then returns R. All references to Y in these types use L→B. L has no dependence on the state. Only the introduction followed by elimination equation of these packages and the ordinary numeral iterator are used.

Given an artificial current input v:E(T) start at a with ρ⁰(v) and identity. The original changes act from the latest input to the earliest. By the separation above the replay can use **nil for every earlier input** independently of the live history. At state i apply Uᵢ(nil,−), changing to site φ(i) and carrying d unchanged. This is well typed by the type image equation in (2). Iterate at the state type. By induction the final tuple after n changes is precisely δⁿ(constants,v) with nil history. The d is identity at T. All this is System F code with a fixed finite type, even if some actual private types vary without bound.

### A run with an unbounded number of leading applications

Suppose the indicated pair returns at n₀ and then every m>0 steps. Use nil, the constant none, at those positions. At other positions put

    pₙ = λ_:N.some (η (C pₙ₊₁)),         η x[A] l = l x.

These are finite closed terms by backward definition to the next nil, including for any initial prefix. At each chosen position the artificial v is the same constant some of η(C pₙ₊₁), including when m=1.

Define a single vector k of the full scope types at Y=L→B. At site i it receives Δᵢ, j, s, q, then a count l:L. It always wraps the result in a fresh f:B→B. To read a child from a payload at Vᵢ take the option at zero and, on a success z, return

    z[B] (λx:Vᵢ.s x (succ l)).                            (3)

At other sites use this child reading on q with default y l. At the selected site try q first too, but on none do the auxiliary calculation with l,v above.

Open its resulting package at answer B. For all indices other than i give the default y l. In the i branch distinguish the received scope Δ′ and V′ from the live scope and Vᵢ. The shadow supplies an entry of H(Y,V′) at the selected field and d:T→V′. Use the negative action of H on

    d ∘ j : Vᵢ → V′

to obtain H(Y,Vᵢ). Under arrows reverse the direction in the argument, and under a universal abstract and instantiate at the same fresh variable. Thus at identity this action is identity by βη. In the live expression qᵢ⁰ change only occurrence hₙ to this term. Use the resulting payload for the child reading with default y l. The branch needs no inhabitant of the abstract Vᵢ. All branches are well typed before supplying the actual history. In particular the two existential scopes are never identified in code.

Let lₙ be the Church numeral for n. By (1) the term Mₙ=F⁺(kⁿ)(C pₙ) lₙ uses precisely these live fields and j=id, s=F⁺(kⁿ⁺¹), q=pₙ. At a chosen position the replay has the same site and actual V′=Vᵢ=T, with d=id. The new term at the occurrence is the entry for the artificial v and constant steps. All other entries are for the live k, history and pₙ. The separated equation gives v as the new payload. At every other position the live payload already gives the child. Therefore

    Mₙ =βη f Mₙ₊₁.

All of these terms have the same free parameters. The finite long normal form of M₀ would have arbitrarily many consecutive leading f's. This contradiction proves the result.

### A check with changing histories

**Lean question.** Does the numerical contradiction still follow if the number of leading f's can depend on the entire history as well as the count and current payload, and a replay is available only on one progression?

**Pass.** Lean v4.33.1, one thread, from formal/ on local 7bf6e9d with `lake env lean --stdin`. `Scope17.loop` used propext and Quot.sound. The initial simpler check omitted history dependence. That hypothesis on the measure need not hold. Here take S to consist of infinite sequences of payloads, latest first, initially all nil, and u to prepend the input. At n use just the first n entries to form kⁿ in chronological order. The function w counts leading f's of F⁺(kⁿ)(C p) at the numeral n. A push gives the ordinary decrease at **every** history. At the selected progression and nil the separation proof gives the second decrease at every history too. Put gap=m−1. The checked lemma takes the decreases as hypotheses. It does not check the scope equations or their use in System F.

<details>
<summary>Input including the history change</summary>

```lean
import Init
namespace Scope17
variable {P S : Type}
def chain (push : P → P) (empty : P) : Nat → P
  | 0 => empty
  | n+1 => push (chain push empty n)

theorem loop (push : P → P) (empty : P) (init : S)
    (w : Nat → S → P → Nat) (u : S → P → S)
    (step : ∀ n s p, w (n+1) (u s (push p)) p < w n s (push p))
    (start gap : Nat)
    (replay : ∀ i s, w (start + (gap+1)*i + 1) (u s empty) (chain push empty gap)
        < w (start + (gap+1)*i) s empty) : False := by
  have run (n k : Nat) (s : S) :
      ∃ t, w (n+k) t empty ≤ w n s (chain push empty k) := by
    induction k generalizing n s with
    | zero => exact ⟨s,Nat.le_refl _⟩
    | succ k ih =>
      rw [show n+(k+1) = n+1+k by omega]
      obtain ⟨t,h⟩ := ih (n+1) (u s (push (chain push empty k)))
      exact ⟨t,Nat.le_trans h (Nat.le_of_lt (step _ _ _))⟩
  let height (i : Nat) (s : S) := w (start+(gap+1)*i) s empty
  have down (i : Nat) (s : S) : ∃ t, height (i+1) t < height i s := by
    dsimp [height]
    rw [Nat.mul_succ,show start + ((gap+1)*i + (gap+1)) =
        start+(gap+1)*i+1+gap by omega]
    obtain ⟨t,h⟩ := run (start+(gap+1)*i+1) gap (u s empty)
    exact ⟨t,Nat.lt_of_le_of_lt h (replay i s)⟩
  have bound (i : Nat) : ∃ s, height i s + i ≤ height 0 init := by
    induction i with
    | zero => exact ⟨init,Nat.le_refl _⟩
    | succ i ih =>
      obtain ⟨s,h⟩ := ih
      obtain ⟨t,e⟩ := down i s
      exact ⟨t,by omega⟩
  obtain ⟨s,h⟩ := bound (height 0 init + 1)
  omega
#print axioms loop
end Scope17
```

</details>

## Falsification and boundary

The bare iterator takes T=∀Y.(∀X.(X→Y)→E(X)→Y)→Y. Its constructor sends the handler T, the recursive call using the same handler and the input. The iterator supplies the free step. The one occurrence of the local field at E(X) is the selected one at all depths. It is positive in X. This control does not use the first map.

For a more sensitive test put Bool for the usual two selectors. Give the handler a bit b and u:Bool→E(X) in place of that field. Supply the free step with

    b[E(X)] (u true) (u false).

The constructor starts with true and a constant payload, and in the recursive call uses a handler that negates the bit and precomposes u with negation. On **open** b,u these changes preserve the displayed expression. They exchange which of the two uses of u carries the fresh input. There is just one site. In particular the period of the pair cannot be replaced by the period of the site.

[Probe](../experiments/global-projection/scope_replay.py) at 7bf6e9d with these additions, Python 3.13.13, SHA-256 `6a8710dbf987f71eb044f89b32034405118d282bbfd563d0ce4bc4809f7fb177`. Run `python3 -B experiments/global-projection/scope_replay.py`. All 21 checks passed with 4,109 cached contractions. The normalizer has a 20,000 contraction limit. The test includes the scope equation on this iterator, the open occurrence transition and the selected input at depths 0 through 5. A separate local calculation tests the replay using two packages with independent hidden types. It uses T=I=∀A.A→A, V=X, a supplied map I→X as well as the first map, and field Bool→Y→X→E(I). They are identities on the displayed instances. Changing the first occurrence supplies the artificial input at even steps and leaves the live input at odd steps. There is no proposed recursor at I. Joint and Binary pass the scope and second-call tests for their actual iterators and the open recovery equation for their actual decoders. Neither is used as a solution of the full law.

Independent readback checked separation, the direction of the occurrence transition, live and replayed type scopes, the transport and the finite state. The proof first kept the actual history as a list. Separating the earlier variables as well allows just a numeral on the replay side. The scopes can still grow at each opening.

**Open.** The test addresses a field of an arbitrary full recursor without any method decomposition. If the field has a local variable outside V, even its actual type can be much larger than any written argument. A positive occurrence of X in E(X) would require the opposite direction from the actual first map for the simple replay above. The decisive question is whether a positive field can always resist replay while transporting exactly the open payload and supplying the full identity through the same scope.

## The selected field can be just X if a stronger split exists

[Follow-up](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7736570339) from 81e8b48, main 0a0336f. The [index obstruction](global-typed-lists.md#a-variable-that-must-be-sent-through-the-index) rules out a recovery of the input at E(X) from D(X) and the identity first map, in the absence of other fields. Can the same proof apply just to the selected occurrence, since the other fields can all be held independent of p? Test a field carrying a code with a companion function able to read it. To test actual recursion one needs the code to be distinct from the constructor, and the selected occurrence to recur. A procedure giving a recursive child from arbitrary such local fields would supply the missing step in the replay proof.

### Two possible fields

Let H(X) be D(X) or just X. Use maps w_X:X→H(X), r_X:H(X)→Option(X) with r_X(w_X x)=some x. For D use constant some and application at zero. For X use identity and some. Write

    K(V,A) = ∀X.(X→V)→(X→A)→(X→E(X))→H(X)→A
    F(V)   = ∀A.(E(V)→A)→K(V,A)→A.

F is positive in V. **Assume** a closed finite T with closed c:U→T, d:T→U for U=F(T), with d(c u)=u on a free u. The assumption is necessary for a universal positive solution, for either choice of H. No such split is known here. It implies the following full solution of E at U.

    box p[A] m k = m (E(c) p)
    b u = u[E(U)] (E(d)) (ΛX.λj s l h.nil)
    C p[A] m k = k[U] c (λx:U.x[A] m k) b (w_U (box p))
    read_X l h = (r_X h)[E(X)] nil l
    R[Y] g t = t[Y] m₀ (ΛX.λj s l h.g[X] (d ∘ j) s (read_X l h)).

Here m₀ ignores its E(T) input and returns g[O] (λx:O.x[U]) (λx:O.x[Y]) nil, with O=∀A.A. Each map E(f) is the structural action, applying f under the two continuations. Its composition and identity laws follow by β and both η rules. Directly

    b (box p) = E(d) (E(c) p) = p,
    R[Y] g (C p) = g[U] id (R[Y] g) p.

On box p the same R reaches the other handler at O. In particular reading a code need not give a value on which the recursor performs the required step.

In the long form of R[Y] g the handler supplied to t has its own local X,j,s,l,h. Its displayed step is the root source. On the constructor it receives U,c,the recursive function,b,w_U(box p). The recursive function calls its new input with the **same two handlers**. So the site in the handler for K is its own source at every update. In the decorated equation the old t is still recorded, but the inner handler binders are forwarded unchanged at the corresponding site. The local payload expression uses just l and h. The code containing p comes from h and the function b is independent of p. For H=X even the single bare X variable can therefore carry the entire open input. The other field has essential work to do even though it supplies no surviving occurrence of p.

### No local way back to a constructor

At current input nil, let the local variables take the values above. Allow the old t to be any term of U and s any term at the actual function type. One may also give the first map id, current payload nil, extra parameters whose types do not mention the local X, and any number of independent replays. **No term at the local type X in this context can specialize to C q for any q.** Here X is abstract when writing the term. The result also permits using the local fields through other polymorphic programs.

Use typed terms modulo βη at actual types, in a fixed ambient context. For simplicity replace all ambient free term variables by applications of one free o:O. This preserves any alleged equality to C q, with the same substitution in q. Free type parameters can be closed at O. Take as candidates at each type all subsets containing every neutral headed by o, with any well-typed list of eliminations. Arrows and universals use the ordinary passing tests over actual terms and over actual types with such candidates. Interpretation stays in these candidates by induction, since extending an o spine retains its head. The substitution lemma for types and then the typing lemma follow by induction as for the [list tests](global-typed-lists.md#a-term-model-with-extra-forbidden-answers). In particular o passes, and every ambient term passes its ordinary type under canonical assignments. Take any answer parameter at its canonical assignment. If s is to be arbitrary at U→Y this suffices, since we restrict its input.

Interpret X at U by the neutral set just described together with **one** more element, box nil. This is a subset of the ordinary interpretation of U. Thus both c and the identity pass as maps from X. The field w_U(box nil) passes H(X) by typing w. On box nil the function b gives nil, which passes E(X). On an o head its first elimination retains that head, so b passes X→E(X) as well. All terms typed at the local X consequently have values in this set. On fresh A,m,k a C q has head k, while box nil has head m and an o head remains o. This proves the exclusion. The argument permits an arbitrary input-independent helper context. A hidden scope which supplies **additional** fields mentioning the live X would need a fresh passage check.

The countertest is conditional on a split at F. Thus an unconditional exclusion of all these actual recursors with the selected field D(X) or X would itself rule out a positive body across all representations. The construction shows why passing all other fields as fixed parameters in the index obstruction is unsafe.

### What is unconditional

For the two argument equations alone a full E solution on any M already supplies such fields, even with two disjoint tags. Let C₀,d₀ be its constructor and decoder. Use the closed prefix operations of the [list proof](global-typed-lists.md#a-fixed-positive-body-with-a-uniform-observation) at Z(M). Put P₀ p equal to p with none inserted at zero, and P₁ p equal to p with some (η(C₀ nil)) inserted there. Here the prefix operation J takes the specified option at zero and returns p n at s n. Each prefix returns p on dropping one. Their images are disjoint by testing the option at zero with the two selectors. Define

    C p = C₀(P₀ p)       box p = C₀(P₁ p)       b u = drop(d₀ u).

Use j=id, l=b and h=w_M(box p). The same two local equations hold, including read_M l h=p. For this version the proof for o heads cannot be assumed, since d₀ need not forward neutral inputs. Take an empty ambient term context. Restrict to closed tests and parameters with closed assignments and use all predicates including the empty set. The singleton {box nil} at M works immediately because b(box nil)=nil. This last argument about the prefixed variant only asserts exclusion for such assignments. A full law for C follows by changing the step of the old recursor to drop one at every type. But its response to box p is also a full step on p. This example does **not** establish that h occurs in that recursor or that it is safe to ignore calls on box p. Those are reasons for using the F construction above.

### Reader variants and direct checks

There are unconditional examples of the recurrent occurrence in **iterators** with ordinary recovery. In [the two reader terms](../experiments/global-projection/spines.py) let P(X) denote respectively ∀B.B→X or Bool→X. Replace the internal iterator step type everywhere by

    K′(A) = ∀X.(X→A)→(X→P(X))→H(X)→P(X)→A.

Keep the external step type ∀X.(X→A)→P(X)→A. Write M for the resulting carrier, with the same reader and iterator slots at each package. Keep the first slot of each constructor and the decoder program with these type changes. The second slot accepts a K′ handler. For the outer package binder A, opening types B, and maps u:B→A and v:A→B, write k for the outer package handler at A. Supply the following arguments to K′, with the two constructors distinguished by the first type argument.

* For C p supply M, λx:M.v(x[A] k), the decoder, w_M(box p), p.
* For box p supply I=∀Z.Z→Z, the constant function returning v(z[A] k) with z obtained by reading p at I and identity or at true, the constant function returning the constant reader of the identity at I, then identity at I for H=X or nil at I for H=D, and that same constant reader.

The decoder ignores this second slot and returns p in both cases. In the iterator use the same second-slot extraction as before with the handler sending X,s,l,h,q to the external step at X with s and (r_X h)[P(X)] q l. Thus one open iteration step at C p gives the new iterator and the original p. At box p the tag is I instead of M. For H=X the payload reduces to l h. With D the live h always returns some. Even giving an independent fallback in that call leaves the open result p. The code branch makes no recursive call on its own constructor. These are variants of the controls, with different carrier types and no claim of a first map.

The revised [probe](../experiments/global-projection/scope_replay.py) at 81e8b48 with these additions, Python 3.13.13, SHA-256 `c3f57b9b4e58f5b56c5f2dababa18aa02969c8aa46d8ac9e719e333bd461d25d`, passed 49 checks in 18,850 cached contractions under the same command and limit. The earlier 21 are included. With free c,d it checks b(box p)=E(d ∘ c)p and the exact projected equation

    R[Y] g (C p) = g[U] (d ∘ c) (R[Y] g) (E(d ∘ c) p).

It also checks the other branch and identity action independently. It does not presume the existence of a split. Each of four reader variants passes open recovery for both constructors, the scope and iteration tests, tag distinction and independent fallback. Independent review checked the conditional construction, recurrent site and singleton argument for D. All these general results are ordinary arguments.

**Open.** The obstruction to a replay can lie in the fixed function supplied alongside the actual code. Following just the field carrying p would discard the function that reads it. The remaining implication would have to control the first map of the full law through an arbitrary implementation of the split, or exploit a different global property.
