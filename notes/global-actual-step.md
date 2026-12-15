# How much of the actual recursive argument must be recomputed?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7734147364) · local eebef04b8783c43112150108924b818b9a11cc30, main a02aa9f.

## Route

The [index test](global-typed-lists.md#what-if-the-translation-also-reads-the-recursive-argument) excludes a translation of steps that works on a free l. The actual recursive argument is a specific program. A term of the right type can obtain that program just by ignoring l and including another copy of its closed definition. Try to distinguish this case from real use of l on an arbitrary number of successive calls. The [recurrence of step positions](global-continuation.md#proof-by-keeping-the-independent-step-heads) by itself only constrains type operands and allows a single variable. Test which of these positions can come from a supplied function.

A first idea was to forbid the result of the actual program directly while letting its input pass the closed type. If g also passes its step type this is inconsistent with typing the closed program. Instead use the actual program in a **substitution on observations** and retain a separate variable in the test itself. Check the last input with a new free payload and work backwards with real ancestors. A claim about finite unfoldings alone would also have to deal with the [loss at the last input](global-recurrence.md). Seek a proof that a complete open program can be recovered without that use of l, test first against both reader controls, and pivot at the exploration limit. The ultimate question is still the original full law across all representations.


## Recovering a closed recursor from a fixed point at the actual program

Let N be C046's index, O option, D(X)=N→O(X), Z(X)=∀A.(X→A)→A, and E(X)=D(Z(X)). Write η x[A] f=f x. Fix an arbitrary closed finite T and closed terms

    K(Y) = ∀X.(X→T)→(X→Y)→E(X)→Y
    C : E(T)→T
    M : ∀Y.K(Y)→∀X.(X→T)→(X→Y)→D(X)→T→Y
    q : D(T).

Suppose a closed R:∀Y.K(Y)→T→Y exists such that, for r=R[Y] g,

    r (C p) = g[T] id r p                 M[Y] g [T] id r q = r.     (1)

Both are open βη equations, with p,Y,g independent. The second assumes reproduction of the actual recursive program on a **free input**, without any equation on other recursive programs.

**Result.** From T,C,M,q alone one can recover a closed recursor for E at T with this very C. The procedure terminates under (1). It only normalizes expressions with a dummy for the recursive input, successively reads the recursive field of the full step, and deletes some subexpressions of type Y. It need not return R. No hypothesis of smallness or absence of a full solution inside M or q is made. In particular M can ignore all its later inputs and just return R[Y] g. This is an elimination of reliance on one supplied argument, not a contradiction from (1).

### Replacing the recursive input

Take a fresh ρ:T→Y. Write

    B₀ = M[Y] g [T] id ρ q.

Successively apply Bᵢ to C pᵢ with a new free pᵢ:E(T). Consider β-normal η-long forms and the [typed-endpoint comparison](../sources/child-transform.md#normal-forms). We claim that at **every** finite depth the result has the form

    Bᵢ (C pᵢ) = g[T] id Bᵢ₊₁ pᵢ.                                    (2)

The recursive function is the **second** term argument after the type operand. Earlier variables may still occur in Bᵢ₊₁. Each Bᵢ becomes r on replacing ρ by r.

Indeed the assertion about replacement starts by (1). At each stage the result after replacement is g[T] id r pᵢ. Before replacement there are only two possible heads, g and ρ. Other free heads would remain neutral. A head g already has type operand T. Its first and last arguments already give id and pᵢ. To see this, an outermost application of ρ in either would be at the free atom Y. On replacing ρ it still gives a term of type Y. No enclosing neutral changes head, and no β step at this atom can erase surrounding code. The long forms of id at T and pᵢ have no such position since their types are closed and the variables expanded are independent. Short partial spines can be read long throughout. Thus a head g gives exactly (2) and the next replacement property.

It remains to rule out a first head ρ at some k≥0. Put wₖ=w for a fresh w:E(T) and for i<k form

    wᵢ = λn:N.some (η (C wᵢ₊₁)).

Substitute wᵢ for pᵢ only **after** obtaining the equations up to that failure. In place of (2) at k the answer is ρ u for some u:T. Let d:T→E(T) be R specialized at E(T) and the step g_d mapping its input along the first map by E. The action preserves identity by η, so d(C x)=x. Use the substitution

    θ = [ Y := E(T), g := g_d, ρ := d ].

Since the answer after replacing ρ by r is the actual open step at w, we have d(uθ)=w.

### A typed test for a call of ρ at the last input

Use the [two-endpoint test model](global-typed-lists.md#a-variable-that-must-be-sent-through-the-index) in context Y,g,ρ,w. The endpoints are T and Y. Forbid at T exactly the terms v with d(vθ)=w. Forbid at Y the terms generated by the following clauses modulo conversion.

    ρ v is forbidden if d(vθ)=w.
    g[T] id b wᵢ is forbidden if b (C wᵢ₊₁) is forbidden, for i<k.   (3)

Here b is any term T→Y in the context. Use finite derivations. No typing predicate is invoked in these clauses. As before admit all intersections of tests by typed lists, including empty lists at the two endpoints. Call the empty-list avoidance predicates Q at T and P at Y.

With Y assigned total, every variable passes. The heads g and ρ always return a value of Y. For w, a failing test in the interpretation of E(T) would have to use a nonempty list. At Y a w head is absent from (3). At T the specialized neutral s=w·Ω with nonempty Ω cannot give d s=w. Normalize d x at a fresh x:T and put s for x. This creates no β redex, since s is neutral. A surviving w coming from the head of s retains its nonempty prefix. No η contraction removes the prefix, since its operands were supplied outside all binders of d x. If x disappears there is no w. This proves passage and hence every term at the closed T passes by typing. In particular Q is included in this interpretation.

Now g passes its step type with answer predicate P. Otherwise a failure must use one of the second clauses of (3). Let W at T be the choice made in that application. Since wᵢ passes E(W), C wᵢ₊₁ belongs to W. In detail, take any defining list Ω of W ending at H, either Y or T. Test the option at zero with the empty-list avoidance predicate at H. Give the passing default C nil at T or ρ (C nil) at Y, where nil is the constant none at E(T). In both cases d(C nil)=nil≠w. As branch supply λz:Z(T).z[H] (λx:T.x·Ω). It passes by the definition of W and the universal test for z. The resulting answer tests exactly C wᵢ₊₁ against Ω. Thus b would have to pass on C wᵢ₊₁, contradicting (3). This also covers a choice W whose inhabitance was initially unknown. Clearly ρ sends Q into P.


### A closed q cannot carry the last free payload

We need q to pass D(Q), although Q omits some terms at T. Suppose it fails. With an actual index n:N witnessing failure already substituted, normalize

    (q n)[A] a f

at fresh A,a:A,f:T→A. As in the [index proof](global-typed-lists.md#recovering-a-retraction-from-the-failure), there are specializations V,a′,f′ and a final test Γ for which the answer is forbidden. Here a′ passes the chosen predicate and f′ sends Q into it. Head a is impossible. Neither ρ nor g can give the abstract A. Head w would survive all eliminations, ruling out (3) and also the T test by the nonempty-prefix argument. Thus we have f U with d(U′θ)=w.

Apply the opacity argument of the index proof to d(Uθ) at E(T), with the specialization Vθ,a′θ,f′θ. We have d(Uθ)=w already at the abstract A,a,f. Instantiating at T with C nil and identity therefore gives an open retraction E(T) ≤ N by

    w ↦ nθ                 j ↦ d ((q j)[T] (C nil) id).

In fact nθ has no remaining free term variable except w. This is exactly the [Lean-tested impossibility](global-typed-lists.md#the-contradiction-at-n) D(Z(T)) ≤ N. Thus q passes D(Q).

Apply M under the answer interpretation P at the instance T,Q, with identity, ρ and q. Apply the resulting function to C w₀ which passes the closed T. The result must pass P. But (2) up to k and the final head ρ u give a finite derivation of its prohibition by (3). For k=0 only the first clause is needed. This proves (2) at all depths. The use of θ was confined to testing terms. We never demanded that d or r fail a test on a passing argument with the step itself passing.


### From all finite unfoldings to one exact program

Replace ρ by λ_:T.y with y:Y fresh. Let Aᵢ be the long normal form of Bᵢ after this replacement. Each Aᵢ is obtained from the fixed long normal form of r by deleting some subexpressions of type Y and putting y at those positions. Indeed take the outermost ρ calls of the long form before replacement. With r supplied for ρ they give terms of type Y in the corresponding positions of r. They can change nothing outside, since Y is atomic. With the constant supplied each gives y instead. No earlier payload survives because r contains none. Thus there are finitely many possibilities, all typed with just Y,g,y free.

On this sequence the operation

    A ↦ normalize A (C p) and take the b in g[T] id b p

is deterministic up to renaming. Here p is fresh on each use. By (2) this sends Aᵢ to Aᵢ₊₁. Iterate to a repeated form and use the cycle alone. Combine its forms by deleting a subtree whenever **any** of the forms has the dummy y there. This is computed directly on the forms by agreement until a y is reached. Write A* for the result.

To justify the combination, mark each subexpression of result type Y in the long form of r by wrapping it with its own fresh variable of type Y→Y. Apply the marked form to C p and normalize. At an atom Y the marks cannot be applied further or affect a head choice elsewhere. Restoring each mark as identity recovers the unmarked long output, with chains of marks erased. Restoring any subset as constant y and the rest as identity has the same effect except that each selected mark erases the subtree below it. In detail, start with the marked β-normal long output. Each marked application is saturated at Y. A restored mark contracts locally, exposing another long form at Y or just y. This cannot create a redex beyond the chain. The argument also works under fresh introductions. Thus taking a union of deletions before application gives exactly the union of deletions after application. Nested deleted positions need not be visible in every form.

For the cycle, each output is g[T] id Aᵢ₊₁ p. Combining these outputs retains the head and gives g[T] id A* p. This proves A* (C p)=g[T] id A* p. The dummy may be supplied without R. Put V=∀A.A and use

    y = g[V] (λx:V.x[T]) (λx:V.x[Y]) nil

with nil at E(V). Abstracting Y and g yields the promised closed recursor. Removing all transient deletions at once along with those in the cycle is not justified by this proof. The outputs of the cycle alone run over precisely the same set as its inputs.


### Lean test question

Does the union over just one repeated interval give a fixed deletion set even when an output position is affected by **any one** of several tagged positions, including tags at ancestors that hide it?

Represent a deletion by marking every missing position including all descendants. A resulting position a is deleted if any marked source x occurs on its path, including at a itself. Use the wrapper calculation above with exactly this convention, tagging all the descendants too. The analogous relation for destruction of the outer head is called bad. The cycle lemma takes these relations as inputs. It does not require the map on positions to be single-valued, injective or total.

**Pass.** Lean v4.33.1 via `lake env lean --stdin` from formal/ at eebef04, one thread. `ActualMasks.cycle` used propext and Quot.sound. This checks the interval argument with the transition and safety assumptions displayed, not their derivation from the syntax.

<details>
<summary>Interval argument</summary>

```lean
import Init
namespace ActualMasks
variable {A : Type}
def step (reach : A → A → Prop) (d : A → Prop) (a : A) :=
  ∃ x, reach a x ∧ d x
def erase (m : Nat → A → Prop) (lo hi : Nat) (x : A) :=
  ∃ n, lo ≤ n ∧ n < hi ∧ m n x
theorem cycle (reach : A → A → Prop) (bad : A → Prop) (m : Nat → A → Prop)
    (change : ∀ n a, m (n+1) a ↔ step reach (m n) a)
    (safe : ∀ n a, m n a → ¬bad a)
    (lo hi : Nat) (lt : lo < hi) (same : ∀ a, m lo a ↔ m hi a) :
    (∀ a, erase m lo hi a ↔ step reach (erase m lo hi) a) ∧
    (∀ a, erase m lo hi a → ¬bad a) := by
  constructor
  · intro a
    constructor
    · rintro ⟨n,l,h,u⟩
      obtain ⟨j,p,q,v⟩ : ∃ j, lo ≤ j ∧ j < hi ∧ m (j+1) a := by
        by_cases e : n = lo
        · subst n
          exact ⟨hi-1,by omega,by omega,by rw [show hi-1+1 = hi by omega]; exact (same a).mp u⟩
        · exact ⟨n-1,by omega,by omega,by rwa [show n-1+1 = n by omega]⟩
      obtain ⟨x,r,t⟩ := (change j a).mp v
      exact ⟨x,r,j,p,q,t⟩
    · rintro ⟨x,r,n,l,h,u⟩
      have v := (change n a).mpr ⟨x,r,u⟩
      by_cases e : n+1 = hi
      · rw [e] at v
        exact ⟨lo,Nat.le_refl _,lt,(same a).mpr v⟩
      exact ⟨n+1,by omega,by omega,v⟩
  · rintro a ⟨n,_,_,u⟩
    exact safe n a u
#print axioms cycle
end ActualMasks
```

</details>

## Consequence for a translation between bodies

Suppose a solution C₀,R₀ for D at T is used to give a solution for E at the same T by

    C p = C₀ (i p)            R[Y] g = R₀[Y] (L[Y] g).

Here i:E(T)→D(T) and L sends a K(Y) step to one with body D. Suppose that on **generic** X,j,l,v the long normal form of (L[Y] g)[X] j l v has head g. Its first operand S becomes T at X=T by the two open laws. If S mentions X it has to be X, and the [previous payload obstruction](global-typed-lists.md#what-if-the-translation-also-reads-the-recursive-argument) rules this out. Otherwise S=T, including before instantiation. In this case take for M the recursive field of this head abstracted over Y,g,X,j,l,v. Its result is already T→Y. Take q=i nil. The two laws and head inversion at nil give exactly (1). Thus **the translation already provides enough code to recover a full solution without the invocation of R₀**. The recovery procedure uses C₀,i,L and no reference to R₀ as an extra input. It puts no bound on the code stored inside any of these terms. In particular it cannot exclude a construction that independently supplies an E solution in its inputs.

The argument about deleting the supplied recursive argument also applies directly to the same body E=D. In that version take ancestors wᵢ constantly some (C wᵢ₊₁) and apply Ω directly in the option branch, without η or the elimination of z. The index contradiction is D(T) ≤ N.

A head g on generic arguments is a genuine condition. For instance the body of a translated step can first inspect v at o, before selecting any g. After a particular substitution for v the selected branch may contain a g, or may call l. Generic head inversion says nothing about such a step.


## Positive and negative tests

The [probe](../experiments/global-projection/actual_step.py) uses ordinary open iteration. Put

    V=∀A.A        H(B)=∀X.(X→B)→E(X)→B
    U=∀B.H(B)→B→B→B
    e(B,h)=h[V] (λx:V.x[B]) nil
    r t=t[Y] g (e(Y,g)) (e(Y,g)).

At inputs B,h,a,b define the constructor by h[U] (λt.t[B] h b a) p. This is a genuine iteration law, since the two values in r coincide. Take s:U returning e(B,h) and q constantly some s. Replace the first e(Y,g) in r by a test of q at zero with default e(Y,g) and branch ρ. The test makes sense at generic X,q:D(X),ρ:X→Y. On the fixed q and actual r the result is r s=e(Y,g), as needed. In the dummy reading the two slots swap at each step. Neither individual deletion is a fixed point. Deleting both gives an open law.

In the second program use the recursive field λt.t[B] h (e(B,h)) b. Now the deletion vanishes after one step and the original r is restored. Taking the union over the whole sequence would keep that first deletion and violate the law. Both tests substitute the actual program back into the open expressions and also compare the computed cycle with the open law. They are controls for the argument from (2).

For the actual Joint and Binary iterators, write r for the iterator at g. Test q at zero with default r t and branch ρ. On a fixed nil this gives r t even on a variable. If q can instead depend on the **current t**, taking q constantly some t makes the answer ρ t and the same restoration at ρ=r succeeds. This tests the need for input independence separately on both readers. Neither calculation supplies a first map.

With Python 3.13.13, `python3 -B experiments/global-projection/actual_step.py` passed 18 checks in 329 cached contractions (limit 20,000). Failure to find a repeat within five steps in the small examples would give UNKNOWN. Independent review checked the two endpoints and the θ substitution, supplied the nonempty-default argument for the option test, and reviewed the cycle calculation including nested erasures. Only the interval lemma and the earlier index contradiction have Lean checks here. The extraction theorem is an ordinary argument.

**Open.** Is it possible for a program to obtain the full self-reproduction by inspecting the payload or invoking the given recursive function **before** a generic g head appears? The direct equation (1) only treats an input at T. At a general occurrence in the actual recursor the recursive field instead has type X→Y under a local X, which changes where a fresh test input is available. The original problem remains open.

## Removing the generic head condition

[Follow-up](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7734752905) · local 8e934a2, main 28a19c6.

Write K_E(Y)=K(Y) and K_D(Y) for the step type with D instead of E. Keep **E=D∘Z**, since the additional continuation will matter here. Consider any finite number m of closed terms

    Lᵢ : ∀Y.K_E(Y) → K_D(Y)
    F  : ∀Y.K_D(Y) → ⋯ → K_D(Y) → T → Y.

Take an arbitrary closed C:E(T)→T. Suppose the full E law holds with

    r = F[Y] (L₁[Y] g) ⋯ (Lₘ[Y] g).

F need not satisfy a law itself. The Lᵢ can use the first map, the payload and the recursive function in any order, including before calling g. All the programs, including F, can depend on T and C.

**Claim.** One Lᵢ has a single application at which the recursive argument can be erased and all *other* supplies can be made independent of g. The application still suffices to generate an entire full recursor by the finite procedure above. In particular the following restriction is impossible, at **any T**, for any finite list and any F.

> In the long normal form of each (Lᵢ[Y] g)[X] j l v at generic X,j,l,v, all type operands at g have free variables among X,Y only.

Using X or T as the tag, even in combination and with arbitrary computations on the term fields, falls under the restriction. The theorem requires an additional type variable **bound inside one method** to be involved in a recurrent use of g. There is no bound on the type operands chosen by F. This does not exclude arbitrary System F recursors, since one L can contain a separate implementation that uses its own local quantification.

### Selecting one application

Normalize F[Y] h₁ ⋯ hₘ in long form with independent hᵢ:K_D(Y). Each occurrence is fully applied to a type and three terms down to Y. Insert the long methods and apply to C p for a fresh p:E(T). Take unshared weak-head steps. The final head is g. Its lexical occurrence belongs to an inserted method. Pick the activation of that copy that supplies the surviving head. Its input is

    (L[Y] g)[V] j s q

where V is a type over Y and j:V→T, s:V→Y, q:D(V) are expressions over Y,g,p. To see this, keep each inserted occurrence with its full argument list as a suspended application. Supply prior substitutions when entering it, and take head steps without reducing inside unevaluated arguments. Its result is the free atom Y, so the pending list is empty on entry. If the head is obtained by entering a different suspended application, continue to the copy that provides the actual g. The surrounding lexical variables have all been assigned on this path. This procedure terminates by ordinary normalization. In particular an occurrence buried inside one of the supplied arguments belongs to its own copy if it provides the final g.

There is a risk in replacing s by a variable. Even though a call of s returns at the atom Y, it might execute code which came from L in its argument. Here is why this cannot be the source of the selected head.

Give g in the selected method the name g₁ and give every g in the supplied terms the name g₀. Take the names apart at entry, after making the substitutions for the enclosing environment. The result has head g₁ by the choice of the dynamic copy of the lexical occurrence. Indeed merging variable names changes no head step. In V,j,s,q and g₀ alone replace Y by a distinct fresh type variable J. Use a new u:J→Y. The application

    (L[Y] g₁)[V(J)] j_J (λx:V(J).u (s_J x)) q_J

is well typed. Identifying J with Y and taking u to be identity gives the earlier marked calculation. If the head path enters this supplied function it ends in u a with a:J. The normal a has neutral head, neither g₁ nor u since those end in Y. On identifying the type variables and removing u, this head stays neutral. Every internal u application likewise has atomic result and removing it cannot open a β redex at its boundary. Thus the result could not have head g₁. Equivalently, reduce first with a variable for the supplied function. If that variable intervened the displayed test would have exactly this impossible outcome. This rules out even the proposed return through its argument.

Restore the common names and replace just s by ρ:V→Y. We have proved

    (L[Y] g)[V] j ρ q = g[T] id B₀ p             B₀[s/ρ] = r.       (4)

The final identity and payload, once the head is g, follow as in (2). The application need not have this head before the substitutions for V,j,q.

### Can ρ produce a later head?

Equation (2) holds at every depth for the B₀ of (4), with Bᵢ[s/ρ]=r. As before, until a first ρ head, the ordinary heads follow by replacing ρ and comparing normal forms. Use fresh pᵢ after the earlier payload p of (4). Suppose a first ρ head occurs at k. Substitute the chain wᵢ ending at the free w from the proof above. **Keep p free and distinct from w.** Use the specialization

    θ = [ Y := E(T), g := g_d, ρ := s₀ ],      s₀ = s[Y:=E(T),g:=g_d].

It leaves p alone. In particular s₀:Vθ→E(T) can still use p. At the terminal answer ρ v we have s₀(vθ)=w.

Use a fresh answer type B, independent of Y. Extend the context Y,g,p,ρ,w by

    B,   y:B,   z:Z(T),   h:Z(T)→B,   l:T→B.

Use three kinds of tests. Even if V=Y the first two tests are distinct choices of a forbidden set at the same endpoint. Take all intersections of avoidance tests by lists, with each list specifying its test kind.

* At V forbid v if s₀(vθ)=w. Call the empty-list avoidance predicate Q.
* At Y forbid ρ v for such v. Use the finite-derivation clause of (3) for the wᵢ. Also forbid g[T] id b p whenever b (C w₀) is forbidden at Y. Call this avoidance predicate P.
* At B forbid exactly

      (p o)[B] y h,    h z,    z[B] l,    l (C w₀).               (5)

These sets are independent of the interpretation of types. Here o denotes the closed zero of N.

With Y and B assigned total all ambient variables pass. Check w first. For the V test a nonempty list on w cannot give a term whose specialized image under s₀ is the bare w. Normalize s₀ x before putting the neutral with that list for x. The program s₀ can contain p but has no w. The same test cannot reject a neutral headed by p or z, even if some supplied argument contains w, since the whole neutral would survive with its own head. Nor is a w head among the prohibitions at Y or B. The variables g,ρ,y,h,l pass at the total assignments. By typing from w, C w₀ passes T. The last two answers of (5) now show that z passes Z(T), and the first two show that p passes E(T), by the argument with the empty residual list in the [index test](global-typed-lists.md#a-variable-that-must-be-sent-through-the-index). Thus every ambient term of closed type T passes. In particular j sends Q to this interpretation regardless of its possible use of g or p.

Give Y the predicate P. As before g passes. To check the additional clause, if p passes E(W) then C w₀ belongs to W. Otherwise l sends W to the avoidance predicate at B, so z fails Z(W) and h sends Z(W) to that predicate. Testing p at o,B,y,h gives the forbidden answer. This proves the implication by contradiction.

For the clauses with wᵢ we need the same implication with wᵢ in place of p and C wᵢ₊₁ in place of C w₀. Check each defining list Ω of W. If its test is at B or Y, apply the option at that endpoint with the corresponding avoidance predicate and use Ω inside the branch as in (3). Safe defaults are y at B and g[∀A.A] (λx.x[T]) (λx.x[Y]) nil at Y. Here T admits a closed inhabitant C nil, so T is not ∀A.A by normalization. Alternatively the final nil differs from every wᵢ or p used in a forbidden g answer. For the test at V no default inhabitant of V is needed. Use the answer Y with predicate P and the branch

    λa:Z(T).a[Y] (λx:T.ρ (x·Ω)).

The inner function passes on W because ρ sends Q to P. Its answer tests exactly the required V condition on C wᵢ₊₁. Thus in each case the recursive argument b of the alleged failure would have to pass on the indicated child.

### Why the supplied q still passes

Suppose q fails D(Q). Take its actual index n:N, put it into (q n)[A] a f at fresh A,a:A,f:V→A, and write U′ for specialization of A,a,f to a witnessing answer type, default and branch. The latter passes on Q. As before the head cannot be a, g,ρ,h,l or y. A surviving w,p or z head cannot fail the V test. A failure at Y is impossible for those heads too. It remains to check f and the two possible neutral heads of (5). A neutral reaching A and then a forbidden B spine must have used [A] at the required position, specializing to [B] with empty test tail.

1. At f U the failure forces s₀(U′θ)=w. By opacity s₀(Uθ)=w already at the abstract A,a,f. Specialize A to E(T), a to nil and f to s₀, **after applying θ**.
2. At (p u)[A] v c we have c′=h. Then c z specializes to the forbidden h z. It must have head f by the same inversion at A. Thus c z=f U and s₀(Uθ)=w as in 1. Now replace p throughout, including in s₀, qθ and nθ, by the constant some z. This reduces the expression to case 1. Then fix z=η (C nil).
3. At z[A] v we have v′=l. This time v (C w₀) specializes to the forbidden l (C w₀), giving v (C w₀)=f U and s₀(Uθ)=w. After this last equality, put η (C w₀) for z throughout. This again reduces the expression to case 1. The only place this substitution can introduce w in the **unreduced** application is nθ. Neither qθ nor s₀ had access to z. Fix p to nil.

In case 1 also fix p,z by closed defaults. Close the remaining B,y,h,l at an inhabited type with constant functions. In every case the encoder is nθ with the stated substitutions, abstracted over w. The decoder is

    λi:N.(qθ i)[E(T)] nil s₀

with the same substitutions, independent of w. The index test excludes this retraction E(T) ≤ N. It is essential that the earlier p was **independent** of w, even though the predicate (5) forces a passage requirement on C w₀.

So q passes D(Q). Applying L at the interpretation P, then V,Q and the indicated j,ρ,q yields a passing answer. But (4) and the finite chain to ρ v prohibit it. This proves (2) for the selected call.

### Which methods can contribute to the recursor?

In (4) use J,g₀:K_E(J) instead of Y,g throughout V,j,q, keeping the selected L at Y,g. Use ρ:V(J)→Y. Identifying J with Y and g₀ with g gives exactly the previous calculation with its free ρ. The long forms already give (4) with the recursive field changed accordingly, and then (2) at every depth with the same separation of names. Indeed identifying free variables preserves the normal forms. At the output of each step the head cannot be g₀ since its result would be J. The operand T and the identity and payload cannot involve either fresh name, as none would disappear on identification. Use this argument inductively on the changed recursive fields.

Now identify J with Y and replace g₀ and ρ by functions returning the dummy y:Y on all inputs. This gives (2) for the dummy readings from the selected method. They are prunings of the **original** r, since each erased call has atomic result and restoring g₀=g and ρ=s gives precisely r. No free p or earlier pᵢ can remain. Thus we can use the finite cycle procedure. The first reading can equivalently be made by normalizing the application with the dummies already in place and reading out its recursive field. This supplies the whole solution using g only inside the one L call until closing the dummy. It does not delete the other programs from inside j,q. Their uses of the external g have been removed. Closing the dummy introduces only an additional site at a fixed closed operand.

Finally, suppose every g tag in the selected generic L uses at most X,Y. At the one opening replace X by the actual V over Y. Every possible g tag in the dummy readings is now over Y alone. The applications are saturated at the free atom Y, so no normalization can expose a bare g to new type operands. No insertion of C p contributes any g. Combining prunings only removes code. The term closing the dummy has a closed tag. But in a full recursor a [recurrent step position](global-continuation.md#specializing-the-whole-law-to-one-pattern) must have an operand which contains a local type variable, is free of Y and instantiates to T. This is a contradiction. More precisely if the generic operand supplying such a position also mentions X, then V must be a proper closed subtree of T. It cannot contain Y, and the local variable still present at the recurrent position guarantees that the occurrence of X was proper. The argument uses long forms of the generic L, including any expanded partial applications.

This establishes a restriction on presentations at all finite carriers, even with interaction through the supplied fields. There is **no assumption** that a solution for E must factor through any family subject to the restriction. A generic implementation may have a locally polymorphic call and may put a complete solution inside L. The original question stays open.

### Checking the answer separation

**Lean question.** Can a neutral argument a:J of u:J→Y acquire the head of the selected g₁ on merging J into Y and substituting identity for u? In particular allow polymorphic operands containing either variable on the intervening spine.

**Pass.** Lean v4.33.1 from formal/ on 8e934a2, one thread via `lake env lean --stdin`. `HeadBridge.bridge` used propext. J is index zero and Y is index one before identification. Put u and g₁ first in the term context. The domains of g₁ are arbitrary. The lemma shows the resulting head index is still strictly above that of g₁. It examines the entire original spine and the two substitutions. A neutral with this free head retains the head on normalizing its arguments. This last observation and the choice of a dynamic copy are ordinary reasoning. The initial input wrote the term substitution with dot notation, placing the subject in the replacement slot. The check below uses the fully applied operation.

<details>
<summary>Head under both substitutions</summary>

```lean
import FrontierResearch.SystemF
namespace F17.HeadBridge
def J := Ty.var 0
def Y := Ty.var 1
def K (a b c : Ty) := Ty.all (.arr a (.arr b (.arr c (.var 2))))
def hd : Tm → Option Nat
  | .var i => some i
  | .app m _ | .inst m _ => hd m
  | .lam _ _ | .gen _ => none

inductive ToY : Ty → Prop where
  | last : ToY Y
  | arrow {a b} : ToY b → ToY (.arr a b)
  | step (a b c) : ToY (K a b c)

theorem atHead {n Γ t a i b} (h : Has n Γ t a)
    (z : hd t = some i) (e : Γ[i]? = some b) (p : ToY b) : ToY a := by
  induction h with
  | var g =>
    injection z with eq
    subst eq
    rw [g] at e
    injection e with ea
    exact ea.symm ▸ p
  | app _ _ ih _ =>
    cases ih z e with
    | arrow h => exact h
  | inst _ _ ih =>
    cases ih z e with
    | step => exact .arrow (.arrow (.arrow .last))
  | lam | gen => contradiction

def merge (m : Tm) := Tm.put 0 (.lam J (.var 0)) (m.putTy 0 J)

theorem neutral {t i} (z : hd t = some (i+1)) : hd (merge t) = some i := by
  induction t with
  | var k =>
    change some k = _ at z
    injection z with eq
    subst k
    change hd (Tm.put 0 (.lam J (.var 0)) (.var (i+1))) = some i
    simp [hd,Tm.put]
  | app _ _ ih _ | inst _ _ ih => exact ih z
  | lam | gen => contradiction

theorem bridge {n Γ t i a b c}
    (h : Has n (Ty.arr J Y :: K a b c :: Γ) t J) (z : hd t = some i) :
    ∃ k, hd (merge t) = some (k+1) := by
  cases i with
  | zero => cases atHead h z rfl (.arrow .last)
  | succ i =>
    cases i with
    | zero => cases atHead h z rfl (.step a b c)
    | succ k => exact ⟨k,neutral z⟩
#print axioms bridge
end F17.HeadBridge
```

</details>

The [additional test](../experiments/global-projection/actual_step.py) calls two methods through a common context. They have D's first and second map fields. The target is the genuine **iterator** with the swapping slots above. The first method inspects its option and calls the supplied function on a success. That function invokes the second method with the observed input. The second opens the option and calls its first map to recover a U. It applies that U to the iterator step and fills its two slots by calls of the supplied function. That function gets the default by calling the first method at an empty option. Hence supplying defaults to the right fields is a real interaction. Giving the other calls a fresh answer type leaves two marked answers at the slots. Giving them the dummy leaves the exact open iteration law. The test also checks the opposite outcome when a call really uses the function at the head and its source must stay external. An η-long use of the iterator step as a handler has a local type variable, consistent with the restriction.

`cd experiments/global-projection && python3 -B -c 'from actual_step import cooperation, f; cooperation(); print(f.checks, f.steps)'` passed the 10 new checks in 136 contractions under Python 3.13.13. The larger-body elimination result does use the **full** law to supply the decoder d. The iterator checks address the head, substitution and pruning arguments only.

Independent review checked the change of answer types including the possible return through a caller's argument, the origin of the surviving type operands and the three tests for later uses of ρ. A missing default at V was avoided by testing through ρ at Y. The extraction, restriction and assembly of the tests are ordinary arguments.
