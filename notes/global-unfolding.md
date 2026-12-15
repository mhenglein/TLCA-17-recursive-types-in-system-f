# Finite unfolding of private type operands

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7721120361) · local 029d01ae7da8f94e1dd4b9e83e6d769fddf4d5ff, main checked at bae2680.

## Route

At the [continuation test](global-cps.md), the decoder can supply an arbitrarily large W at a leading type slot. Even a real exchange through W need not require the whole type. Try to replace it by a finite description of the inputs supplied to each handler. Use the length of the actual open computation to decide how many layers suffice. Then compare the carrier predicate with those layers, ignoring the artificial quantifiers used to implement tuples.

For a positive body F and T=∀A.(F(A)→A)→A, the intended conclusion is an open retraction of T itself into **some finite F iterate on O**, allowing a parameter at O=∀B.B. This would reverse the usual direction of a [finite layer embedding](tower.md) at an unknown depth. O is an auxiliary, so use semantic nonexistence tests which allow it and give it bottom. Check the identity split at a nonrecursive source, the actual reader packages, and higher-order handlers where the direction of transport changes. Before claiming a contradiction check whether a closed part of F already has the full complexity of T. For the general problem try to include abstract values supplied inside higher-order callbacks. Pivot within the exploration limit if the gap persists.

## A bound for a simultaneous list of handlers

Use any finite closed T. Read its leading type binders A₁,…,Aₘ and term slots in their original order up to the result Aᵣ. Positions in **term domains** are measured positively at their roots. For now assume every positive occurrence of a leading variable there is the final result of a term domain. Split the term domains into the following lists.

* A handler Kₛ(A) = ∏Δₛ(A). Aⱼ has result index j. The telescope notation means iterated type and term abstraction in order, ending in Aⱼ. Type arguments introduce local variables and may be interleaved with term arguments. In each argument type in Δₛ all occurrences of leading variables are positive.
* Any remaining term domain Dₗ(A) has only negative occurrences of leading variables, if any. Its final result is a local binder. Closed arguments are allowed.

Use the actual order of the slots whenever applying a term of type T. Grouping above is notation, without a change to T. A tuple of functions Vⱼ:Pⱼ→Wⱼ acts forward on the term components of Δ and backwards on D. Denote these actions by Δ(V) and D(V). Use ordinary structural map terms, under universals by instantiation and reabstraction and at arrows by precomposition in the domain and postcomposition in the codomain. This uses variance, with the simultaneous contravariant construction on negative types. Induction by those clauses gives identity and composition by open βη. Telescope type arguments are unchanged.

Assume an open split with E:Z(T)→T and decoder d, where Z(X)=∀A.(X→A)→A. This is necessary for the full law at Z. A split at H(T) implies it with an auxiliary at O. The following results are ordinary arguments.

**Finite unfolding.** Form a vector of finite layers Pₙ starting at the constant O vector. The next Pₙ₊₁,ⱼ is a sum of tuples, one branch per handler s with result j, storing just its telescope Δₛ(Pₙ), including local type arguments. Use the Church encoding

    Pₙ₊₁,ⱼ = ∀B. (∏Δₛ(Pₙ).B) → ⋯ → B

where the domains range over those handlers. The empty sum is ∀B.B. Denote the constructor at branch s by cₛ,ₙ, acting on the whole mixed argument list. Then for some n there is a retraction, on an open T input, of T into

    D₁(Pₙ) → ⋯ → Dₗ(Pₙ) → Pₙ,ᵣ.                              (1)

One auxiliary b:O suffices. The depth is determined by a finite normalization, with no search through candidate types. If there is just one handler with one term input F(A) and no other slots, use Pₙ₊₁ = F(Pₙ) with the identity as constructor instead. This gives the F iterate in the route above.

### Exposing only the uses that matter

Use [isolation](global-projection.md#isolating-a-single-use-of-the-encoder) on the equation **before** specializing its free p. It gives one list on E p with no dependence on p. There can be independent auxiliary copies of p and f. Supply them from b by elimination. Only after isolation take

    p_z = ΛA.λk:T→A.k z        z:T fresh.

Write W for the leading type operands, h for the handler arguments, a for the other arguments and τ:Wᵣ→Y for the remaining eliminations, possibly identity. With f:T→Y free the equation is

    τ ((E p_z) · (W,h,a)) =βη f z.                            (2)

Here W uses at most Y as a free type variable. The list and τ may use f,b and Y but never z. The notation · interleaves all entries as in T. Any other required auxiliary term can be taken from b. Restricting the original law to p_z from the start would not justify this isolation.

Take simultaneous fresh types Qⱼ, variables kₛ:Kₛ(Q) and vⱼ:Qⱼ→Wⱼ. Form the term at Y

    τ (vᵣ ((E p_z) · (Q,k,D(v) a))).                         (3)

In addition to β, for each s returning j use the temporary rule

    vⱼ (kₛ · δ)   →   hₛ · Δₛ(v) δ                         (4)

on a complete argument tuple. The right side applies the handler to the transformed list. This includes a handler with an empty list. Both sides have type Wⱼ.

**Termination.** Substitute the simultaneous Church types Lⱼ = ∀A₁⋯Aₘ.K₁(A)→⋯→Kₛ(A)→Aⱼ with all handlers and no D slots. At Lⱼ the fold Vⱼ t = t[W₁]⋯[Wₘ] h₁ ⋯ hₛ is an ordinary System F term. For kₛ use the constructor taking δ to the abstraction over the A variables and all handlers l, returning lₛ on Δₛ applied to the folds at A,l and the given δ. All the folds and constructors are finite terms with no recursive references. After these substitutions (4) is simulated by a nonempty β sequence, by opening that constructor in the fold. In this simulation write the folds in the constructor literally as λt.t[A₁]⋯[Aₘ] l₁ ⋯ lₛ. Ordinary β steps are simulated too. Strong normalization of System F gives termination. This use of an auxiliary Church type does not assume any law of the proposed representation.

### Why the symbolic calculation reaches the actual answer

Take a normal form N of (3) for β and (4). Specializing Q=W, k=h and v to identities sends (3) to the left side of (2) up to βη. It preserves conversion at every step by the identity law of the maps. Therefore N specializes to f z.

**Claim.** N itself is convertible to f z by ordinary βη. This needs an argument because inserting h in place of k can create new redexes.

Traverse N from its Q-free expected type. All ordinary free term variables have Q-free types. At introductions the types of the introduced variables stay Q-free, since the expected type is Q-free. At a neutral term at such an expected type consider the following cases.

* A head kₛ is impossible. It retains the result variable Qⱼ even when only partially applied, and a complete application ends at this atom.
* A head vⱼ must be applied. Its first argument, at Qⱼ, is neutral. It cannot be headed by k, by (4) and typing. If it is headed by another v, repeat at that first argument. This finite descent ends at an ordinary head giving one of the atoms Q. Since its original type is Q-free, some type operand must mention Q. When the v wrappers are specialized to identities, this ordinary head survives with that type operand. Any further eliminations just extend the neutral spine. Reductions inside term arguments cannot change this fact.
* An ordinary head similarly survives specialization with all its type arguments. If none mentions Q, every term argument has Q-free expected type and the traversal continues in each of them.

In the second case, or if a type argument in the third case mentions Q, the traversal has found an operand which survives β normalization at the specialization. Indeed its enclosing syntax traversed so far consists only of introductions and ordinary neutral spines, which cannot discard it. The operand becomes a compound or contains the free Y as a bare variable. Neither can be removed by η shortening of a β-normal term. The short target f z has **no type application**. This rules out both possibilities. The remaining syntax contains no Q,k,v and the claim follows.

This step is why (2) uses a fresh z. Had the target been p[Y] f, a p[Qⱼ] head could specialize to p[Y] when Wⱼ=Y. The identity split with nonrecursive source at Z(S) displays exactly this phenomenon. The argument covers Wⱼ=Y without requiring any extra tail.

### Spending a finite supply of folds

Define d₀,ⱼ:P₁,ⱼ→P₀,ⱼ constantly b. At a successor let dₙ₊₁,ⱼ:Pₙ₊₂,ⱼ→Pₙ₊₁,ⱼ eliminate the sum with branch s returning cₛ,ₙ on the arguments transformed by Δₛ(dₙ). Define V₀,ⱼ:P₀,ⱼ→Wⱼ constantly b[Wⱼ]. Define Vₙ₊₁,ⱼ on Pₙ₊₁,ⱼ by eliminating the sum with branch s applying hₛ to the arguments transformed by Δₛ(Vₙ). For the single F input these recurrences are just

    dₙ₊₁ = F(dₙ)         Vₙ₊₁ = h ∘ F(Vₙ).

For i≤n write Vⁿᵢ = Vᵢ ∘ dᵢ ∘ ⋯ ∘ dₙ₋₁ componentwise. Use kₛⁿ on Δₛ(Pₙ) given by dₙ,ⱼ after cₛ,ₙ. For 0<i≤n we have the open equation

    Vⁿᵢ,ⱼ (kₛⁿ · δ) =βη hₛ · Δₛ(Vⁿᵢ₋₁) δ.                  (5)

Indeed all sums eliminated along this computation are applied to actual constructors. Each d acts on the components by its preceding d, and the last Vᵢ acts using Vᵢ₋₁. Composition of the maps gives (5). This never uses η for an arbitrary Church sum.

Choose n at least the number of contractions (4) in the finite normalization of (3). Substitute Q=Pₙ, k=kⁿ and initially Vⁿₙ at each occurrence of v. Replay the normalization. Keep copies of a v occurrence at its current index. A step (4) at index i introduces the new v occurrences in its right-hand map at index i−1 by (5), with inherited indices in the supplied arguments unchanged. Even with copying every contracted index is positive, since at most one has been lost per previous (4) step anywhere in the computation. This is a comparison by conversion, so the administrative reductions in (5) require no alignment with later β steps. The final N uses none of the symbols. Therefore

    τ (Vₙ,ᵣ ((E p_z) · (Pₙ,kⁿ,D(Vₙ) a))) =βη f z.           (6)

Abstract just the arguments at the D slots to give the encoding into (1). Its type and expression are independent of Y and f. The decoding in (6) takes Y=T and f=id. All its other terms are independent of z. This proves the open retraction. The source hypothesis is stronger than a retraction on some subfamily of T values.

There is a sharper conclusion, suggested in independent review. **T retracts into Pₙ,ᵣ itself.** Take Y=T and f=id in (6) on both sides of this retraction. The encoding now supplies the D(Vₙ) a arguments itself. Those arguments can depend on the original decoder but are fixed before z. Use τ after Vₙ,ᵣ as decoder. This also removes any complexity contributed by D in the next argument.

## A strict loss at the leading choices

The Church representation of a tuple need not have small predicate depth. One can avoid charging it for arbitrary elements at that representation. Use the [signed dependency depths](global-dependence.md#a-finite-graph-of-choices). From the result index r, whenever index j is reached, keep **every** handler returning j and reach all indices whose leading variables occur in its input fields. Set

    a = maximum d⁻ of a kept handler domain Kₛ
    c = maximum d⁺ of a kept handler domain Kₛ.

Use zero for an empty maximum. Measure the domains with leading variables free. A high-complexity D slot cannot pay for either bound.

**Exclusion.** Under the sign hypothesis on leading variables, the necessary conditions are

    d⁺(T) ≤ a             d⁻(T) ≤ c.                         (7)

If either fails, there is no split at Z(T), even with an auxiliary b:O. The same follows for H(T), hence also for the corresponding full recursions. No restriction on private type operands in either program is needed.

Fix the finite replay and work at sharp menus for the challenged depth of T. Choose the exceptional widths after *all* finite expressions needed, including n, all layer types, the maps and their instantiations in (6) at Y=T and f=id. Each Pₙ has its literal structural tags. At those tags arbitrary candidates are permitted. Write R₀,ⱼ for bottom-only, and let Rₙ₊₁,ⱼ consist of bottom and the following closed graphs only.

* Choose a branch s returning j and closed graph arguments δ for the whole list Δₛ. At its type slots choose legal codes and permitted predicates, with the codes supplied to the term. Require passage of the term inputs at the telescope types with leading variables interpreted at Rₙ, including their actual tags.
* Take the value of cₛ,ₙ on that argument list.

For the single F presentation this is just the interpretation of F with the preceding candidate. All these predicates contain bottom. Extending them off closed graphs does not affect the tests.

The dₙ take Rₙ₊₁ into Rₙ and Vₙ take Rₙ into the actual interpretations of W. For bottom at positive levels this uses strictness of elimination at a Church sum. At zero it uses b interpreted by bottom. At constructed values it follows inductively by the branch equations and the positive action on the fields, using the very same local predicates on both sides. At the single F presentation use typing of the two map compositions on all inputs. In particular kⁿ passes its handler types with Rₙ. In all uses of map typing involving a prescribed candidate on a variable, one can keep that variable free in the derivation and assign it that candidate. No identification with the ordinary predicate of its literal substituted type is intended.

For every closed graph z ask if its encoding in the sharper retraction passes Rₙ,ᵣ. This is equivalent to z passing T. Necessity is typing of E at p_z with precisely these allowed leading choices. The transformed arguments D(Vₙ) a pass by contravariance and the induction for Vₙ. For sufficiency apply (6) at Y=T and f=id. The final observation after Vₙ,ᵣ takes the result into T and returns z. This uses open conversion even when z did not initially pass. The whole encoding of z is application of a fixed graph parameter to z.

To count the blocks, at any one branch the new predicates are existential at the root, with positive tests of the fields. This is just the **negative** handler test with its terminal condition replaced by graph equality to the constructed value. The equality uses only graph arguments and tags and fixed parameters. The local group decomposition and its upper bound apply unchanged. In particular if a tag is unused at type level it still occurs in the equality but there is an allowed candidate for it.

Every substituted R occurs positively in these tests. Its expanded formula has no free predicate variables of the surrounding branch. Its graph inputs may depend on the surrounding graph arguments, which the [section argument](global-dependence.md#upper-bound) already allows. Hence there are no edges crossing into an inserted formula. Induction on the finite layers bounds the positive and negative run counts of the entire test by a and c respectively. Only kept handlers occur by the reachability rule. This is an upper bound on a formula, independent of any putative sharpness for an open component. For k=d⁺(T)>a we have c≤a+1≤k by dropping a first run when needed. The test is thus Σ[k]. The equivalence contradicts sharpness at T. The dual case k=d⁻(T)>c works with Π[k].

### The ordinary H iterator and the two qualifications

For T=∀A.(∀X.(X→A)→H(X)→A)→A the carrier depths are (4,3) and the sole term domain has depths (3,2). Both inputs are positive in A. Thus **every** proposed encoder and decoder at this T fails for Z and H, including changes to both programs of the ordinary iterator. The iterator itself has no first-map obligation. The point of the exclusion is the general loss test at arbitrary telescopes. It does not rest on this instance.

Replacing H(X) there by H(O) leaves a detached component. Now d⁺(T)=a=2. Even one record layer can test H(O) by taking the hidden type at O and the map constantly bottom, with arbitrary payload. Here the branch data can be recovered by applying the record to its projection handler, so no different passing tuple disguises a failed payload. One cannot simply discard that component. For a separate boundary, in Joint and Binary the term domain at leading A is Q(A)→A. The two maps between A and a later B put A in both signs in Q. The second positive occurrence in the domain violates the hypothesis. Any generalization must account for that callback.

## Arbitrary carriers, with values arriving in the other direction

Drop the sign hypothesis **entirely**. Divide slots just by their terminal variable. K slots end at a leading Aⱼ and D slots end at a local variable. The fields of Δ and the D slots may now be mixed. The following replacement of all leading private operands works for every finite T. It does not imply (7) unconditionally.

Use two maps for each index, vⱼ:Qⱼ→Wⱼ and uⱼ:Wⱼ→Qⱼ. Write Δ(v,u) for forward transport from Q to W and D(u,v) for transport from W to Q. The structural map uses the first map at an atom, and at an arrow precomposes with the structural map of the domain with maps interchanged. Composition composes the forward maps in order and the backward maps in reverse order by βη induction.

Use (3) with D(u,v) and these two rules instead of (4).

    vⱼ (kₛ · δ)  → hₛ · Δₛ(v,u) δ        vⱼ (uⱼ t) → t.       (8)

**Direct termination proof.** Substitute Q=W and identities for u,v. For kₛ substitute the abstraction over the entire telescope returning hₛ applied to Δₛ(id,id) of the bound list, keeping the **literal map expression**. Now each step of the first rule is simulated by a nonempty sequence of β contractions alone. Contract the identity wrapper and the abstraction applications, leaving the map expression untouched. This works even for an empty list. The second rule takes two β steps. All ordinary β steps are preserved. This simplifies the previous termination proof too. Converting the substituted kₛ to hₛ by βη before this simulation would lose the literal match.

The traversal at f z still works. A u head has result Q or an unapplied type mentioning Q. In the argument at Q under a head v both k and u heads are forbidden by (8). Peeling v therefore still ends at an ordinary head. We get a finite normalization with final answer f z up to βη and no k,u,v,Q left.

Record in J the indices for which the second rule actually fired in this normalization. Use **only** these indices for new variables Xⱼ. Here J is a finite set of indices. The following family uses no Wⱼ in its definition. At j in J take

    P₀,ⱼ(X)     = Xⱼ
    Pₙ₊₁,ⱼ(X)   = Xⱼ + sum of the tuples Δₛ(Pₙ(X)) returning j.

Use the Church sum with an extra branch Xⱼ→B. Let lₙ,ⱼ be the injection from Xⱼ at level n, identity at zero. At indices outside J start at O and omit that branch. Write cₛ,ₙ for a tuple constructor as before. Then for some n, with b:O,

    T ≤ ∀X. D₁(Pₙ(X)) → ⋯ → Dₗ(Pₙ(X)) → Pₙ,ᵣ(X).            (9)

The type on the right is determined by T, J and n. The maps and these two finite choices can depend on the programs. In particular no private operand Wⱼ is written into that type. The quantifiers over X are genuine. They cannot just be deleted.

### Mixed replay

For j in J let d₀,ⱼ project an Xⱼ leaf, using b[Xⱼ] on a node. Let eₙ,ⱼ:Pₙ,ⱼ→Pₙ₊₁,ⱼ take an Xⱼ leaf to the next injection of the same value and all nodes to b at the result type. At level zero interpret the input itself as the leaf. Define dₙ₊₁,ⱼ by cases. It preserves leaves and at a node applies Δₛ(dₙ,eₙ) to the fields, reconstructing the node one level lower. At indices outside J let d₀ and every e be constant at b or its suitable elimination, and let d at higher levels use the same node clause. As before take kₛⁿ to be cₛ,ₙ followed by dₙ,ⱼ. These operations do not use W.

For the decoding specialize Xⱼ=Wⱼ at j in J. There set Uₙ,ⱼ = lₙ,ⱼ, and evaluate a leaf by Vₙ,ⱼ to its stored Wⱼ, including the identity at zero. For j outside J let Uₙ,ⱼ:Wⱼ→Pₙ,ⱼ be constantly b[Pₙ,ⱼ] and V₀,ⱼ constantly b[Wⱼ]. In all cases Vₙ₊₁ at a node applies hₛ to Δₛ(Vₙ,Uₙ) of the fields. Thus

    eₙ Uₙ = Uₙ₊₁                               at every index
    Vⁿᵢ,ⱼ Uₙ,ⱼ = id                             for j in J
    Vⁿᵢ,ⱼ (kₛⁿ · δ) = hₛ · Δₛ(Vⁿᵢ₋₁,Uₙ) δ        for i>0.

Here Vⁿᵢ uses the same string of d maps as before. In the last calculation the reverse maps are eₙ₋₁ ∘ ⋯ ∘ eᵢ₋₁ ∘ Uᵢ₋₁ = Uₙ. No retraction of general node values by e and d is used.

Replay as for (5), using Uₙ for every u occurrence. The second step of (8) needs exactly the indices in J and is valid even at budget zero. Encode by abstracting X and the D slots, evaluating E p_z at Pₙ(X) with the specified kⁿ and those slots. Decode at Y=T, f=id by choosing X as above, supplying D(Uₙ,Vₙ) a, then evaluating by Vₙ,ᵣ and τ. The resulting conversion on a free z proves (9).

### When no value has to be sent back

If J is empty, supply the D slots in the encoder again. This gives T ≤ Pₙ,ᵣ even for mixed slots. The same record interpretation for R applies, since now e and U on the backward arguments are constantly bottom and pass at all required inputs. When inserting R at an occurrence in a field, the sign can now reverse. Both run counts are bounded by max(a,c), since even a reversed copy has no free predicate variables of its surrounding branch. In particular d⁺(T)>max(a,c) or d⁻(T)>max(a,c) forces a use of the second rule. One can also keep the signs of the actual paths through the finite layers, reversing only at negative occurrences in each field.

This test concerns the chosen normalization. It does not assert that every contraction recorded there is necessary under all choices of argument list. When J is nonempty the additional branch can transport arbitrary values of the corresponding private type. Then the first-order complexity calculation cannot treat every layer predicate as independent of the leading choices.

## Checks and implications

Independent review checked symbolic normalization, including the case W=Y, the replay and the predicate argument for positive telescopes. It suggested specializing the D arguments inside the encoder. For mixed slots separate reviewers gave the direct β simulation and checked the reverse maps in the finite equations. These are ordinary proofs.

The [probe](../experiments/global-projection/unfolding.py) uses the [open term checker](../experiments/positive_encoding/check.py). On Python 3.13.13 at 029d01a plus the additions here, `python3 -B experiments/global-projection/unfolding.py` passed 23 checks with 778 cached contractions. The script SHA-256 is `4a3085c5ee6cf80b0e73bb6f1def9074ec55aa94c023d4c6c04910a10c6b96fd`. Symbolic reduction in the single-handler cases uses leftmost outermost steps with a 5,000 step limit. The ordinary βη checker has its own 20,000 contraction limit. A limit is inconclusive.

* The script checks the depths for the attached and detached H payloads. A two-index example has a separate negative slot before the second type argument. A direct implementation of (6) on the open example needs two levels. One level gives a different normal form.
* For one handler the probe checks the symbolic answer, records both kinds of step and builds the typed finite replay independently. There are positive tests at a compound operand and the answer atom. A mixed nonrecursive example takes one node and one leaf. Omitting the layer or leaf respectively fails.
* The [reader builders](../experiments/global-projection/spines.py) now expose an option to retrieve the actual decoders too. In each of Joint and Binary use the constructor on the reader constantly returning a fresh z of the carrier type. Open the decoder at Bool and a variable input, then at a fresh result type and handler. Both computations require two node steps and four leaf steps in the chosen symbolic reduction. The typed replay at two layers returns the original z applied to the fresh result and handler. Dropping the leaf branch in that replay gives a different normal form. These are controls on the calculation. No full law at either example is assumed.

The same calculation for the constant reader **explains a limitation** of (9). The specialization to f z uses the split to isolate a list first, but subsequently only the single pure-value equation. A finite replay using leaf values can already work on open carrier inputs in the positive controls. The test does not yet exploit all the information in an arbitrary continuation. The problem is **open**. Can one use the unspecialized p to restrict what may enter at a leaf, or repeat the reduction at the components that store the callbacks?
