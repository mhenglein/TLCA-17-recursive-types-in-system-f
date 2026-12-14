# One recursive call for every selected child

14 December 2026 · 17-AV · [Issue 89](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/89) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/8d8d89d7f62d5ffc383e0f9eb92fe0c981faa3db)

**Result.** Let P X = ∀Z.Z→X and Sel = ∀X.P X→X. The [joint constructor](finite-specialisation.md#follow-up-the-same-constructor-supports-recovery-and-iteration) supports the open rule

    R[Y] j (C p) =βη j[T] id (λu:Sel. R[Y] j (u[T] p)) p.

The step receives the identity, the original p and the very same recursive call for every child chosen by a selector. The step itself chooses u. The [full rule](../research/problem.md) would give the step an unrestricted function X→Y. [C064](../research/claims/C064.md) excludes the full rule for this C. [Lean separation](../formal/FrontierResearch/SelectedCalls/Law.lean)

**Limit at every carrier.** Even with a fresh x:T in scope, no typed selector s can satisfy s[T] p =βη x for variable p:P T. This claim allows any type T and any additional term and type variables. It concerns the selector interface alone. [Lean proof](../formal/FrontierResearch/SelectedCalls/Fresh.lean)

## The open rule

The following ordinary argument uses only open equations. Suppose the same C has a decoder D and an iterator I.

    C : P T → T
    D : T → P T
    I : ∀U.(∀X.(X→U)→P X→U)→T→U
    D (C p) =βη p
    I[U] k (C p) =βη k[T] (I[U] k) p

Put J T Y = ∀X.(X→T)→(Sel→Y)→P X→Y. For arbitrary Y and j:J T Y take U = T→Y. Define

    k[X] h q t = j[T] id (λu:Sel. h (u[X] q) (u[T] (D t))) (D t)
    F = I[T→Y] k
    R[Y] j t = F t t.

Here h:X→T→Y, q:P X and t:T. The first application of h uses the abstract child of type X. The second uses a child of the concrete type T. The same u chooses both. Thus k has the required type and R : ∀Y.J T Y→T→Y.

    R[Y] j (C p)
      = F (C p) (C p)
      = k[T] F p (C p)
      = j[T] id (λu:Sel. F (u[T] p) (u[T] (D (C p)))) (D (C p))
      = j[T] id (λu:Sel. F (u[T] p) (u[T] p)) p
      = j[T] id (λu:Sel. R[Y] j (u[T] p)) p.

The iteration law and the decoder law both hold in open contexts. The latter is used also under the binder for u. No naturality of u or of the iterator is needed. A full recursor would also give this restricted equation by using the step

    g[X] f h q = j[X] f (λu:Sel. h (u[X] q)) q.

For the joint constructor the restricted equation holds while the full equation fails. Thus no implication back to full recursion can preserve this constructor.

## Examples

Take u[X] q = q[Z] z with arbitrary Z and z:Z. The call is R[Y] j (p[Z] z). Another selector is Δ[X] q = q[P X] q. Its call is R[Y] j (p[P T] p). A fresh input p matters. For the constant reader p = ΛZ.λz:Z.x the latter child reduces to x. See [typed controls](../formal/FrontierResearch/SelectedCalls/Controls.lean).

Considering only Δ and iterating on that child loses information. A step that simply follows Δ gives the same result on C (ΛZ.λz:Z.C p) and C p by its equation. Injectivity of that computation on constructed values cannot be assumed.

## Why no selector can choose a fresh variable

Use the [tag interpretation](../formal/FrontierResearch/Tags/Typing.lean) with only the tag zero, interpreted by the bottom graph ⊥. Every type variable is assigned this tag, so it is also the tag of any compound. The predicate of a quantified type variable can still be any predicate containing ⊥. In particular it can be {⊥}. The empty graph ⊥ passes at every type.

Assign the total predicate to each free type variable. For each T the principal graph of the [test token](../formal/FrontierResearch/Tags/Witness.lean) of T passes at T in this interpretation. At a free variable this follows from the total predicate. At an arrow the token ignores the argument and yields the result token. At a universal it requires a token absent from tag zero, so the result is ⊥ for every choice of predicate. The principal graph contains its generating token and differs from ⊥. This semantic fact does not give a closed System F inhabitant of T.

Give x this graph, p the graph ⊥ and all other variables ⊥. By typing, s passes at Sel even if it depends on x and p. Instantiate this test at tag zero and predicate {⊥}. The input ⊥ passes at P X. The result must therefore be ⊥. Since T has tag zero, this is the actual value of s[T] p. The graph of x is different, so [soundness of conversion](../formal/FrontierResearch/Tags/Conversion.lean) excludes the equation. This does not infer conversion from equality in the model.

## Coverage

The construction from abstract C,D,I and the implication from full recursion above are ordinary proofs. Lean checks the closed R at [Joint.N](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean), types both sides in open Y,p,j, proves conversion and imports the full-law exclusion for exactly that constructor. The separate Lean proof for selectors has no restriction on T. [Issue 90](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/90) tests recovery of an answer by an arbitrary typed program with access to all the selected answers.
