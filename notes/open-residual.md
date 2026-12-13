# Isolating the call that returns the open variable

13 December 2026 · [#55](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/55) · 17-open-residual · base deff940ad87dfbfa9c63485da4499af9533a0584

Ordinary argument for review. No Lean or integration claim.

## Route and scope

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about Mendler recursive types in polymorphic βη. [C002](../research/claims/C002.md) gives a necessary test under its stated interpretation. I try to isolate the one invocation returning the variable, then count the fresh type arguments it must receive. The isolation works. The outer-slot bound fails for returned arguments.

Use the [repository language](../research/problem.md) with arbitrary finite T in any fixed type context, P(T) = ∀B.B→T and A = P(T). Use standard System F normalization, confluence and subject reduction. In particular at a common type convertible terms have identical β-normal η-long forms up to renaming. Equivalently one can contract η on β-normal terms to compare them. Such contractions preserve β-normality, since a contracted abstraction in operator position would already form a redex. Both η rules preserve the multiplicity of every free term variable.

Write Δ for the successive fresh type and term binders on the result spine of A, continuing through universal bodies and arrow codomains to a variable r. Write M Δ for application in that order, and abstract Δ in the same order to undo it. A stack is an ordered list of type and term arguments, applied from left to right. All substitutions avoid capture.

## Equivalent single-call test

The existence of term-closed C:A→T and D:T→A with D(C x) =βη x on a variable is equivalent to the following syntax test.

* In x:A, z:T take a β-normal long term e:T with exactly one free occurrence of x.
* In Δ, w:T take a stack S such that y S:r for fresh y:T. Its term entries may be taken β-normal and long. Neither x nor z nor y occurs in S.
* Require **e S =βη x Δ** in the joint context, with z and w independent.

The decoder thus has just one occurrence of y, at the head. The two extra variables are universally open. For sufficiency put C x = e[z := x[I] id] for I = ∀X.X→X and id its polymorphic identity. Put D y = abstract Δ over y (S[w := y]). Substitute z := x[I] id and w := C x in the test and abstract Δ. Both η rules return x. The resulting closed programs can use their inputs repeatedly.

For necessity write c for the long form of C x. Start from the long form of D y applied to Δ. Evaluate by leftmost head β steps, unfolding a head y to c whenever encountered. Keep y as a variable everywhere else. This simulates head reduction after substituting c for y. It terminates since c starts with an abstraction if T has a nonempty spine and a head y at atomic result then has a pending argument. For atomic T, c can only have head x, so unfolding ends head evaluation immediately. The final head must be x by conversion at r. A different free head would persist under normalization and η contraction.

Mark each unfolding separately by using a fresh xᵢ:A in its copy of c. Renaming all these variables to x preserves and reflects β steps. In particular the final head xⱼ comes from a specific unfolding, even when the copy was passed as an argument or duplicated. Stop just before that unfolding, at y S₀. All earlier xᵢ are free in the current expression if still present. There are no local binders around this head because evaluation works at the atom r in Δ.

Replace earlier xᵢ by K w = ΛB.λb:B.w, and replace every y in S₀ by c[x := K w]. Insert c at the head, this time colouring **each occurrence** of x separately. To justify these replacements, first leave earlier colours as variables and substitute c with a separate fresh input colour for all remaining y in S₀. This is ordinary full substitution for the rest of the computation. Erasing colours gives the same head trace and β-normal form as the original composite. The head comes from the distinguished copy, by choice of j. There is exactly one occurrence of any input colour in total in the β-normal form, since after erasing colours it η-contracts to x Δ. Thus all other colours disappear, even those in arguments. Substitution for these unused colours preserves the equation. In the distinguished copy keep the surviving site as x and replace its other sites by K z. Normalize this copy and the stack separately.

One detail matters for normalization of the copy. No ancestor of the chosen x in c can itself be headed by x. A neutral free head cannot release a descendant from one of its arguments to become the whole head. More explicitly, under β substitution the enclosing neutral application persists around each residual of that descendant until the entire application is discarded. No β redex crosses its head. Hence replacing other sites by K z introduces reductions only in disjoint subtrees or in arguments of the chosen x. The path to x and its single occurrence persist. Long expansion at unchanged types preserves its multiplicity. This proves the test.

## Where the type arguments enter

Let T have n spine universals. In e the selected head x already has the entire A spine applied, since e is long. Each of its n+1 type operands must be a different variable bound by an enclosing type abstraction in e. Indeed the neutral head keeps all these operands through β reduction. The final stack must agree with Δ at each type position, since the result is atomic and η can only simplify inside term arguments. Type substitution cannot strip an arrow or universal constructor, separate two identical variables in one copy, or change a fixed free type parameter to a fresh variable. The final answer of A is either fixed or one of these variables, so even at the selected site the spine ends at an atom without extra arguments.

At most n of the binders are on the outside of e. Thus e must have a term argument containing the chosen site below a further type abstraction. Its outer head after introductions must be a bound term argument of T. It cannot be x by the count, or z since z would remain head. This excludes any proposal whose encoder directly returns an x-headed neutral, regardless of the decoder's instances.

There is a dual necessary condition on S. Each fresh type variable of Δ must occur as a **bare type application operand**, either as a stack entry or inside a term entry. Trace the final bare operand back through substitutions. Copying a term preserves the operand. When type β changes a variable operand, follow the supplied type argument, which must again be bare. A compound can never become bare. The trace ends in S because e contains no fresh Δ variables. Only n slots are available in the initial T spine of S. Further slots can occur inside returned arguments or in a suffix if the answer was instantiated. This argument counts lexical operands in the normalized test, not distinct quantifiers of T.

## Attempts to break the argument

* For an impredicative control let R be a free atom, A₀ = P(R), V = (∀X.X→(X→A₀)→R)→R. Take c x h = h[A₀] x (λu:A₀.u) and d y[B] b = y (ΛX.λv:X.λf:X→A₀.f v[B] b). The composite gives ((λu.u) x)[B] b, hence x[B] b. In long form the x passed at X = A₀ expands to ΛF.λa:F.x[F] a. The decoder supplies B inside the argument, through f v. The binder F belongs to the instance supplied by the encoder. V has no outer universal. Treating the site as a direct outer slot loses it.
* For a suffix take V = ∀X.(A₀→X)→X, c x = ΛX.λk.k x and d y[B] b = y[A₀] (λu:A₀.u) [B] b. Here B comes after the V spine. Both examples are one-way tests with different source and target, not solutions at P(V).
* In [the shared-table example](instances.md) the outer call supplies x as z to p, and the inner call uses the compound instance R→R. Replacing the inner y by a fresh arbitrary V would block head reduction. Replacing it by C on a dummy input preserves the calculation because the inner callback discards that input. This is why the construction retains code in S.
* In [C027](packing.md) take R = ∀X.X→X and m ≥ 2. The long encoder has m nested packages along the path to x, one per call of the sequence, followed by the R spine. The decoder's cons entries supply the m fresh variables inside callbacks. At successive concrete indices the zero and successor laws expose precisely those entries. The final R spine passes its own fresh argument. Thus m+1 variables survive through a target with one spine universal. No equality of sequences on an open numeral is needed. For m = 0 only the R spine remains.

## Limit

The test separates the two independent dummy inputs and removes every other call to the actual decoder input. It does not bound reuse of the bound arguments of e or of the terms in S. In particular a single head call can invoke the same callback at many indices. When a suffix occurs, at least one initial type slot was spent on a compound answer instance. Then at least two distinct fresh operands must occur outside the initial type slots. Even this does not bound the length of the suffix. The remaining question is whether, specifically at A = P(T), such a stack can also return every open term argument of T up to η while delivering the extra type operand. Neither [C001](../research/claims/C001.md) nor the two-sided result [C026](../research/claims/C026.md) answers that question. No general self-retraction conclusion follows.
