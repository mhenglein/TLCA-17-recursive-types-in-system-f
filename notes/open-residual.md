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

## Continuation: forcing the missing term head

Ordinary proof for review, same issue, starting at f65257d. The preceding limit concerns arbitrary T. Here is a family where the single-call test does give a contradiction, and a necessary change of arguments for the quantified version.

Use a distinguished answer variable R. Choose finitely many callbacks Hᵢ, each taking finitely many packages Qᵢⱼ, with

    F(R) = H₁ → ... → Hq → R
    Hᵢ   = Qᵢ₁ → ... → Qᵢdᵢ → R
    Qᵢⱼ  = ∀V. V → N₁ → ... → Ns → R .

Each package has its own list. Each N may use V, R and fixed parameters, with arbitrary arrows and quantifiers. Require all occurrences of R in N to be negative (absence allowed), counting arrow domains from the root of N. Choose V fresh for the outer types. Empty lists are allowed.

**Result.** There is no embedding of P(F(R)) into F(R) for free R. For T = ∀R.F(R), any successful single-call stack must instantiate R by a type W and use a suffix L as described below. A package call must change this suffix in a way observable even after erasing types. In particular W cannot be the fresh answer atom, or a string of vacuous universals over it. No restriction is imposed on other instances in either program.

For example take one callback, one package and N = ∀X.(∀Y.(Y→X)→X)→X, or any other closed type. The fixed-answer proof uses no bound on the number of observations at N. In the quantified case the result restricts the isolated stack, which can differ from the original decoder syntax.

### Locating the missing head

Write r for the requested answer atom (R itself in the free case), kᵢ:Hᵢ(r) for the requested callbacks and B,b for the extra inputs. In the quantified case S has form [W] a₁ ... a_q L where L takes W to r. In the free case omit [W], set W = r and L empty. For each i normalize at the atom r

    aᵢ p₁ ... p_dᵢ L

with fresh variables pⱼ:Qᵢⱼ(W). Its head can only be one of the pⱼ, a k, or w. The only other free term variable b has the distinct atomic type B. At least one row has a p head. Indeed the encoder body starts at a bound callback by the preceding count. After supplying the stack, a free k or w head in that row would persist under substitution of the actual packages, contradicting the final head x. If q = 0 the head argument already excludes the pair.

Thus among q requested heads at least one, say kₗ, is absent from the q row heads. There is no assumption that kₗ is absent inside arguments. A row headed by pⱼ has form

    pⱼ[U] t m₁ ... m_s Lᵢ

where Lᵢ takes W to r and may contain the p variables. We show that in some such row there must be actual packages P₁,...,P_dᵢ for which, writing σ for their simultaneous substitution and v = Pⱼ[U] (tσ) (m₁σ) ... (m_sσ),

    v Lᵢσ has head kₗ after normalization, but v L does not.

This is impossible for the free answer. The two stacks there are empty. It is also impossible if the two stacks have identical term arguments up to untyped βη after removing all type operations and annotations. Indeed erasure preserves conversion, and distinct free heads at the atomic result cannot become equal by untyped βη confluence. For W ending in free r with only universal binders on its spine, both stacks erase to the empty stack.

### Proof of the change of head

Work in a fixed ambient context containing B,b, all kᵢ, z,w, an extra u:r and the required type parameters including r. Omit x since we use an explicit substitute. For each actual type take as candidates arbitrary sets of well-typed terms modulo βη containing all neutral applications headed by z, w or u at that type. In particular the total set is allowed. Interpret a type variable by its assigned actual type and candidate. Interpret an arrow by sending every member of its domain to a member of its codomain. Interpret a universal by testing every ambient type and every candidate on it. These interpretations are candidates by induction, since a protected neutral stays protected after either application. The typing substitution lemma follows by induction on typing: abstractions use β with an arbitrary tested input, applications use the defining test, and type application uses the interpretation of the instance. Interpretation commutes with capture-free type substitution by induction on types, renaming under universals. The fixed ambient context suffices because the tests range over ambient inputs, including for abstractions. Enlarging a variable candidate shrinks the interpretation of a negative type and enlarges that of a positive type, by simultaneous induction with arrow domains reversing inclusion.

First interpret every ambient type variable by itself with the total set. Call this the ordinary interpretation O. Every well-typed ambient term passes at its ordinary type by the typing lemma: every kᵢ ends in r, now total, b passes at total B, and z,w,u are protected. This also covers any actual packages chosen later, even those using kₗ. The omission of x matters here.

At W use the candidate D consisting of v in O(W) for which v L does not normalize to head kₗ. This contains the protected neutrals. Keep fixed parameters at total sets. Suppose every aᵢ passes Hᵢ with R interpreted by (W,D). Then the encoder passes its test at W, as follows. Substitute for x the term ignoring B,b, abstracting the answer in the quantified case, and calling its l-th callback on packages that ignore all inputs and return the answer. To supply that answer in the free case use u. In the quantified case at an arbitrary answer X use w[X] applied to the very callbacks just bound. This has type X and is protected at every candidate. Thus these packages pass at every tested answer, and the substituted x passes P(T) (in the free case u belongs to D). The variable z passes by protection. Typing of e now gives a result in D before L. But the open equation after this substitution returns kₗ applied to the constant packages at r, a contradiction.

Consequently some aᵢ fails. By the arrow tests choose passing packages Pⱼ for which aᵢ P₁ ... P_dᵢ fails D. This term has ambient type W, so it passes O(W). Hence aᵢ P₁ ... P_dᵢ L has head kₗ. A row with a fixed free head cannot do this. In its pⱼ row the displayed v therefore gives the first half of the change of head.

For the second half test the passing Pⱼ at U with candidate O(U). The ambient term tσ passes there. By type substitution each m_hσ passes N_h with R,V assigned the ordinary interpretations of W,U respectively. Keep the latter unchanged, since V can occur with either sign. Shrink O(W) to D. Negativity of R in N_h preserves membership of m_hσ. Hence v passes D, as required.

The intersection with O(W) repairs a tempting shortcut. Testing only the head at L gives a candidate with no evident inclusion in O(W) when W ends in a bound variable. The intersection gives the inclusion, and the separate ambient typing argument ensures failure can only come from the head test. No claim that the ordinary interpretation of an arbitrary polymorphic type is total is needed.

### Falsification and remaining gap

A change of head is genuinely possible at the same callback type. Take T = ∀R.((P(I→R)→R)→R), I = ∀X.X→X. Let J = ∀X.X→X→X with selectors true and false, W = J→r, L = true. Write k for the requested callback, c = ΛV.λv:V.λi:I.w[r] k and use the following row and actual package.

    a p f = f[r] (p[B] b id false) (k c)
    P[V] v i f = f[r] (w[r] k) (k c)

Here id:I. With p open the row at true gives p[B] b id false. With P substituted the result is k c. Yet P[B] b id true gives w[r] k. Indeed P passes the package test since its true branch is protected for every input. This typed switch supplies B,b and exposes k in a different state. It does not give the full open identity. In particular the package c is fixed rather than an arbitrary argument of k. [C013](../research/claims/C013.md) already excludes this particular T by other means.

The proof uses arbitrary instances inside both terms and only the one open equation. It leaves arbitrary finite T open. Even for the quantified family with independent N the next obstruction would have to exclude switches that return k on its own fresh arguments, or control the suffix by a stronger invariant. For more general callback types a row can also have a selector argument outside the package, so the missing-head step alone is insufficient.
