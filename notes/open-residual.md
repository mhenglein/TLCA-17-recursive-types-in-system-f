# Isolating the call that returns the open variable

13 December 2026 · [#55](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/55) · 17-open-residual · base deff940ad87dfbfa9c63485da4499af9533a0584

Ordinary argument for review. No Lean or integration claim.

**Latest result.** The [mixed-input argument](#mixed-input-reduction-to-open-cases-on-n) reduces the requested retraction to open cases for every closed N. This excludes the mixed carrier when N meets C022, C023 or C024, including the Church numeral example. The general case remains open.

**Earlier result.** The [quantified-answer proof](#quantified-answer-why-a-switch-cannot-complete-the-open-equation) rules out the retraction at T = ∀R.((P(N→R)→R)→R) for every closed N, and at the stated multiple-callback grammar. The proof uses the single-call reduction and the missing-head test below. The intermediate limits record where each earlier argument stopped. Arbitrary finite T remains open.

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

The proof uses arbitrary instances inside both terms and only the one open equation. It leaves arbitrary finite T open. The next section resolves the independent-N case by controlling the suffix. For more general callback types a row can also have a selector argument outside the package, so the missing-head step alone is insufficient.

## Quantified answer: why a switch cannot complete the open equation

13 December 2026 · continuation from f6d93fd · ordinary proof for independent review.

**Theorem.** Take exactly the grammar of [the missing-head argument](#continuation-forcing-the-missing-term-head), now with T = ∀R.F(R). Explicitly,

    F(R) = H₁(R) → ... → Hq(R) → R
    Hᵢ(R) = Qᵢ₁(R) → ... → Qᵢdᵢ(R) → R
    Qᵢⱼ(R) = ∀V. V → N₁(R,V) → ... → Ns(R,V) → R .

Each package has its own list. Fixed parameters are allowed. R has only negative occurrences in each N, or none. There is no restriction on V in N, on the quantifiers of N or on program instances. All types and lists are finite. Then there are no term-closed maps C:P(T)→T and D:T→P(T) satisfying D(C x) =βη x on an open variable. In particular this includes

    T = ∀R. ((P(N → R) → R) → R)

for **every closed System F type N**, without prenex form or an inhabitation assumption. Compare [C014](../research/claims/C014.md). No reverse law is used.

The new step is an answer-type lemma. Returning the neutral head x with its requested answer instance forces W = r. Returning all the requested arguments then fails by the earlier argument at the empty suffix. These are different obligations. Simply making the switch output k on a package supplied from outside the equation is possible.

### Answer-type lemma

Take e:T in x:P(T), z:T. Take a stack [W] a₁ ... a_q L in the decoder context B,b:B,r,k₁:H₁(r),...,k_q:Hq(r),w:T with fresh distinct B,r. Here aᵢ:Hᵢ(W) and L takes W to r. The decoder stack is free of x. If

    e[W] a₁ ... a_q L =βη x[B] b [r] k₁ ... k_q

then W is literally r (up to renaming bound variables). In fact the proof uses only the final neutral head x and its answer operand [r]. It does not need to count occurrences of x. Work in the joint context throughout.

**Maps on packages.** For a fresh atom G and a map u:G→W, a package p:Q(G) can be carried to Q(W) by

    M_Q(u,p) = ΛV.λv:V.λn₁:N₁(W,V)...λn_s:Ns(W,V).
                   u (p[V] v (D₁(u,n₁)) ... (D_s(u,n_s))).

Here D_h carries N_h(W,V) to N_h(G,V). For clarity, for a positive type expression use direction G to W, for a negative one W to G. Use identity on expressions omitting R and u at R in the positive direction. For an arrow send f to the function that maps its input in the opposite direction, applies f and maps the result in the original direction. At a universal abstract a fresh variable, instantiate the given value there and map the body in the same direction. This is simultaneous structural recursion with the sign reversed exactly in domains. It gives the stated types. With G replaced by W and u by identity every map is βη the identity, by the same induction using both η rules. In particular each M_Q then returns p up to conversion. Keep the displayed outer u even for a package with no N inputs.

**A calculation with a fresh atom.** Choose G outside all the types, programs and stack entries in the equation. Use auxiliary typed syntax only to analyze the given System F equation. Add fresh constants fᵢ:Hᵢ(G) and u:G→W. Start at type r with

    u (e[G] f₁ ... f_q) L .

In addition to ordinary term and type β, allow the following step anywhere, with all dᵢ arguments present.

    u (fᵢ p₁ ... p_dᵢ)  →  aᵢ M_Qᵢ₁(u,p₁) ... M_Qᵢdᵢ(u,p_dᵢ).

When dᵢ = 0 the rule is u fᵢ → aᵢ. All aᵢ are fixed open terms from the stack. Work with local binders renamed apart from the ambient variables and types, so inserting an aᵢ captures nothing. The rule is type preserving by the package maps. No equation is added to System F.

**Termination and the connection to the actual equation.** Translate the auxiliary terms back to System F by replacing G by W, u by id_W = λv:W.v, and fᵢ by

    λp₁:Qᵢ₁(W)...λp_dᵢ:Qᵢdᵢ(W).
        aᵢ M_Qᵢ₁(id_W,p₁) ... M_Qᵢdᵢ(id_W,p_dᵢ)

with G replaced by W throughout those maps. For dᵢ = 0 use aᵢ. Keep the identity applications and maps unreduced in this translation. Every auxiliary step translates to **one or more forward β steps**: ordinary β commutes with the translation by freshness, and the extra rule contracts the outer identity and the dᵢ parameter binders. This works also under binders and inside arguments because the translation on applications and abstractions is homomorphic. Strong normalization of typed System F therefore gives an auxiliary normal form. No confluence of the auxiliary rules is needed. The translation of the start is convertible to the actual left side by the identity property of the maps and η on each callback. Thus the translation of any resulting normal form is convertible to the requested right side.

**Where x can occur.** Every occurrence of x is inside the argument of a literal application u M. Initially the entire encoder is there. In an ordinary β step inside such an argument the surrounding application remains. For a step outside, any protected occurrence copied with a substituted term keeps its own surrounding application, and occurrences in the body keep theirs since u is a constant. Type β cannot move a term out. The extra step removes one such application but places each pⱼ inside the displayed u in its mapped package. The inserted aᵢ contain no x. This proves the invariant, allowing arbitrary copying and discarding.

**Read the normal form.** At the atom r the head is a variable or an auxiliary constant. It cannot be fᵢ: a saturated fᵢ returns the distinct atom G and a partial one has arrow type. An ordinary head other than x would stay that head after translation, and a direct x head violates the invariant. Thus the head is u with a first argument of type G, possibly followed by more eliminations. Inspect that argument. At G a head fᵢ would be saturated and give an extra redex with the surrounding u. If the head is u again, descend into its first argument, leaving any further eliminations on the stack. This strictly descends in a finite term, even when W is itself impredicative. We reach an ordinary head at G.

After translation the traversed identities disappear by β, leaving this ordinary head with its own arguments followed by the accumulated stacks. No substitution for the ordinary head occurs. At the final atom r, normalization and both η rules preserve that head and its type operands: all remaining reductions are in arguments. Thus the head is x. To reach G from x:P(T) its own spine already contains the two type applications, including an answer instance [Y]. The image of Y under G := W must be r. A compound type cannot become a variable by substitution. Hence Y is r itself, or Y is G and W is r. The former is impossible: after its callback arguments x at answer r returns the atom r with no further elimination possible, and before consuming them it has arrow type. It cannot reach G. This proves W = r.

### Completing the proof

Apply the single-call test. By the lemma W = r, so L is empty. At least one decoder row must have a package head, since the long encoder cannot directly return x with its two distinct type operands from a single outer binder. If q is zero this is already impossible. Otherwise some requested kₗ is missing among the row heads. The [change-of-head argument](#proof-of-the-change-of-head) forces a package result v that has head kₗ after one suffix and lacks it after the other. Both suffixes start at the atom r, hence both are empty. This contradiction proves the theorem.

In particular the proof tests the open identity with all kᵢ free, not just calls on selected closed packages. If a proposed returned callback h satisfies h q₁ ... q_d =βη kᵢ q₁ ... q_d for fresh arbitrary package variables, repeated term η gives h =βη kᵢ. Thus a switch meeting the requested round trip on the extra type and value, answer type and all these open callback tests would meet the impossible equation.

### Checks against false strengthenings

* The head and both type operands alone are attainable. In the one-package example with N = I, put e[A] h = h (ΛV.λv:V.λi:I.x[V] v [A] h) and a = λp:Q(r).p[B] b id. At W = r this gives e[r] a →* x[B] b [r] a. The last argument is not k: it has no free k. This checks why the proof still needs the missing-head step.
* With the same e, dropping independence of the decoder from x would invalidate the answer-type lemma. At W = J→r let a = λp:Q(W).λf:J.x[B] b [r] k and L = true. Then e[W] a true returns the entire desired expression by ignoring p. The single-call reduction is what rules out this shortcut, even when an original decoder made other calls.
* At W = J→r in the earlier Boolean switch one can even replace c by a fresh q:Q(r) in the two displayed programs, obtaining k q on the false branch. This does not construct the required encoder. The package P there uses concrete W, k and q directly. An encoder at abstract R cannot assume its result is a function on J. The fresh-atom calculation addresses precisely that distinction.
* At W = ∀X.X the head u can be applied to an argument and then instantiated at G, so it is false that a term of type G cannot have head u. The descent through nested identities is essential. For example with z:T and a single callback, u ((u (z[G] f₁))[G]) has type W and translates by two identity steps to a z-headed neutral. At W = r the inference Y = G is possible, which is why the earlier argument is still needed.
* At N = ∀X.(∀Y.(Y→X)→X)→X the map D is just identity, regardless of uses of the hidden type. At N(R,V) = ∀X.(X→R)→V the required map takes n to ΛX.λg:X→G.n[X] (λs:X.u (g s)). For N = R→R the reverse conversion would require mapping an arbitrary W result back to G. The displayed variance construction gives no such map. The next section addresses that mixed input separately. Neither theorem settles Problem 17 or the general self-retraction conjecture.

## Mixed input: reduction to open cases on N

13 December 2026 · continuation from 80b7755 · ordinary proof for independent review.

For an arbitrary closed System F type N put

    Q(R) = ∀V. V → N → (R→R) → R
    H(R) = Q(R) → R
    T    = ∀R. H(R) → R .

**Result.** A term-closed embedding of P(T) into T with the open left inverse forces an open case operation on N. More precisely, at answer O = ∀A.A there are terms

    Z:N,  S:N→N,  J:O→(N→O)→N→O
    J c l Z     =βη c
    J c l (S n) =βη l n

in a common fixed auxiliary context independent of c:O, l:N→O and n:N. The case terms need not be closed. Below we explain how the marker proof of [C023](../research/claims/C023.md) excludes even this version for every N of its shape. In particular the mixed T is impossible for **every closed prenex N**, including Church numerals. The reduction applies to arbitrary closed N, but it does not exclude open cases for every such N.

The proof first forces the answer atom despite the mixed input. It then isolates two uses of one package. On one input it must take the branch supplied by an endomorphism. On another it must return an arbitrary n intact. We make the endomorphism and the type/value pair identical in both tests.

### 1. Crossing in both directions

Start from the single-call equation e[W] a L = x[B] b [r] k. Here e:T in x:P(T), z:T, and a:H(W), L:W to r in B,b:B,r,k:H(r),w:T. The free type parameters of the original maps are implicit. Use the preceding fresh-atom calculation with f:H(G), but use **unary syntax** U(t):W for t:G and D(t):G for t:W. No bare or partial U,D occur. Start with U(e[G] f) L and use β and the two rules

    U(D(t)) → t
    U(f p)  → a (ΛV.λv:V.λm:N.λg:W→W.
                    U(p[V] v m (λs:G.D(g (U(s)))))) .

These are well typed since N is closed. Translate G to W and both unary forms to applications of the identity at W. Translate f to the function of p in the translated second right side. As before every step translates to positive forward β reduction, including two identity steps for the first rule. After the identity β steps the transformed endomorphism is η-equal to g and the transformed package to p. Hence termination and the initial conversion comparison hold as before.

For any occurrence count U ancestors minus D ancestors, starting at zero. Maintain two inequalities.

* Every x has count at least one.
* Each occurrence of a bound term variable has count at least the count at its binder.

Initially both hold. In a term β step each inserted copy moves by the count at the parameter occurrence minus the count at the binder, a nonnegative shift. Internal binders move with their bodies. Type β leaves counts unchanged. The cancellation rule preserves counts on t. The other rule preserves the count on p. Relative to the redex, v and m move from binder level zero to one, g stays at zero and s stays at one. The fixed a is free of x, its internal binders satisfy the second condition, and its ambient variables are never captured. This verifies both inequalities even under nested rules.

At the final atom r a normal head cannot be f or D, which end at G. It cannot be x at level zero. A different ordinary head survives translation. Thus follow U inward as in the answer-type lemma. At each inspected G the heads D and f would give redexes. Nested U with extra eliminations are allowed. The ordinary head reached must again be x with an answer instance translating to r, yet returning G before translation. The previous argument forces W = r. In particular L is empty. This step does not claim a System F inverse to an arbitrary function G→W.

### 2. Isolating the callback and its package

Abbreviate Q(r), H(r) by Q,H. Write a(p) for the body of the long decoder argument applied to a variable p:Q, and normalize at r. Its head must be p by the single-call count: the long encoder at its abstract answer starts with its bound callback, and a fixed k or w head would persist. The entire normal form therefore starts with

    a(p) = p[U₀] t₀ m₀ (λs₁:r.D₁) .

Continuing down the bodies Dᵢ, each p head gives one further such row, with a new variable sᵢ:r. The finite chain ends at k M, w with eliminations, or some sᵢ. The only other ambient term variable b has the distinct atomic type B. No restriction on subterms of tᵢ,mᵢ or M is implicit here.

A first attempt was to stop at x[B] b [r] h' and apply h' to a fresh q:Q. This does not by itself isolate a call returning k q. Part of an earlier expansion of a could already be inside h'. Instead use a fresh **polymorphic** variable j:∀A.Q(A) and substitute

    x := ΛB.λb:B.ΛA.λh:H(A).h (j[A]).

Now the whole computation has result k (j[r]) up to βη. There is a term Pj:Q depending on j but independent of k with

    a(Pj) =βη k (j[r]).                                      (1)

Indeed, head-reduce with the argument a represented by a symbol h:H, unfolding h to a fresh copy of a only on reaching it at the head. Each call is fully applied at the root because the result is atomic r. Colour k separately in each unfolding. The final head k comes from one unfolding. Stop just before it, at h P₀. Replace all earlier k colours and all k in the expansion of h inside P₀ by a new k':H, retaining k in the distinguished expansion. These replacements preserve (1): after collapsing colours the β-normal result η-contracts to k (j[r]), so there is exactly one occurrence of any k colour in total, the head. This is the single-call argument above at a term arrow. Unfolding terminates by simulating head reduction with a substituted long lambda. Pj is the resulting argument, with earlier calls included. It can use z,w,k',b and j. No freshness of the output of those calls is assumed.

### 3. Two obligations on the same Pj

We will obtain a term Y(p):Q independent of j, a type U₀, and inputs t₀':U₀, Z:N independent of j, such that for a fresh c:r

    Y(Pj) =βη j[r],                                           (2)
    Pj[U₀] t₀' Z (λs:r.c) =βη c.                              (3)

We use the fixed-ambient candidate argument from the preceding proof. Protect all neutral heads of the ambient variables except k, including j at **all** its instances. For a candidate C at r keep all other type parameters total. Pj passes Q at C by typing since it is independent of k. At any p row after p := Pj and substitution for earlier sᵢ, the first two term inputs pass at the ordinary interpretation of the instance and at N. Indeed with all free type variables total, k also passes since its result is r. Every ambient term therefore passes its ordinary type. N is closed, and the instance may be tested at its ordinary candidate even if it contains r.

First let C exclude exactly the class of k (j[r]) at r. By (1) the first row fails. At each failing p row the last argument λs.D must fail C→C, so choose a passing term for s leaving the next body failing. This follows directly from the universal and arrow tests on Pj. The chain is finite. A terminal sᵢ passes by choice and a w head is protected. Hence the end is k M and the resulting M is convertible to j[r]. In M after p := Pj we may replace all the chosen sᵢ by one fresh dummy u:r. To check this, first normalize with the sᵢ free. Substituting normal terms for variables of atomic type creates no β redex at a boundary. If an sᵢ survived, the substituted result would contain a subterm of type r at that site. More directly, take the short βη-normal form of M with sᵢ free. Substitution at an atom creates no new η redex either: it cannot introduce an application to a surrounding bound variable or remove a dependence on one, by freshness. The required short form j[r] contains no proper term of type r. Thus no such site survives. Use this M with the dummy substitutions as Y(p). The only j came through Pj.

For (3) take C excluding every k head at r. Use the initial t₀,m₀ after p := Pj. With identity as the last input the first row passes, hence cannot have head k. With its actual last input it has head k by (1). Normalize with a fresh F:r→r instead. The only way to change the head at r by substituting for F is for the head already to be F. Giving it λs.c therefore returns c. Any j in the first two inputs can be renamed separately to a fresh j' of the same type: collapsing the names reflects β reduction and the normal result c has no such occurrence. This gives t₀', Z and (3).

### 4. Recovering n with the same constant endomorphism

Apply (2) to fresh V,v:V,n:N,g:r→r. As for (1), isolate the unfolding of Pj contributing the surviving j. Here the formal input p:Q has all its arguments at each head call, since it returns r. Use a fresh j' for the other copies. The result is

    Pj[U] t m f =βη j[r][V] v n g                            (4)

where U,t,m,f may use V,v,n,g but are independent of j and c. Only one j occurs in the short result. Neither Y nor its other free variables needs to be closed.

**The supplied f is not the identity.** Otherwise in (4) rename r in Pj alone to a fresh atom G, consistently giving new names to its other free variables whose types change. Keep j unchanged since its type is closed. Keep U,t,m unchanged, and use identity at G. This is well typed at G because N is closed and the first input is at the chosen U. Sending G back to r and the renamed variables back to their originals recovers (4). This renaming reflects β and η normalization: it changes no term constructors, does not identify free variables with binders, and the η freshness tests concern only bound names. The short normal form before identification must thus have the shape j[Y][V] v n g. In particular the last variable is g itself, which occurs only on the unchanged input side, since g was fresh for Pj. With exactly this spine the result type forces Y = G, but g has type r→r rather than G→G. Contradiction. Keeping the generic g in (4) is essential.

Normalize Pj[U] t m F with a fresh F:r→r. The head cannot be F: a long normal f = λs:r.D other than identity has body headed by something other than s, and cannot have head j because f is independent of j. Applying it cannot yield the head in (4). Hence the head already is j. Its N argument normalizes to n after F := f. This argument cannot have contained F in β-normal form. An outermost occurrence, bare or applied, would leave a subterm of type r→r or r respectively after β normalization. Indeed the only new redexes apply f to a single argument, with atomic result and atomic parameter. Outside those sites the normal syntax persists. But every β-normal term η-contracting to n:N is a typed η-expansion of n. With N closed its subterm types use only N's own binders and fresh local type variables, never the free atom r. Thus replacing F by λs.c leaves the head j and the N argument n intact. We make no assertion about the resulting last argument.

### 5. Fixing the type and value inputs

In both (3) and the modified (4), replace the first type and value by fresh A,a:A, leaving Z or m unchanged. Normalize before instantiating these fresh variables. At result r the head cannot be a. Substitution for a at an atom cannot create a β redex across its boundary. The head is therefore still c or j respectively. In the second computation the answer operand on j must already be r: to see this, the final result before instantiation is r, and j may in principle have extra eliminations after its package arguments. But the original (4) has exactly the displayed spine, and the change of F did not alter that spine. The fresh substitution likewise preserves its length. So this j has exactly its package arguments and returns r.

The N argument is still n up to η. Here the substituted t could contain n, so mere counting of variables would not justify the step. Compare at η-long form at N. At each stage apply the fresh variables of its spine down to a local atom. This atom is distinct from A because N is closed. The head a cannot answer there. Other heads persist, and any type operand required to be a fresh local variable must already be that variable: U cannot mention a newly introduced binder. For each term argument repeat the comparison at its domain against the corresponding fresh variable. These are the strictly smaller argument subtrees of the η-expansion of n, with spine variables renamed to fresh atoms. The comparison terminates and proves the original equality with n. This argument does not require t to be closed or U to be simple.

We can now use I = ∀X.X→X and id:I for both tests. With V,v,g still fixed auxiliary parameters, put S = λn:N.m. We have obtained

    Pj[I] id Z     (λs:r.c) =βη c
    Pj[I] id (S n) (λs:r.c) =βη j[r][U'] t' n f'

for some inputs on the right. Z and S are independent of j and c. A tempting specialization r := O and j := ΛA.ΛV.λv:V.λn:N.λg:A→A.(l n)[A] would give (l n)[O], which need not be l n. Instead rename r **only on the Pj side** to a fresh X, giving all its auxiliary term variables fresh names at their renamed types. Take c:X. Leave Z and S unchanged. This remains well typed since N is closed. Identifying the variables again reflects normalization as in (4). The first result is therefore c, and the second still has the j head with answer X and N argument n. In detail, use β-normal forms with short η-normal arguments: variable renaming introduces no redex, the N argument is the unchanged variable n, and the exact spine length forces the result instance X. The other operands may differ. No term in Z or S mentions X.

Use one fixed auxiliary variable o:O. Substitute o[D] for each extra term parameter of type D on the renamed Pj side, including those whose types depend on X. The remaining parameters of Z,S can likewise be supplied from o, specializing any unused free type parameters to I. Do not substitute for j,c or n in this cleanup. Now for d:O and l:N→O put

    j_l = ΛA.ΛV.λv:V.λn:N.λg:A→A.(l n)[A]
    J d l m = ΛX. (renamed Pj with j := j_l)[I] id m (λs:X.d[X]).

The two computations give ΛX.d[X] and ΛX.(l n)[X]. Type η proves the claimed case laws. This is where the polymorphic probe pays for the earlier isolation. The assumption o remains open.

### 6. Consequence for the marker theorem

Specialize the case operation to E = P(O)→O by taking

    J_E a b m = λp:P(O). J (a p) (λn:N.b n p) m .

Both open equations follow by term η. This gives the types and equations of [Stream.Case](../formal/FrontierResearch/Stream/Case.lean) with the one extra variable o:O. The closed Lean theorem cannot be applied literally. Here is the ordinary extension of its proof.

* In [the raw argument](../formal/FrontierResearch/Stream/Raw.lean) fix o at the empty token set, bottom, in every evaluation of Z,S,J_E. It is closed under entailment. Soundness of the open equations with arbitrary closed model arguments still gives the two raw equations, since the fixed environment for o is the same when extra variables are introduced. Equivalently abstract o over each program and apply its interpretation to bottom. In particular the separation proof gives S(bottom) different from bottom.
* The [typing argument](../formal/FrontierResearch/Positions/Relation.lean) in every marker policy admits the pair of bottoms at O. At every tag, application of bottom is bottom, and every allowed candidate contains the bottom pair. Thus the same three semantic values pass in the full, reduced and asymmetric policies. In particular the comparison with greatest tags in [Live](../formal/FrontierResearch/Markers/Live.lean) is available. No closed System F inhabitant of O is asserted.
* The rest of [reflection](../formal/FrontierResearch/Markers/Reflect.lean) uses the successor equation on arbitrary raw inputs and these typing tests. In [Bound](../formal/FrontierResearch/Markers/Bound.lean) start at bottom and repeatedly apply S then the marker mask. The shape and finite-row lemmas are unchanged. Each stage passes its own full test, any two pass the reduced tests, and a repeated finite row gives a full comparison. Reflection descends to a comparison of bottom with a masked successor, excluded by the asymmetric test. This is the same contradiction.

Thus the mixed example with N = ∀X.(X→X)→X→X in the base research state is covered, as is every N in C023. Two further shapes follow under the same interpretation of o.

* For [C022](../research/claims/C022.md), take N = ∀A.U ending at A, with U built from variables, arrows and P. The two binary policies in [Mask](../formal/FrontierResearch/Positions/Mask.lean) and [Reflect](../formal/FrontierResearch/Positions/Reflect.lean) use the same bottom pair via Positions.basic. Thus the step preserves both policies, the masked step is nonempty by raw separation and the same successor probes reflect the private comparison. The finite count and descent in [Bound](../formal/FrontierResearch/Positions/Bound.lean) need no change.
* For [C024](../research/claims/C024.md), take N = ∀A.(M→A)→A where M = ∀B.U with U built from B and arrows. In addition to the binary tests, the argument uses the six-place tests of [Setup](../formal/FrontierResearch/Continuation/Setup.lean). Abstract the auxiliary o and apply the resulting diagonal function to the all-bottom row. ValidAt.base supplies exactly the required binary and six-place memberships at O. Thus [Graph](../formal/FrontierResearch/Continuation/Graph.lean) still applies the step to six potentially different predecessors, and the asymmetric [response](../formal/FrontierResearch/Continuation/Response.lean) uses the same raw separation. [Reflection](../formal/FrontierResearch/Continuation/Reflect.lean) and the [four-observation count](../formal/FrontierResearch/Continuation/Bound.lean) then give the contradiction. For example M can be the Church numeral type, giving a non-prenex N.

These are extensions of the ordinary arguments. The existing Lean statements require closed programs. The arbitrary-N question now requires at least open cases with the auxiliary bottom assumption. We have no general exclusion of those cases. For example N = ∀A.((∀B.(∀C.C→C)→B→B)→A)→A is outside all three displayed shape tests.

### Stress tests and limits

The endomorphism really can expose a missing head. There is even a converse construction under a stronger hypothesis. Suppose term-closed Z:N, S:N→N and L:∀A.A→(N→A)→N→A obey the two open case laws at every A with the same Z,S. Write

    a[B,b,k] p = p[B] b Z (λs:R. k (ΛV.λv:V.λn:N.λg:R→R.p[V] v (S n) g))
    D y[B] b [R] k = y[R] a[B,b,k]
    C x[R] h = h (ΛB.λb:B.λm:N.λf:R→R.x[B] b [R] (back x h))
    back x h q = h (ΛV.λv:V.λm:N.λg:R→R.
                       L[R] (g (x[I] id [R] h)) (λn:N.q[V] v n g) m).

Here R is in scope in a and back. At h = a[B,b,k] the call to back at Z takes the g branch, which ignores its input and calls k. Under k the same package at S n takes the q branch. Both η rules recover q, hence back returns k on arbitrary inputs. The outer call gives x[B] b [R] k. This is conditional: the extracted cases above use o and do not supply these stronger premises. Even without such cases, taking a(p) = p[B] b m (λs:r.k p) with any available m:N refutes the old inference that an outer p head prevents all k heads. With p = ΛV.λv:V.λn:N.λg:r→r.g u for u:r it gives k p. It does not recover an arbitrary q.

The proof uses no bound on Church iterations or on type instances. It uses exactly one endomorphism at the end of each package and independence of N from the answer and V. A second endomorphism can branch the chain, and a dependent input would obstruct the separate renamings. No result here settles arbitrary T or the full source problem.
