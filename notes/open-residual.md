# Isolating the call that returns the open variable

13 December 2026 · [#55](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/55) · 17-open-residual · base deff940ad87dfbfa9c63485da4499af9533a0584

**Update on the full rule.** [The all-constructor argument](#all-constructors-at-observedt) excludes the full open P law at Observed.T, subject to independent review. Lean checks its semantic obstruction. The head simulation remains an ordinary proof. [The earlier construction](#from-the-split-to-the-full-recursion-law) retains the recursive call at one chosen answer type. Other carriers remain open.

**Positive witness, 13 December 2026.** The type proposed at the end of the earlier investigation admits the two open case equations. All programs are closed. The [scoped Lean check](../results/open-residual/check.sh) also gives the P retraction via the existing stream construction. The proof below is independent of the earlier negative arguments. No full recursive interpretation is claimed.

## Closed cases at the two-way package

Write

    Q(A) = ∀B.(B→A)→(A→B)→B→A
    H(A) = Q(A)→A
    N    = ∀A.H(A)→A
    O    = ∀X.X .

The witness consists of Z:N, S:N→N, D:N→N and J:∀R.R→(N→R)→N→R. On open variables it gives

    D (S n)       =βη n
    J[R] c l Z     =βη c
    J[R] c l (S n) =βη l n .

In particular take R = O. The variable o:O is unnecessary. All programs below are pure explicit System F. Equations defining their bodies abbreviate lambdas over the displayed arguments, with square brackets for type abstraction or application. Composition u ∘ v abbreviates λx.u (v x) at the indicated domain.

### The two constructors

For f:B→A, g:A→B and q:Q(B), the following package has type Q(A).

    lift(f,g,q)[C] u v c = f (q[C] (g ∘ u) (v ∘ f) c)

Here u:C→A, v:A→C and c:C. No inverse law on arbitrary f,g is needed. With n:N and h:H(A) define body(n,h):Q(A), and then the constructors, by

    body(n,h)[B] f g b = f (n[B] (λq:Q(B).g (h (lift(f,g,q)))))
    Z[A] h             = h (ΛB.λf:B→A.λg:A→B.λb:B.f b)
    S n[A] h           = h (ΛB.λf:B→A.λg:A→B.λb:B.f (g (h (body(n,h))))) .

Zero sends b to f. Successor instead sends the result of g to f. The case program will use this distinction. The decoder uses the two calls to h and the additional call inside body to recover the child with its original open argument.

### Decoding a successor

Fix y:N, a fresh r and k:H(r). Let Three = ∀X.X→X→X→X. For i = 0,1,2 let tᵢ be the closed selector ΛX.λx₀:X.λx₁:X.λx₂:X.xᵢ. Put W = Three→r. Define

    F : r→W         F x = λs:Three.x
    πᵢ : W→r        πᵢ w = w tᵢ
    d : r           d = y[r] k .

For p:Q(W) set read(p):Q(r) and a:H(W) as follows.

    read(p)[C] u v c = π₂ (p[C] (F ∘ u) (v ∘ π₂) c)
    a p s = s[r] (π₀ (p[r] F π₁ d))
                 (π₁ (p[r] F π₂ d))
                 (k (read(p))) .

This uses only y,r,k. In particular d is an ordinary term with no recursive call. Now define

    D y[r] k = π₀ (y[W] a) .

For arbitrary open q:Q(r) the key calculation is

    read(lift(F,π₂,q))[C] u v c
      = π₂ (F (q[C] (π₂ ∘ F ∘ u) (v ∘ π₂ ∘ F) c))
      =βη q[C] u v c .

Indeed π₂ (F x) reduces to x. Term η on the two composed functions and both η rules on the whole package give read(lift(F,π₂,q)) =βη q. This uses the actual open C,u,v,c, including both directions of the maps at C.

Take y = S n and abbreviate body(n,a) by p₁. Applying the first selector to the outer package gives the first line below. The second selector enters the body, and the third returns the package to k.

    D (S n)[r] k
      =β π₀ (F (π₁ (a p₁)))
      =β π₁ (p₁[r] F π₂ d)
      =β n[r] (λq:Q(r).π₂ (a (lift(F,π₂,q))))
      =β n[r] (λq:Q(r).k (read(lift(F,π₂,q))))
      =βη n[r] k .

The argument d disappears in the first two calls. Term η at k and type η at r give D (S n) =βη n. Neither n nor k was specialized to a constructor or a closed input.

### Selecting a branch

For c:R and l:N→R put

    J[R] c l y = y[R] (λp:Q(R).p[R] (λx:R.x) (λs:R.l (D y)) c) .

At Z this gives c. At S n the second function ignores its input and returns l (D (S n)), hence l n. There is no recursion: J passes the entire y to the independent decoder D. This reuse is why simply counting one call to the handler cannot prove the proposed exclusion.

Two controls locate the sensitive steps. If the second route uses π₁ instead of π₂ as its backward map, the callback for n returns q[r] id id d on q, with head q instead of k. The two terms do not agree on the variable. If the outer successor package is replaced by body alone, the case selector can no longer take the success branch without inspecting n: its result has head n on the variable. In the actual witness both the outer package and the third selector are present. The first local typing check also caught a wrong de Bruijn type index in the nested package. The checked lift uses the outer A at index 2 before binding C, and the inner B at index 1 after binding C.

### Consequence for the original one-sided test

Set E = P(O)→O, P(X)=∀B.B→X, and T = (N→E)→O. Taking J[E] gives exactly the same-position premise of [C021](../research/claims/C021.md). To see the implication without a formal build, let pack(B,b) = λp:P(O).p[B] b. Use the maps

    C x t       = t Z (ΛB.λb:B.x[B] b (λm:N.t (S m)))
    U y[B] b f  = y (J[E] (pack(B,b)) f) .

Here x:P(T), t,f:N→E and y:T. In U (C x) the fresh head uses the zero rule to give pack(B,b), and the tail returns λm:N.f m by the successor rule. Applying the pack gives x[B] b f up to η. Hence U (C x) =βη x. The carrier here is T, not N. This answers the local existence test positively. It does not produce a Mendler recursor for arbitrary positive operators. The earlier proposed universal obstruction, and any claim excluding open cases for all closed N, are false. The preceding branch's restricted negative arguments do not apply to this two-way package.

### Scope of the verification

[Case.lean](../formal/FrontierResearch/OpenResidual/Case.lean) defines the terms and checks Has with empty contexts. Its typed inference soundness lemma and proof-producing reduction functions use [SystemF.lean](../formal/FrontierResearch/SystemF.lean). Fuel exhaustion cannot prove an additional conversion. The normalization result for predSucc is compared to the written expansion, then shrinkQ and shrink use the raw η constructors. The separate first and next proofs use a free answer variable. [Bridge.lean](../formal/FrontierResearch/OpenResidual/Bridge.lean) checks atO on the specified open variables, samePosition at E, and boxSplit by [Stream.split](../formal/FrontierResearch/Stream/Split.lean).

Run `bash results/open-residual/check.sh` from the repository root. With Lean 4.33.1 the one-thread source replay passed. It flattens the indicated source files in dependency order, omitting imports and the unrelated final Stream.falseBox lemma so the full Truth dependency is unnecessary. It leaves no Lake outputs. The printed dependencies were propext and Quot.sound for the four typing declarations, propext for predSucc, first and next, and propext, Classical.choice and Quot.sound for atO, samePosition and boxSplit. No object-language axiom was added. This is a scoped check. Normal module integration, full audit, independent review and fresh replay remain with the lead.

## Earlier investigation

The following sections preserve earlier arguments and failed approaches from 929074e. Their open-ended questions are historical. The [last candidate](#remaining-question) is exactly the positive witness above.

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

## Open cases with o:O: removing a continuation layer

13 December 2026 · continuation from 929074e · ordinary argument for review.

Write Case(N) here for terms Z:N, S:N→N and J:O→(N→O)→N→O in the single fixed context o:O, where O = ∀A.A. Require both equations

    J c l Z     =βη c
    J c l (S n) =βη l n

on independent variables c:O, l:N→O and n:N. No assumption on o is added to conversion. This is the auxiliary version derived above, distinct from the closed Lean structure.

**Result.** Let K(M) = ∀A.(M→A)→A for closed M. Suppose each universal in M returns its own variable: from the binder, follow arrow results and enter universal bodies to the final variable, which must be bound by that binder. Check this at every sign. Then

    Case(K(M)) implies Case(M).

In particular for any simple S(B) made from B by arrows, **no** Case(Kᵈ(∀B.S(B))) exists at any finite depth d, including zero. Apply the implication repeatedly, then the auxiliary prenex exclusion above. The case d = 1 is also covered by the ordinary extension of [C024](../research/claims/C024.md). For example d = 2 over the Church type is beyond those three prior shape tests. The implication is syntactic, with unrestricted instances.

Here is a more general statement. Fix a nonempty finite list of constructors. Constructor i takes a finite list of closed payload types Mᵢ₁,...,Mᵢdᵢ, possibly empty. For fresh A put

    Hᵢ(A) = Mᵢ₁ → ... → Mᵢdᵢ → A
    N = ∀A. H₁(A) → ... → Hq(A) → A
    injᵢ(t₁,...,t_dᵢ) = ΛA.λh₁...h_q.hᵢ t₁ ... t_dᵢ .

Assume every universal in every payload returns its own variable. If Case(N) holds, **some constructor's tuple of payloads admits the two case equations** with o. For a tuple the zero and step each return one term per field, and the step, case operation and success branch take their fields as separate arguments. Thus for unary or nullary constructors one can descend to a single strictly smaller payload. This excludes arbitrary finite nesting of such sums with unary or nullary constructors over closed returning leaves already excluded above. It also gives new mixed-input exclusions by the preceding reduction. No translation into a product encoding is assumed.

### Why one fixed answer barrier is insufficient

The head of J c l m [X] for a fresh X must be m, since replacing m must give two different free heads. It is tempting to put a fresh-atom barrier around this one call and then test the returned n at a new answer atom inside l's argument. But the latter argument can contain another invocation of m after the new type binder. The outer call alone need not supply the data. We instead hide the answer separately at **every** invocation, including any copies created during reduction.

Normalize and expand the two inputs at N. Z must have head h_j after introductions, and S n must have head h_i. An o or n head would survive the first decoder call, contradicting the required c or l head. Write the payloads of S n as terms t_b(A,h,n) of the closed types Mᵢb. They may use all handlers, the answer type, o and n arbitrarily. Use the analogous notation for Z. We will show that the same open equations hold with each payload replaced by

    t_b(O, (λfields.o) for each handler, n).

A nullary handler here is o. The point is to replace the parameters **inside the payloads only**, retaining the call to the real h_i. The result has the form injᵢ(T(n)) with T(n) independent of A and the handlers, and similarly injⱼ(T₀) for zero.

### Hiding an answer at every invocation

Use auxiliary type expressions box(A) with no eliminator and with substitution acting inside the box. Introduce an auxiliary term form wrapᵢ(A,h,t₁,...,t_dᵢ) of type box(A) for h:Hᵢ(A) and t_b:Mᵢb. It has no computation rule. For each handler use

    proxyᵢ(A,h) = λfields.wrapᵢ(A,h,fields) : Hᵢ(box(A)).

Inside each payload replace A by box(A) and each handler by its proxy. This is well typed because the payload types are closed. Outside the payload the constructor still calls its actual handler. There are two translations of this auxiliary syntax into System F.

* Reveal box(A) as A and wrap as h applied to all its fields, recursively translating subterms. The proxy becomes η-equal to h, so the original equation is recovered.
* Forget box(A) to O and wrap to o, ignoring its arguments. The proxy becomes the constant handler in the desired replacement.

Both translations commute with substitution by renaming binders apart from o and the ambient variables. This includes type substitution into a box. Use only term and type β to normalize in the auxiliary syntax. Every β step translates on revelation into at least one ordinary β step, since the handler and all fields are retained, including in the nullary case. Thus normalization terminates. Forgetting can drop steps but preserves conversion. Boxes are type constructors in this proof, not tags that can be inspected by the programs.

### Reading an open variable after revelation

We need the following observation. Take an auxiliary term at a box-free type L with all universals returning their own variables. If revealing it gives a variable y:L up to βη, then forgetting it does too. Require y an ordinary variable with that same box-free declared type in the auxiliary context. Other variables may have arbitrary types.

Test the term on the fresh variables of the spine of L down to an atom. Normalize by auxiliary β. At this atom the head cannot be a wrap because box(A) is neither an atom nor an arrow nor a universal. The head is an ordinary variable. Revelation leaves it and its elimination spine intact, with any new redexes confined to arguments. Comparison at the atom forces head y and the same number and order of eliminations. There is at most one type binder along the spine: two would have to bind the same last occurrence. If present, its type operand in the auxiliary term must be the fresh answer atom. Indeed it returns that operand after exactly the indicated eliminations, and the actual auxiliary result is the atom itself. A boxed operand would return a box. All term operands are therefore at the same box-free types as the fresh inputs. Each reveals to the corresponding variable up to η by comparison of the two normal spines. Repeat on these strictly smaller domain subtrees, with surrounding spine binders instantiated at fresh atoms. The returning condition persists. At a bare variable there is nothing further to test. After forgetting, reassemble by both η rules. This proves the observation even when a wrap contains arbitrary higher-order arguments.

Apply this to J c l on the two modified inputs at a fresh X. At the result atom X the head is again ordinary. Revelation must give c[X] or l n [X]. Both c and l return their type operand, so in either case that operand is exactly X before revelation. In the latter case the argument to l is at the box-free type N and reveals to n. The observation applies because N itself is returning throughout. Hence forgetting gives c[X] and l n [X]. Abstract X and contract type η. This proves the two simultaneous replacements, with no assumption on how many calls the decoder makes.

### Passing to a proper tuple

Let i be the successor constructor. Write T(n) for the resulting tuple. If the zero constructor is also i, use the following tuple operations with branch b taking the i-fields to O.

    zero        = T₀
    step(v)     = T(injᵢ(v))
    choose c b u = J c (λn:N.n[O] handlers) (injᵢ(u))

where handler i is b and all other handlers return o. The zero equation follows from the modified zero equation. The step equation first returns injᵢ(v) at these handlers and thus b v.

If zero has a different constructor j, keep the same step. Use zero = T(injⱼ(dummy)) with each dummy field of type D supplied by o[D]. Use the same choose with handler j returning c and handler i still b. Both equations now follow from the modified successor equation. All terms are independent of c and b except for choose. An empty tuple is impossible because the same expression would have to return c and the independent b:O. For one field these operations are precisely Case(Mᵢ₁). This proves the stated descent.

### Attempts to falsify the transfer

* The replacement is not literal equality at the payload term. For a closed payload M = ∀B.(∀Y.Y→B)→B, one can return ΛB.λk.k[A] (h (o[M])) at a single handler h:M→A. Replacing A,h changes that normal form. The proof compares only the two open results, under the returning hypothesis.
* Without the returning condition, the reading observation fails. Take M = ∀Y.∀X.X and v:M. The auxiliary term ΛY.ΛX.v[box(Y)][X] has type M and reveals to v up to η. Forgetting gives ΛY.ΛX.v[O][X], different on the open variable. Even requiring binders to be used is insufficient. For M = ∀Y.Y→∀X.X, v:M, take ΛY.λy:Y.ΛX.v[box(Y)] (wrap₁(Y,y))[X] with a nullary wrapper. This reveals to v but forgets to a term using v[O] o. These refute the unrestricted observation, not the conjectured impossibility.
* The proof uses closed payloads. In ∀A.((A→A)→A)→A the handler input depends on A. A payload constructed at box(A) would have type box(A)→box(A) and cannot be passed to the actual handler at A by this rule. That specific prenex example is independently excluded. More than one payload in a constructor also gives a tuple obligation, not automatically a case on one component.

The general question with o:O remains open here. The exact residual issues include terms that store the answer in a non-returning universal and payloads that depend on the answer. No assumption that every case program factors through a smaller closed type has been made.

## Several fields and arbitrarily many layers

**Theorem for a recursive grammar.** Use the same open o:O. Start with any closed ∀B.S(B) with S a simple arrow type over B. Close this collection under the finite constructor formation above, with any nonempty finite list of constructors and any finite number of earlier types as fields of each constructor. All fields are independent of the answer of the constructor type. Every universal returns its own variable. No finite tuple of types in this grammar has the two case equations. In particular the result applies to one N, and hence excludes the mixed T built from that N. This includes trees of types with repeated or different fields, not recursive types in the object language.

For example let C be Church numerals and D = ∀A.A→(C→C→A)→A. Then N = ∀A.(D→A)→(C→D→A)→A is covered. All quantifiers of C,D,N are genuine System F binders. No data-generation hypothesis restricts the open n.

### Removing one constructor field of a tuple

Write a tuple as a list of types N₁,...,N_m. The putative programs have zeros Zᵢ:Nᵢ, components Sᵢ taking the entire tuple to Nᵢ, and J taking c:O, l:N₁→...→N_m→O and the tuple to O. Their equations are

    J c l Z       =βη c
    J c l (S x)   =βη l x₁ ... x_m

with separate arguments throughout. For m = 0 they contradict independence of c,l. Fix a derivation tree of the grammar for each field. Call the initial types leaves and the other types sums. Use induction on the total number of nodes of these trees, counting repeated subtrees separately.

Suppose a sum component Sᵢ x in long form, after its introductions, starts at one of its own handlers, say constructor b. Apply the box argument to that component only. The whole right side l x₁ ... x_m [X] is preserved by applying the reading observation at each N_j. Hence Sᵢ x may be replaced by inj_b(T(x)) with payloads independent of its introduced answer and handlers. If Zᵢ starts at a handler, the same argument gives a fixed injection for it. The only other possible head of Zᵢ is o. In that case replace Zᵢ by inj_b of dummy fields. To see that this preserves the zero equation, normalize J at fresh X with that one component replaced by a variable. If its head were the variable, supplying Zᵢ would give head o, impossible. Any other head persists, so it is c and its only operand is X. Thus any replacement works.

Replace field i in the tuple by the fields of constructor b. Write E(v) for reinserting the injection there, leaving all other components unchanged. On input v take S(E(v)) with the injection at i stripped off, retaining its payloads as separate fields. The new case operation reinserts the injection, then uses J with a branch that takes x and calls xᵢ at O. Handler b passes all the other x fields and its own payloads, in the new order, to the requested success branch. All other handlers return c. If zero uses b, strip it off the zero tuple as well. If zero uses another constructor, use as new zero the stripped S(x*) for a tuple x* having that different constructor at i and dummy values elsewhere. Substitution into the two equations verifies both cases as in the one-field calculation. At least the sum node itself disappears, so induction rules this out.

### The remaining heads

We can therefore assume every sum component after introductions has head o or some input x_j. No such assumption is made on leaf outputs. We give the rest of the argument in the repository's raw model. Here are the exact parts of the existing tests used below.

1. Use [Positions](../formal/FrontierResearch/Positions/Relation.lean) with two tags, bottom and greatest. At bottom allow every binary candidate containing the bottom pair. At greatest the reduced policy allows total, and the full policy also allows comparison of emptiness (the bit). Use F for the full relation at a type. Apply typing to each program with o fixed at bottom, as in the auxiliary marker argument. The open laws hold on arbitrary closed model values. A closed value here is closed under token entailment.
2. For a value v, let read(v) apply it to greatest and let cut(v) be mask(read(v)) from [Mask](../formal/FrontierResearch/Positions/Mask.lean). The cut returns bottom at bottom and retains the reading at greatest. Call a value quiet when its application to bottom is bottom. At any of these outer types **any two quiet values pass the reduced relation**: the bottom test sees bottom on both sides and the total test at greatest ends in total. At the full relation only the comparison at greatest with the bit remains for quiet values. Cutting both sides preserves F. Quiet need not mean equal to one's cut.
3. At a leaf, the full comparison of the readings with B assigned the bit has finitely many distinct rows by [the arrow count](../formal/FrontierResearch/Positions/Body.lean). Group self-related leaf outputs by that row. Equal rows and self-relation give comparison in both directions. For outputs of S on any two quiet input tuples the reduced comparison already holds by typing. Therefore equal leaf rows give full comparison of the **uncut** leaf outputs as well: the body is simple and its test at any assignment does not change between policies. This is the [combine argument](../formal/FrontierResearch/Positions/Mask.lean). We do not apply that argument to the bodies of sums.

For any quiet inputs, **each sum output is quiet**. A head o yields bottom. Otherwise evaluate at bottom for its outer type binder. Its head x_j must first take a type operand, because every input type begins with a universal. In the outer body there is only one type variable, now given tag bottom. Every compound operand also has tag bottom in this model. Hence the head call gives bottom and so do all further eliminations. This statement is about the entire residual function after the outer binder: apply to arbitrary closed arguments for the remaining arrows and use model η. Moreover if x_j itself is bottom then the whole output is bottom even before cutting, for every outer tag. Both facts allow arbitrary subterms in the arguments.

### Reflection with no finiteness requirement on a sum

For quiet tuples x,y, if S(x),S(y) pass F componentwise, then x,y pass F componentwise. Otherwise pick a failing input field i. It fails at the greatest tag with the bit. Follow the arrow tests of its body down to the final B, choosing a pair of closed related inputs at each failure. There is no intervening universal on that spine. This gives two finite argument lists u,v. On **every** F-related pair at field i, reading at greatest and applying u,v respectively yields equal emptiness bits. On xᵢ,yᵢ the bits differ.

Use two raw success branches ignoring all fields but i, returning the mask of that final answer on their respective side. They pass the function test into O: the default tag sees bottom, total is automatic and the private bit is exactly the stated comparison. The finite application lists, masks and ignored inputs define closed model functions by the [finite application and mask lemmas](../formal/FrontierResearch/Positions/Reflect.lean), with one argument abstraction per field. Use bottom for c. Typing of J on S(x),S(y) and the raw successor equation now give an F-related pair at O. Reading at greatest with the bit contradicts the chosen difference. This proves reflection without counting any rows at the argument types in u,v.

### Finite comparison covers

Draw an edge j → i for each sum output i with head x_j. No edges enter leaves or o-headed sums. Every vertex has at most one incoming edge. A cycle consists solely of sums. If all its fields are bottom, they remain bottom under S, by the head calculation. In what follows keep the cycle fields bottom. This restriction is needed only on the orbit and on the test tuples used to build covers.

For each noncycle field i, cover the quiet F-self-related values at that field by finitely many classes within which every ordered pair passes F. This does not require transitivity of F. For leaves take the rows of the readings as above. For sums work from the sinks back in the graph after removing cycles. A noncycle vertex cannot have an edge into a cycle since every cycle vertex already has an incoming edge.

To construct the cover at i, vary only xᵢ over those values and put bottom at all other fields. Apply S. Every leaf output has one of finitely many reading rows. Every sum output without an edge from i is bottom, even if it mentions xᵢ in a subterm. Each sum output with an edge from i is quiet and self-related by the head calculation and typing, and has an already constructed class. Record these finitely many entries as a profile, choosing the first class in any finite enumeration if necessary. Equal profiles give full comparison of the uncut outputs: use point 3 for the leaves and the existing covers for sums. Reflection now gives the desired comparison at i. This completes the induction. In particular it never assumes that an arbitrary function space over an independently quantified argument has finitely many rows.

### The impossible orbit

Start at the all-bottom tuple and repeatedly apply S then cut every component. All stages are quiet and self-related, and cycle fields remain bottom. By the finite covers some two stages are F-related. A comparison of two positive stages gives a full comparison of the uncut successors: for leaves use reduced typing and combine, and for sums the uncut values were already quiet and cutting did not change their readings. Reflection therefore descends to a comparison of the all-bottom tuple with a positive stage.

This last comparison is impossible. First S(bottom) cannot be all bottom. If it were, it would be below Z componentwise. With c bottom and l constantly greatest, monotonicity of J and the two raw equations would give greatest below bottom. All sum outputs on bottom are bottom, so some leaf output is nonempty. It stays nonempty on any input by monotonicity. Reading a nonempty value at greatest is nonempty by [detection](../formal/FrontierResearch/Positions/Relation.lean), and cutting preserves the reading. Supply greatest at every remaining arrow input of the simple leaf body. Each such pair of greatest values is related with B assigned the bit, by induction on arrows. Repeated detection gives a nonempty result against bottom, contradicting full comparison. If there are no leaves the contradiction already occurs at S(bottom).

This finishes the ordinary proof for the recursive grammar. It does not assert that all closed types have this grammar. For example in ∀A.((M→(A→A)→A)→A) with M a closed continuation the handler has an answer-dependent field and the whole body is not simple. The box replacement for independent payloads does not typecheck there.

## Descent through answer-dependent simple inputs

A different descent works for a mixed operation, without the returning condition on its closed input. For any closed M take a finite list D₁(R),...,D_d(R) of simple types over R, meaning just R and arrows, of arbitrary order. Use either row

    Q(R) = ∀V.V → M → D₁(R) → ... → D_d(R) → R
    Q(R) =         M → D₁(R) → ... → D_d(R) → R
    H(R) = Q(R) → R
    N    = ∀R.H(R) → R .

**Claim.** Case(N) implies Case(M) with the same allowance o:O. For d = 0 even the premise is impossible. Thus the preceding exclusions can be surrounded by any finite number of these layers. In particular the mixed type of the earlier question can itself serve as the next position type. This result is for a single handler taking one package. It is not an induction over arbitrary System F types.

### Forcing one stack from the case equation

By the head comparison used for sums, S n at its abstract answer must start with the bound handler. This conclusion uses both case equations to force J to start at its data input. Give the success branch the term

    λn:N.ΛA.n[A] (k[A])     with k:∀A.H(A) fresh.

At a fresh r the successor equation returns n[r] (k[r]). Use the single-call head trace, unfolding the input S n at each head call and colouring n. Only one n survives in the short result. Keep its invocation and put o[N] for n in every other invocation. This gives

    (S n)[W] a L =βη n[r] (k[r])

with a,L independent of n. The fixed c can first be replaced by o. The decoder context is now just o,k and r. This use of the head trace does not assume the syntactic argument of l came entirely from the first invocation.

Use the mixed U,D calculation from the earlier proof. In the package map keep the independent inputs unchanged. Replace each supplied g:Dᵢ(W) by its transport to Dᵢ(G). At R use D in that direction and U in the other. At an arrow abstract the new input, transport it in reverse, apply the given function, and transport the result forward in the required direction. The translation still reduces to identity by both η rules. To check the integer count, regard the W side as level zero and the G side as level one. In an expression mapping from side a to side b placed at level b, the supplied expression occurs once at level a, and each new bound variable occurs at its binder level. At an atom this is the count change of U or D. At an arrow the new parameter is bound at b, and its reverse map occurs at a in the application, putting its variable back at b. This proves the count invariant by induction. As before the surviving n must reach G with an instance translating to r. Here n has only the one outer type operand. Hence W = r.

Normalize a(p) with p:Q(r). Its head must be p, since o and k would persist. Now put n := ΛA.λh:H(A).h (j[A]) with fresh j:∀A.Q(A). Isolate the expansion contributing the unique k, replacing other k colours by a fresh k'. This gives

    a(Pj) =βη k[r] (j[r])

for Pj:Q(r) independent of k. These isolations allow unreduced terms inside arguments and earlier invocations inside later ones.

### Reaching the package even with several choices

Write U,t for the initial type and value inputs when present. Omit this pair throughout for the second grammar. At the first row of a(p) the actual call after substitution is Pj[U₀] t₀ m₀ f₁ ... f_d. The same candidates as in the mixed proof apply. In particular the independent inputs always pass at the ordinary interpretations. At r first exclude all k heads. With fixed dummy simple inputs returning a protected u:r, the row cannot have head k. With its actual simple inputs it does. Thus d is nonzero, and with fresh variables in the simple slots, the normal head must be one of them. Replacing all by constant functions returning c:r gives

    Pj[U₀] t₀' Z (const c) ... (const c) =βη c.

Here const at an atom is the value itself. As before rename j separately in the first two inputs to leave them independent of j.

Next exclude just k[r] (j[r]) at r. A failing p row must have a failing simple input. Apply that input to passing arguments down to the atom and continue inside its long body. At a head which is a previously bound simple variable (now assigned a passing value), some simple argument must again fail. Each move enters a proper argument subtree of the original long form of a(p), skipping its introductions. Thus the path ends. A head o passes. At a k head equality to the excluded term forces precisely k[r] M' with M' becoming j[r]. In particular a compound answer with further eliminations is not a match. We now have M' with p := Pj and earlier simple variables supplied by actual terms. Those terms might contain j, so independence needs proof.

Apply the resulting package to fresh V,v:V when present, n:M and the list gᵢ:Dᵢ(r). The unique surviving j cannot come from any of the supplied simple terms. To see this, take their long forms before insertion. A j under an ambient free head cannot escape that neutral application. In the rest of a simple term follow applications of locally bound simple variables. Their arguments are simple too. A reached j is already applied down to r, with its full package spine and possibly extra eliminations. All local term binders on the way to that head are simple and there are no local type binders. Its type operands cannot include the later fresh V. This suffices for the first grammar.

For the second grammar the same head would already carry its M argument. This argument can depend on the local simple variables, but cannot become the later fresh n:M by substituting for them. In detail, put the argument in long form and compare with the η-expansion of n. At each domain subtree of this comparison the required result atom comes from the binders of the closed M, distinct from r. A local simple variable can head a fully applied expression only at r. Any other head persists under substitution for the simple variables. In particular at the root it would already have to be n, which was fresh. This excludes the proposed source of j. These arguments concern the copy supplying the final head, regardless of duplication.

Consequently we can rename j in all supplied simple terms to j' without affecting the short result. Abstracting p gives Y(Pj) =βη j[r] with Y independent of j, by η. Isolate the call returning j, just as in (4). We have

    Pj[U] t m f₁ ... f_d =βη j[r][V] v n g₁ ... g_d           (*)

where the inputs on the left are independent of j and may depend on n and all gᵢ. The fᵢ here denote this new call's inputs.

### Why all simple slots can be made constant at once

It would not suffice to show that at least one input is used. We show that each long fᵢ after its introductions has head some g_b. Separate r on the Pj and f sides together, renaming it to a fresh G there, leaving U,t,m alone. As before use new names for any changed free variables and keep j itself. In particular the f side has variables g'_b:D_b(G). The M type is unchanged. Sending the names back reflects normalization. Thus the result still has the displayed j spine, now at G, and its simple arguments are g'_b up to η. Indeed the unrenamed g_b on the U,t,m side have types over r and cannot occupy those slots. There is no other preimage of the same variable name. This separation is essential because m could use the original g_b inside an impredicative program.

Here are details of the projection to simple terms used in the argument. At simple types over G take β-normal long forms. Retain introductions and heads from the chosen simple variables and the simple variables bound in this traversal, recursively projecting their simple arguments. At result G send any other neutral head to a fixed constant star:G, with one exception described next. All unchosen ambient variables remain free and inert during the projection.

For each requested slot b, introduce fresh simple arguments y for the complete spine of D_b(G). In the projection for b, at a head of exactly the form

    j[G][V'] v' n' w₁ ... w_d : G

project w_b recursively and apply it to y. Omit the V',v' pair when absent. Treat every other j spine as an ordinary discarded head. Bind the y outside the result. This is a simple expression of type D_b(G). In particular the test for this exception uses only the head, its type operand and spine length, never a term equality test on its inputs.

Projection commutes up to simple βη with substitution of j-free simple terms for chosen simple variables, using the projection without the exception on those terms. One verification is by hereditary substitution on normal forms. On a retained head different from the substituted variable, recurse on its arguments. An inert head remains inert and a matching j keeps its spine since its head cannot reduce and the substitution is term-only. At the substituted head, first process the arguments and then apply the replacement lambda to them. These new cuts are on the strict domain subtypes of the head type. Repeat with projection using the exception also on arguments passed into that lambda. Its original body has no j, but a substituted argument may have one. This more general induction allows replacements with j as well, projecting both sides with the same exception and keeping y fresh throughout. Induct lexicographically on the cut type size and the traversed term. No cut created here has a universal type or a non-simple domain. The same description permits a binder of the retained simple language to be opened with a fresh name. Discarded subtrees need no recursive test because their heads are fixed. This proves the commutation needed for simultaneous substitution by using distinct fresh placeholders.

In the separated left side of (*) put fresh simple placeholders Fᵢ instead of the fᵢ. Its projection for b depends on F and star but not g': the g' occur only in the replaced fᵢ. Use g' as retained variables when projecting those inputs. The projection of the right side gives g'_b by η. Thus the tuple of projections of the fᵢ has a left inverse on the tuple of simple variables g'. All other neutral heads in the fᵢ were discarded. Interpret G by two elements, star by one fixed element and simple arrows by all functions. The tuple map is an injection from a finite set to itself, hence onto.

A projected fᵢ headed after introductions by star is not onto. Neither is one headed by a local parameter: at a fixed list of arguments with that parameter constantly zero, the answer is always zero, excluding the constant-one output. Thus each projected head, and hence each actual head, is a g'_b. Renaming back proves the assertion. No finite semantics of System F was used.

Now substitute constants returning c for all g_b in (*). Every fᵢ becomes the required constant up to βη. The head j and the argument n remain. In t,m only, replace the new c by a fresh dummy u:r. This preserves the head and n: identifying u with c reflects normalization, and neither occurs in the required n. The other returned operands are immaterial. Hence we have the same two constant-input tests as before. When the V input is present, use the earlier fresh-type comparison to set both initial pairs to I,id. Rename the answer on the Pj side alone, discharge auxiliary variables with o, and abstract X as before. In j_l simply ignore all the simple arguments and return (l n)[A]. This gives Case(M).

### Boundaries of this descent

A function occupying a single slot need not be the identity. For instance on (R→R→R) the transformation interchanging the two arguments is its own inverse. The finite projection uses only what is needed for simultaneous constant replacement. Replacing simple arguments by arbitrary types in this argument would allow new polymorphic cuts. For instance a supplied variable at ∀X.X can return the later fresh answer atom and the argument excluding simple heads no longer applies. The following tuple variant deals with several independent payloads. The position type in the last example of the preceding section is now covered when its M is covered here. No general conversion of a finite closed type into this grammar is proved.

### Several closed inputs in a package

Replace M by a nonempty list of closed types M₁,...,M_s as consecutive arguments of Q. The conclusion becomes the tuple case equations from the preceding section. Here are the changes.

* The package map passes all those arguments unchanged. Each passes its ordinary interpretation independently. In the failing row the zero tuple consists of all those inputs with the same separate renaming of j.
* In the recovery test use fresh n₁,...,n_s. Without V the first closed argument suffices to exclude the simple parameters as the origin of j. Each other argument is independently compared to its own fresh variable. The simple projection discards all these operands and has the same output slots. Changing the constants and fixing the V input preserve every nᵢ by the same separate head comparisons.
* The step tuple consists of the s recovered input expressions, each abstracted over the whole list of nᵢ. The polymorphic probe returns (l n₁ ... n_s)[A]. Separate renaming of the answer still typechecks, since each Mᵢ is closed. This yields both open equations for the tuple. Consequently the tuple exclusion applies whenever all the Mᵢ belong to the recursive constructor grammar.

### Remaining question

**Update.** The [closed case construction](#closed-cases-at-the-two-way-package) above answers this question positively. The following paragraph records the earlier boundary.

For example put

    N* = ∀A.((∀B.(B→A)→(A→B)→B→A)→A)→A .

This is outside the displayed grammars. In the package of N* the locally bound B occurs in function types interacting with the answer A in both directions. Treating B as another fixed closed field would lose the type application chosen by the caller. Treating B→A and A→B as simple types over A would identify two independent atoms. Neither the box replacement nor the projection proof here licenses that step. This is a boundary of the argument, not a witness for the case operation. The remaining question is whether one can retain the choice of B in the return of the open variable while still forcing the necessary response to the zero branch.

## From the split to the full recursion law

13 December 2026. The next test is the [open Mendler equation](../sources/mendler.md) with arbitrary fresh Y, g and p, including the literal instance at T, the identity, the recursive call and the original p. I apply [C019](../research/claims/C019.md) at the stream carrier above, check which changes to the result spine preserve that obstruction, then test the two-way package with an answer-dependent handler.

### The stream carrier cannot work

**Lean theorem.** In a finite carrier follow universal bodies and arrow results to the final variable. If it is bound on this path and has only positive occurrences within the body of its binder, no closed programs at this carrier satisfy both typings and the full equation at P. The proof permits arbitrary domains before that binder, type parameters and unrestricted impredicative applications. In particular this excludes every (N→E)→O above for every choice of constructor, including the one that splits P.

In C019's unary interpretation choose all tags, and the least candidate (bottom alone) at that binder. This suffices by variance. To enlarge that candidate, transport membership covariantly through positive occurrences and contravariantly through negative ones. An arrow reverses the direction on its domain and a quantifier uses the same code and candidate on both sides. Now let each token of y occur at some passing stage. Following any fixed admissible argument or tag preserves this property, since a token of application requires just one function token with a finite list of requirements on that fixed argument. At the end every stage gives bottom, hence so does y. Thus the union of the constructor chain passes. C019 proves the union closed and rules out even a passing upper bound.

[Height.lean](../formal/FrontierResearch/OpenResidual/Height.lean) proves noLaw and noBox. Run [height.sh](../results/open-residual/height.sh). The variance induction adapts the repository's Instances.vary to the unary interpretation. The restriction matters. For example the ordinary iterator in C019 ends at a variable with both signs, and its passing stages have no passing upper bound.

### A different carrier keeps the recursive call

**Lean theorem for one observation type.** Use new local names throughout this section.

    P X = ∀B.B→X
    Q A = ∀B.(B→A)→(A→B)→A
    H A = ∀X.(X→A)→(X→Q A)→P X→A
    T   = ∀A.H A→A
    V L = H L→L
    G(Y,D) = ∀X.(X→D)→(X→Y)→P X→Y

Here T has no proper subtree closed on its own. Its negative X binder is unsafe in [C031](../research/claims/C031.md), since X occurs negatively in X→A. The programs below have types

    C : P T→T
    R : ∀Y.∀L.G(Y,V L)→T→Y

and satisfy this equation at independent open Y,L,g,p.

    R[Y,L] g (C p) =βη g[T] (λx:T.λk:H L.x[L] k) (R[Y,L] g) p      (1)

The first map supplies the child at a chosen L with *every* open handler there. The full law requires G(Y,T) and the whole identity. In particular L is outside the step.

For f:B→A, d:A→B, q:Q B and h:H A define

    M(f,d,q)[D] m n = f (q[D] (d ∘ m) (n ∘ f))
    pull(h,f,d)[Z] u v p = d (h[Z] (f ∘ u) (λz:Z.M(f,d,v z)) p)
    C p[A] h = h[T] (λx:T.x[A] h)
                    (λx:T.ΛB.λf:B→A.λd:A→B.f (x[B] (pull(h,f,d)))) p .

Thus M moves Q forward and pull moves H back. The first map into h supports recursion. The second permits a different answer type for inspecting the same child. The extra outer application of f will matter below.

Use a Church pair W = Y × V L, meaning ∀D.(Y→V L→D)→D, with the ordinary two projections. Write left for the first projection. For k:H L and s:W put

    πₖ s = (second s) k
    Fₛ l = pair (left s) (λ_:H L.l) .

For every k,s the composite πₖ ∘ Fₛ is the identity at L. In particular s may be neutral. Define a:H W, using u:X→W, v:X→Q W, p:P X.

    j x k = πₖ (v x[L] F(u x) πₖ)
    a[X] u v p = pair (g[X] j (left ∘ u) p)
                      (λk:H L.k[X] (πₖ ∘ u) (λx:X.M(πₖ,F(u x),v x)) p)
    R[Y,L] g t = left (t[W] a) .

Here F(u x) means F with seed u x. No clause of a refers to a. For arbitrary s,t:W, q:Q L,

    M(πₖ,Fₜ,M(Fₛ,πₖ,q))[D] m n
      =β πₖ (Fₛ (q[D] (πₖ ∘ Fₜ ∘ m) (n ∘ πₖ ∘ Fₛ)))
      =βη q[D] m n .

Hence pull(a,Fₛ,πₖ) =βη k. Indeed on Z,u,v,p the second component uses πₖ ∘ Fₛ ∘ u and the displayed double M with t = Fₛ (u z). Both cancellations hold even when the seeds differ. At C p, j x k therefore returns x[L] k. The other map passed to g is λx:T.left (x[W] a), exactly the recursive call. Contract η to get (1). This proof needs no pair η, no equation on g and no assumption that x was constructed.

[Observed.lean](../formal/FrontierResearch/OpenResidual/Observed.lean) checks both closed programs, both endpoints at term indices p,g and type indices L,Y, and compute. Run [observed.sh](../results/open-residual/observed.sh). The computation proof compares β results with Check.norm, then shrinkQ and shrinkK contract the explicit η expansions. The first check caught a missing closing parenthesis in C. Both new scripts passed with Lean 4.33.1, one thread and no Lake outputs. The typing results use propext and Quot.sound, compute uses propext, and noLaw and noBox use propext, Classical.choice and Quot.sound. These are scoped source replays. They do not establish the ordinary results below or replace integration checks.

### What this already gives

**Ordinary consequences.** For the same C, define

    U t[B] b[L] k = R[L,L] (ΛX.λj:X→V L.λu:X→L.λp:P X.j (p[B] b) k) t .

By (1), U (C p)[B] b[L] k gives (p[B] b)[L] k. Both η rules recover p. More generally a step G(Y,T) obtained from any open g:G(Y,V L) by precomposing its first input with evaluation at L satisfies the exact original equation for that step, using R[Y,L] g as the recursive function. The choice of L can be impredicative, even L = T.

Any nonempty finite list of preselected types Lᵢ works simultaneously. Use W = Y × (∏ᵢ V Lᵢ) with nested Church pairs, project coordinate i and apply k for πᵢₖ, and define Fᵢₛ l by copying the projections of s except for slot i, where it returns the constant l. Make the second field of a a tuple of the indicated handlers, and j x a tuple of observations. Each proof uses only πᵢₖ ∘ Fᵢₛ = id, including when M sees two different seeds. For an empty request list simply use t[Y] with the handler ignoring v and calling the iteration step at X with u and p.

For comparison, [#62 at 202f630](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/notes/finite-specialisation.md) gives D(C x) = x for both readers. At the Boolean carrier, pairing x,y by C (λb:Bool.b[T] x y) and projecting by D at true and false does return x and y by open βη. Neither this fact nor the analogous P split retains a recursive function as in (1). Both of those carriers fall under [C045](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/research/claims/C045.md). The new H lies outside that test.

### Why this C cannot satisfy the full rule

**Ordinary proof for the displayed C, pending independent review.** The claim here quantifies over every closed r:∀Y.G(Y,T)→T→Y, with arbitrary type applications. It fixes C. Assume for contradiction

    r[Y] g (C p) =βη g[T] id (r[Y] g) p                              (2)

on open Y,g,p. Use the usual normalization and confluence of explicit System F, as in the earlier syntactic tests below. All head reductions in the proof are β steps. At a variable result type two convertible neutral terms have the same head and spine, with convertible term arguments and identical type arguments. This follows by comparing long normal forms. In particular both η rules are allowed.

#### A fixed answer cannot transmit the identity through the two functions

Fix W and h:H W in any ambient context. They are independent of a fresh type X and the input x below. Consider exactly these two interfaces and their actual implementations at X=T.

    a : X→W
    b : ∀B.(B→W)→(W→B)→X→B
    a₀ z = z[W] h
    b₀[B] f d z = z[B] (pull(h,f,d))

There is no term J:X→T in that context extended by X,a,b,p':P X which becomes the identity after X:=T, a:=a₀, b:=b₀, p':=p for an ambient variable p:P T. The context may itself use p. In particular the assertion does not assume linear use, or any fixed order of nested calls.

To see this, normalize J x[L] k at a fresh variable L, with x:X and k:H L fresh. The only way a head x can appear at L after substitution is through the last input to a or b. Here is the detailed check. A normal term of type L or X has variable head. An a or b head at either atomic type must have all its displayed arguments, possibly followed by more. Its argument z:X also has variable head. After substitution a and b replace their calls by that argument applied to a type and a handler, followed by the old remaining eliminations. Follow z recursively. This strictly descends into the normal term. Every head other than a,b stays neutral, including p' which becomes p. Thus no pending elimination can disappear. Off this path arbitrary new β reductions in arguments are harmless. The head must end at x, and x:X originally had no eliminations. Each use of a or b adds at least two. The target x[L] k has exactly two. Hence exactly one use occurred. It cannot be a since W is independent of L. It must be b[L] f d x and, after substitution, we obtain

    pull(h,f,d) =βη k                                               (3)

for some f:L→W and d:W→L which may use k and x. In particular the outer f in C is *outside* b. It is not assumed to be strict in its argument.

Specialize k to ΛZ.λu:Z→L.λv:Z→Q L.λq:P Z.u (q[I] id), with I=∀D.D→D. In (3) use Z=I, u constant at a fresh l:L, q constant at id:I, and v constant at a Q L ignoring its arguments and returning o[L] for a fresh o:O. The letter o is just an open variable in the contradiction. The right side is l. On the left l occurs only in f l, through f ∘ u. More explicitly, after specializing k let

    E l = f l
    D w = d (h[I] (λ_:I.w) (λz:I.M(f,d,v z)) q) .

We have D(E l) =βη l on a fresh variable, with W independent of L. This is impossible even with the auxiliary variables. Instantiate L at W→W and take a fresh t:W→W. Put m = λw:W.t ((D w) w). Then m (E m) =βη t (m (E m)). A finite long normal form cannot equal one containing itself as a proper argument at head t. Equivalently, the latter has one extra free occurrence of t since η expansion or contraction adds or deletes none. This proves the assertion.

#### Follow each use of the data separately

Let y:T be a variable. The current term F:T→Y starts as r[Y] g. We maintain a substitution under which F becomes convertible to r[Y] g. It sends y to C p. The other free symbols besides g and Y will be introduced below. Use weak head reduction on F y. Whenever the head is y it has at least [W] h on its stack, since the result is atomic. Unfold just that call by the following rule, retaining all further eliminations.

    y[W] h   ↦   h[Xᵢ] aᵢ (λz:Xᵢ.ΛB.λf:B→W.λd:W→B.f (bᵢ[B] f d z)) pᵢ .

Use a different fresh Xᵢ,aᵢ,bᵢ,pᵢ for every such event, with exactly the interface types above at W and pᵢ:P Xᵢ. Record W,h before taking the step. Extend the substitution by Xᵢ:=T, pᵢ:=p and the displayed implementations a₀,b₀ at the already substituted W,h. This makes sense in order of introduction. No earlier assignment depends on a later event. Under substitution this unfolding is precisely the head β reduction of C p. Use the implementations as explicit lambdas without prematurely reducing them.

The process terminates for this round. Each ordinary β step or unfolding simulates at least one β step in the substituted typed term. A stop at aᵢ or bᵢ would expose p under substitution. Indeed its argument of type Xᵢ can itself be evaluated by the same procedure, carrying the newly pending eliminations. At that atomic type the only possible heads besides y,aⱼ,bⱼ are pᵢ, since g ends at Y and all Xⱼ are distinct. Each descent into a new argument via aⱼ or bⱼ also uses at least one substituted β step. Thus the path ends at a pⱼ. A direct stop at pᵢ likewise gives p. There are no other term variables at the top of a round and no reductions under binders are required. All these stops contradict the head g required by (2).

We therefore reach g[U] j u q. Under substitution U becomes T, j becomes convertible to the identity and u becomes convertible to r[Y] g, by (2) and comparison at Y. The closed T has no proper closed subtree. A compound U with a free Xᵢ would insert a proper closed T inside T, and Y stays free. Thus U is literally T or one of the Xᵢ.

The second option is impossible. Keep the selected event i abstract in j. Eliminate all later symbols in reverse order by their implementations using their recorded W,h with earlier symbols still formal. This is well typed because a later Xⱼ can be set to T independently of Xᵢ. Then specialize all earlier events and y as before. The result is exactly a J of the preceding assertion. Its fixed W,h predate i, and specializing the remaining symbols gives the identity. This argument permits earlier data and all further uses of y inside the returned function.

Consequently U is literally T. In particular u:T→Y even before substitution. Take u as the next F, with precisely the same accumulated assignments. This repeats for arbitrarily many rounds. No equality between successive unsubstituted functions has been assumed.

#### A semantic contradiction for the literal T calls

Use the graph interpretation of [C031](../research/claims/C031.md), with the following change of policy and step. This is an ordinary application of its model, not a claim that its published necessary condition alone excludes C.

* Give all Xᵢ the structural code of I, and give aᵢ,bᵢ,pᵢ bottom. Give y the fixed closed semantic value w of the following term with o interpreted by bottom.

      ΛA.λh:H A.h[I] (o[I→A])
        (λz:I.ΛB.λf:B→A.λd:A→B.f (o[B])) (o[P I])

  This definition does not depend on a policy. Each separate unfolding now preserves the raw value. Indeed aᵢ and pᵢ denote bottom, bᵢ[B] f d z denotes bottom and the outer f still applies to it. The saved h is used at the same code I. This is a second interpretation of the trace, independent of the syntactic substitution used to find its head.

* At code T allow precisely candidates containing w. At all other closed type codes allow every candidate. As always candidates contain bottom. First w passes T. In the displayed term the only instances are I, I→A, B and P I. The fixed I and P I differ from T, the arrow cannot match T, and a variable uses its assigned admissible candidate. Thus [Diagonal.typing](../formal/FrontierResearch/Diagonal/Typing.lean) applies with no problematic instance, with o passing O by bottom. In detail, forbid compound instances that can fill to T, use [the universal clause](../formal/FrontierResearch/Diagonal/Policy.lean) at the filled code and the instance interpretation, and use the environment agreement for variables. This establishes membership of w before using T itself as an instance.

* Now every instance is valid, so the closed r passes its type. The only additional compound instance that can fill to T is T itself by [Diagonal.unique](../formal/FrontierResearch/Diagonal/Carrier.lean), and its interpretation contains w by the previous paragraph. The equality of the interpretation of a closed type across assignments follows by structural induction, or by weakening. This two-stage argument avoids assuming the desired membership to justify itself.

* Assign Y the code I and the candidate of accessible trees from [Height.Tree](../formal/FrontierResearch/Height/Tree.lean). Interpret g by the [Diagonal.Test](../formal/FrontierResearch/Diagonal/Test.lean) probe modified to test only the private token key(T). At a code containing the token return grow(u w), otherwise bottom. This is a closed semantic value. In the finite observation proof for output, replace the conjunction testing the tag and j by the single tag test. Its witness is the token itself, and the same intersection with the finite witness for grow(u w) works. For fixed arguments the token set is either bottom or the closed grow value. The same abstractions therefore give a closed function ignoring j and q. On a closed type code the test succeeds exactly at T by [code separation](../formal/FrontierResearch/Diagonal/Code.lean). There the candidate for the abstract type contains w, so the passing u sends w to an accessible tree. The grow operation preserves accessibility and has that tree as a child. At other codes bottom passes. Thus g passes G(Y,T) under the new policy.

The initial value of F y is therefore accessible. In every round it equals grow of the next value, since the trace reaches g at the literal T, the argument u is the next F, and y denotes w. All raw arguments are closed semantic values even where no typing argument is needed. Each next value is a child, contradicting accessibility by induction on the initial tree. This uses a descent through possibly different values, not a claim that a single value equals its own growth.

### Checks and remaining question

The fixed-answer proof deliberately separates the outside f from b. Without the separation, a call may simply discard its child. Without the fresh L, (3) is possible by the projections in (1). Treating all invocations as one X would also lose the fixed W needed for (3). The semantic test permits the direct literal call in r and does not require syntactically recognizing an identity after erasure. The scoped Lean checks cover the programs and endpoints of (1), the conversion in (1) and the separate result-spine exclusion. The fixed-C exclusion is an ordinary argument for review. The two replay commands are `bash results/open-residual/height.sh` and `bash results/open-residual/observed.sh` from the repository root. The separate `PYTHONDONTWRITEBYTECODE=1 python3.12 scripts/check.py` run passed 35 infrastructure tests on Python 3.12.5. The full build and audit remain with the lead.

The next question was whether another constructor at this T could transport an arbitrary open child without forcing a fixed W to retract every L. The following continuation addresses that question.

## All constructors at Observed.T

13 December 2026, #55 continuation. The scope now includes every closed c:P T→T for the T in (1). The route is to evaluate each demand for the constructor in its own open type context, prove that a fresh identity test cannot use the literal T from such a context, and exclude an infinite sequence of remaining calls by changing only the constructor's structural type codes. The earlier proof for a fixed C does not supply the first two steps.

**Ordinary theorem, pending independent review.** For the following closed types, no two closed System F terms c,r with the displayed types satisfy (4) on independent open Y,g,p. All applications at well-scoped types are allowed.

    Q A = ∀B.(B→A)→(A→B)→A
    P X = ∀B.B→X
    H A = ∀X.(X→A)→(X→Q A)→P X→A
    T   = ∀A.H A→A
    G(Y) = ∀X.(X→T)→(X→Y)→P X→Y

    c : P T→T
    r : ∀Y.G(Y)→T→Y
    r[Y] g (c p) =βη g[T] id (r[Y] g) p                              (4)

No normal form or syntactic template is required of c. The semantic argument below concerns this particular T. The head argument uses the exact fields of H, Q and P. In particular there is **no direct B input in Q**. The open law and the typing rules are those of [Mendler's rule](../sources/mendler.md) and [SystemF.lean](../formal/FrontierResearch/SystemF.lean).

### Why two readings help

The first reading runs the actual programs. In the second reading, change every literal subtree T to O = ∀Z.Z inside the **type operands of applications in c only**. Keep r unchanged. Call the resulting raw program c°. It need not typecheck. We will show two things.

1. If (4) holds, repeated head inspection in the first reading gives an infinite sequence in the second. Each step of this sequence calls g at T. The other arguments may change.
2. In one interpretation the second program cannot start such a sequence. Only the type operand of g needs to be tested.

For the first point the obstacle is a call g at a T supplied by c. To rule it out, follow the child x in the first argument of g and test the putative identity at a type L chosen *after* the call. Inside the relevant use of c the child must be presented to an arbitrary handler at L. The only channel for the handler's answer will have an older type W. We prove that this would make every L a retract of W.

### Equality and type operands

Use the precaution from [the reader proof on #62](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/6a2ee43508b8efb9034c9812212174e270dfe8fb/notes/finite-specialisation.md#which-equality-is-needed). Raw conversion can pass through untyped terms. For comparisons in the first reading erase annotations on lambda binders, encode type abstraction as a lambda and type application as application to a type code. A type variable codes itself. An arrow codes as a fresh rigid binary head on its two codes. A universal codes as a different rigid head on the lambda for its body. Rename to avoid capture. Both substitutions commute by induction, and both β and both η rules imply untyped βη equality. Use that equality, written ≃, throughout first-reading comparisons. Church-Rosser gives the same head, same spine length and equal corresponding arguments at neutral heads. Type codes are injective up to bound names, by peeling the rigid heads and applying the binder lambdas to fresh variables. At a given typed head the type fixes the sort of each next elimination. Strong normalization is used for β on typed first readings only. Their codes have β normal forms, since encoding a typed β normal form introduces no β redex. No reflection to typed conversion is needed. In particular this also justifies the neutral comparisons in the preceding fixed-C argument.

By inspection T has no proper subtree closed when detached. Two facts follow.

* Substitution of a type into a different compound type cannot create a new occurrence of T spanning the substitution site. Such a copy would contain the inserted type as a proper subtree. Variables free in the inserted type could not be captured by the supposed copy's binders, so this subtree would be closed on its own.
* Consequently replacing literal T subtrees by O commutes with capture-free substitution if both template and inserted type undergo the replacement. Existing closed copies are unchanged by substitution, and newly introduced copies can only lie inside the inserted type. O itself cannot create a T by insertion for the same reason.

Use this operation locally only for the constructor. When passing a type between contexts, a fresh name receives the two readings already assigned to the incoming type. In particular a T from r passed into c as a variable is still T in the second reading. A T from c passed back to r as a variable becomes O. No rule asks the programs themselves to distinguish types.

### A typed procedure for following the head

Use one recursor context, called blue, and a separate constructor context, called red, for every demanded use of y:T. These colors only record where names are in scope. In blue start with Y,g:G(Y),y:T. In both readings y stands for the constructor on p, using c in the first and c° in the second. Each red context has p:P T and its own fresh A and h:H A. We never reduce under an abstraction. In either context do ordinary head β reduction until reaching a variable with its stack of eliminations. All evaluations are requested at a **local atomic type**. The rows below give the additional instructions for handling free names.

A new name for an incoming type is a fresh type variable locally. Its definition in the sending context is fixed when created. All definitions use earlier names only. A new term name likewise records an expression in its sending context. These names stand for those expressions in the readings. They act as typed variables during local reduction. In particular a name for a received term need not denote a value or a variable in either reading.

**Starting a constructor computation.** At a blue head y[W] h₀, save any remaining eliminations. Open a new red context in which A names W and h names h₀. Evaluate c p[A] h at red A, obtaining a blue expression of type W by the return rules below. Resume with the saved eliminations. The two displayed arguments are mandatory, since neither T nor H W→W is a local atom.

**Returning from a red handler call.** At red h[U] u v q, the local result is A. Return the following blue term of type W to the requester.

    h₀[Xᵢ] uᵢ vᵢ qᵢ

Here Xᵢ is a new blue type variable naming the red U. Record u,v,q in this red context under fresh blue names

    uᵢ:Xᵢ→W       vᵢ:Xᵢ→Q W       qᵢ:P Xᵢ .

Use a fresh index on every such return, even if the same U appeared earlier. The ambient argument h₀ and the type W are those of this very red context.

**Using the three fields.** All three instructions go back to the red context of i. The indicated prefix of each blue head is compulsory by typing at a local atom.

| Blue prefix | Red expression to evaluate or return |
| --- | --- |
| uᵢ z | Evaluate u z̄ at A and resume in blue at W. |
| vᵢ z[D] f d | Evaluate v z̄[B] f̄ d̄ at A and resume in blue at W. |
| qᵢ[D] b | Return q[B] b̄ of red type U to the requester of the blue result Xᵢ. |

In the first two rows z̄:U is a fresh red name for the blue z:Xᵢ. In each of the last two rows B is a **new red atom in this context** naming D. In the middle row give that B the pair f̄:B→A, d̄:A→B naming f:D→W, d:W→D. In the last row give it only b̄:B naming b:D. A repeated D still gets a new B. In the first two rows keep all further blue eliminations. In the last row there are none since Xᵢ is atomic.

**Other returns and delayed arguments.**

* At red f̄ s of type A return the blue expression f s' of type W, with s':D a fresh blue name for the red s:B. At red d̄ t of type B return d t' of type D, with t':W naming the red t:A. At red b̄ of type B return its recorded blue b:D.
* When s' or t' is demanded as a blue head, request its recorded red argument at B or A respectively. The returned blue term has exactly the type of the name. Resume with the old blue eliminations.
* When z̄ is demanded as a red head, request its recorded blue z at Xᵢ. The qᵢ row above can return a term of red type U in exactly this context. Resume with the old red eliminations. The fresh test variable introduced later has one further return rule.
* At any actual neutral head without a return rule stop. Its eliminations and every suspended elimination stay in order around that head. For example a red head p cannot become a blue g. A request for Xᵢ cannot stop at g, whose only atomic result is Y.

The result of an auxiliary request is passed back as an expression, with no evaluation inside its arguments. In particular no choice is forced at Q or P before the appropriate prefix is actually used. Red computations at A or B have precisely the listed interfaces. Fresh type names are never identified locally even if their two readings later coincide. Ordinary bound variables are consumed by head β before the body of a binder can be inspected.

### Simulation and termination

Expand recorded names in order of dependency. In the first reading a type is its ordinary expansion. In the second, read a red type operand by replacing literal T with O before expanding its free names by their second readings. Blue type operands just expand their names. The second reading ignores binder annotations, which the graph model discards. Equivalently work modulo identical term and type operations with different term-lambda annotations. Such terms have equal raw values by induction. The two substitution facts above imply commutation with type β in each local context. For term β use capture-free substitution in the ordinary syntax. All stored names are free, their definitions have no reference to later bound variables, and duplication or erasure of a name duplicates or erases the same definition. Each interface instruction reads as the same application on both sides of the instruction, in each reading independently. In the y instruction the new red A expands to the incoming blue W, and the new h to h₀. In the h instruction the fresh Xᵢ reads as the outgoing red type, with the original u,v,q as its arguments. In particular no βη derivation of (4) is being replayed on changed type arguments.

Here is an explicit termination measure to account for administrative steps. Use a third expansion, typed as in the first reading, with the following η expansions and identity redexes for counting only. Write I(S) for the identity at S. Expand y as

    ΛW.λh₀:H W.c p[W] (relay(W,h₀))

and expand the recorded red h by this same relay. It acts as follows, with each binder typed as in H W.

    relay(W,h₀)[U] u v q =
      h₀[U] (λz:U.u (I(U) z))
            (λz:U.ΛD.λf:D→W.λd:W→D.
                v (I(U) z)[D] (λs:D.f (I(D) s)) (λt:W.d (I(W) t)))
            (ΛD.λb:D.q[D] (I(D) b)) .

Use the three displayed arguments as expansions of uᵢ,vᵢ,qᵢ, with the actual earlier arguments substituted. Use the two displayed lambdas for f̄,d̄. Use the displayed identity applications for z̄,b̄,s',t'. This expansion is βη equal to the ordinary expansion in the first reading. Use the maximum β reduction length of the whole typed expansion including the suspended eliminations. Every y or h instruction consumes its relay or outer binders. A field instruction consumes its lambda or type binders. A return via f̄ or d̄ consumes its lambda. Demanding a stored argument consumes its identity redex. Changing contexts or reattaching a stack just reads the reduct in its recorded context. In particular qᵢ[D] b reduces to the recorded q[D] (I(D) b), with b̄ accounting for the identity. The ordinary head β steps also decrease this measure. The sole extra alias returns below go strictly backwards in a finite list of already fixed names. Thus a round, including every nested request, terminates by strong normalization. This argument imposes no bound on the number of rounds.

### Which instance reaches the step?

At the start of a round we have a blue E:Y whose first reading is ≃ r[Y] g (c p). Initially take (r[Y] g) y. Evaluate E. By (4) the first reading must expose g[T] id (r[Y] g) p up to ≃. The only neutral head giving g is the blue g itself. It has to occur at the top level. All subsidiary blue requests are for some Xᵢ, and g ends only at Y. The other possible returns to a blue expression are processed with the saved stack as specified above. Thus the blue expression at the stop is

    g[S] j u q .

The first reading of S is T, that of j is ≃ id, and that of u is ≃ r[Y] g. Indeed the neutral first reading of g[S] j u q must agree argument by argument with the right side of (4). The argument j has blue type S→T before taking either reading.

If S is compound it must be literal T in blue, by the absence of a proper closed subtree. If it is an atom it must be an Xᵢ. Follow its recorded red U. For the same reason either U is literal T or U is a red atom A or B. In the latter case continue with the earlier blue type named by that atom. All names on this path predate the present stop. The path ends at a literal T, since Y remains free. A blue endpoint gives T also in the second reading. We now rule out a red endpoint.

### An arbitrary constructor cannot give the identity at a red endpoint

Assume the path ends in a red context with answer A naming W. Introduce fresh x:S, L and k:H L in blue. Test

    j x[L] k ≃ x[L] k

in the first reading. In particular the final W on the path, in the first reading, does not contain L. The same holds for every type on the previously fixed path.

When a request for an Xᵢ on that path reaches its fresh input x, return a fresh local representative of x of the recorded red type U. If U is A or B, the representative at that atom in turn returns the representative at the earlier blue X on the path. These are additional rules only for this test. Each representative expands to the same fresh variable of actual type T. The steps merely follow the strictly earlier names already recorded, alternating red and blue until the terminal red type T. They cannot send x to any later context. A term containing a representative can of course be copied and passed through arbitrarily many later requests. Its name and definition do not change. All ordinary requests still use their original sending and receiving contexts.

The target has neutral head x. At an atomic representative the only way to continue is the corresponding request just described. In particular none of the atomic representatives can be the final head at L. The blue representative has atomic type X distinct from L. A red atomic representative returns to the earlier blue name, since its local type determines the unique requester. Hence the actual x head comes from the red representative of literal type T, in the previously fixed context. The procedure may reach it inside a subrequest with pending eliminations. Nevertheless the **local** requested result there is atomic, so it requires at least two eliminations of x, a type and a handler. Exactly two are available in the entire first reading. No other pending eliminations are possible, and the head must be

    x[B] K

where B reads as L and K:H B reads as ≃ k. A compound cannot read as a variable, and the old A does not read as L. Thus B is one of the fresh red atoms for a Q or P request. This is the point where the two possible ways of supplying B matter.

Inspect K[Z] m n t in that same red context with new independent Z, m:Z→B, n:Z→Q B and t:P Z. Its first reading must have head k on these very arguments. Run the red procedure at B, **stopping at the outermost return for B**. Its only new ordinary variables have heads m,n,t, which cannot become k. The old p and literal x are neutral with the wrong heads. Red h and every f̄ end at A. Other red atoms are distinct from B. A demanded z̄ returns from a blue request at Xᵢ, which cannot stop at k because its result L differs from Xᵢ. The atomic representatives of x have first type T, different from this B. Thus the only possible outermost returns at B are those attached to its own creation. The saved parameters of that creation predate Z,m,n,t, even if further requests are made during this inspection.

* At P the return is b̄:B. Its expansion is independent of the four new inputs. It cannot be ≃ k[Z] m n t. For example change m to a distinct fresh variable and compare arguments at k.
* At Q the return is d̄ a with a:A. In the first reading write D:W→L for the expansion of d̄, using W here for the first reading of the fixed answer. Therefore

      D a ≃ k[Z] m n t .

  D is independent of Z,m,n,t. Nothing restricts the internal computation of a. In particular it can mention the new inputs many times or use nested calls through either interface.

For the last equation choose k to be ΛZ.λm:Z→L.λn:Z→Q L.λt:P Z.m (t[I] id), with I = ∀Z.Z→Z. Set Z=I, t constant at id:I, n constant at a Q L returning o[L] for a fresh o:O, and m constant at a new l:L. Substitute throughout, including in D. The right side becomes l. The left side has form D (E l) with E:L→W obtained by abstracting l in the first reading of a after these substitutions. D still does not use l. The order matters. All parameters of D were fixed before m, and W was fixed even before L. Although D and E may use L, x, g, p or o, their types allow the following substitution.

Set L = W→W and take a fresh s:W→W. For z = λw:W.s ((D w) w) we obtain

    z (E z) ≃ s (z (E z)) .

This is impossible by finite βη normal forms of the codes. The fresh head s contributes one extra free occurrence, and contracting η deletes no free occurrence. Thus neither return can give K. This excludes every red endpoint, without assuming either supplied function examines its input or makes a single call.

### Iterating the surviving calls

We have proved that the instance S reads as T also in the second reading. There is one typing detail for the next round. If S is a blue atom whose path ends at a blue literal T, u has local type S→Y, so one cannot just apply it to y:T. Use a fresh name along this path to supply the argument.

If S=T literally, the next E is u y. Otherwise introduce a fresh representative yₛ:S with both readings those of y. When requested at Xᵢ it returns a red representative at the corresponding atomic U. When requested at that red A or B the representative returns the blue representative at the next earlier name, or y itself at the terminal blue T. These are the same alias instructions as for x, ending on the other side. They always shorten the recorded path. Use u yₛ as the next E.

All such representatives for y remain available in later rounds. The separate diagnostic calls with fresh x,L,k are discarded after inspecting j. They never supply a new neutral head. At an earlier red B the extra return of an old representative is possible only if B reads as T. It is therefore impossible at the B reading as fresh L in the handler test. This checks the induction with the extra names. The maximum-length argument still applies within a round by expanding each of these representatives to the same measuring expansion as y. For the next round the first reading of u is ≃ r[Y] g even before application. This proves the invariant for every finite round. No inspection of the previous j changes the expression being continued.

### The second reading cannot run forever

Use the graph model with structural type codes from [C031](../research/claims/C031.md). The details of this part are proved in [Shadow.lean](../formal/FrontierResearch/OpenResidual/Shadow.lean). Write w for the raw value of c° applied to bottom. It is defined before any candidate policy. Every candidate contains bottom. At the code of T require additionally that the candidate contain w. Allow every candidate at every other closed code.

1. **Constructor.** Apply the typing induction to the typing derivation of c but evaluate its altered syntax. At a type application with original operand V use the original candidate interpreting V and the code of its altered operand. A variable takes its assigned admissible candidate. A compound altered operand cannot fill to T. Otherwise it would already literally equal T by the closed-subtree test. This cannot happen since every existing T was changed to O and no new T can be created. Thus every required candidate is admitted. The ordinary substitution lemma on predicates still uses the original V. Bottom passes P T, so w passes T. This argument does not require a typing derivation for c°.
2. **Recursor.** In r a compound filling to T must itself be T. Its interpretation contains w by step 1, independently of the local assignment since T is closed. Thus ordinary typing applies with no restriction on r.
3. **Step.** At the code of O give Y the candidate of accessible trees. Interpret p by bottom. For g take the [diagonal probe](../formal/FrontierResearch/Diagonal/Test.lean), replacing its j input by the fixed greatest value internally. It returns bottom off T. At T it returns grow(v w) on the recursive input v, ignoring both the actual first map and the payload. This is an admissible step because the candidate for the step's hidden type contains w whenever the test fires. Then v w is accessible and grow adds one root. Hence the second reading of the initial E gives an accessible tree.
4. **Descent.** Take aₙ to be the raw value of the second reading of E at round n in this one environment. The head simulation gives the actual value of g[T] j u q there. Thus aₙ = grow(aₙ₊₁), since the next argument to u denotes w, also along an alias path. Each next tree is a child of the previous tree. This contradicts accessibility.

This proves the stated exclusion, subject to review of the ordinary head simulation. The semantic result noTrace is conditional on the sequence. It is not a machine proof that the open equation supplies that sequence.

### Adversarial checks on the procedure

* **A genuine blue alias.** Consider a constructor with body h[A] id (λz:A.ΛB.λf:B→A.λd:A→B.z) (ΛB.λb:B.p[B] b[A] h). This is typed, and at y[T] h₀ the Xᵢ path is Xᵢ, A, T. The second reading still sees T. Treating all Xᵢ as changed T would be wrong. At such a call the first field is the identity on the red A. Evaluating uᵢ yₛ at this field returns the red representative at A, hence the original blue y.
* **The same type twice.** A blue computation can request qᵢ[L] b and vᵢ z[L] f d. Identifying their red B names would give one atomic type both interfaces. They are separate even if the first payload later becomes z. A stored term from qᵢ can then use its old b̄, but the old B cannot be substituted for the new B in the local red typing. Any use between them must be mediated by the listed returns.
* **Non-strict fields.** A constructor can supply λz:T.ΛB.λf:B→A.λd:A→B.a for an older a:A, or return f (d a). Neither use forces z. The instructions store arguments without inspecting them. An assertion that every such call immediately exposes its child is false.
* **Failure without freshness.** At the fixed answer in (1), the maps F and π really do give a retraction. The contradiction requires a W defined before L, not merely the occurrence of two opposite maps. A hypothetical additional field X→T would return the child directly without running the red atomic test. Such a field is absent from H.

### Verification and limits

On the #55 branch following d80483a, run `bash results/open-residual/shadow.sh` at the repository root. This scoped Lean 4.33.1 source replay uses one thread, a 1100 MB limit and no Lake outputs. It passed. The first attempt exposed a name collision with the old H,Q and an elaboration failure at a congruence. The repair qualifies Observed.H and Observed.Q and rewrites the two arrow arguments explicitly. The successful replay reported an unused cancelLift simp argument in the imported Scott/Case.lean. No shared source was edited.

The reported dependencies were propext for shape, propext and Quot.sound for atCarrier, and propext, Classical.choice and Quot.sound for passesData, accessible and noTrace. The separate `PYTHONDONTWRITEBYTECODE=1 python3.12 scripts/check.py` run passed all 35 infrastructure tests on Python 3.12.5. Full module integration, full verification and independent review remain with the lead.

The ordinary argument uses the exact open first map and the recursive call in different ways. The first excludes a T supplied by the constructor, and the second sustains descent at every remaining call. This is consistent with the positive law (1), whose first map supplies only one chosen answer. The result leaves other carriers and the general problem open. The next review target is the two-context simulation, especially returns through type aliases in later rounds and the fresh test of the handler at B.
