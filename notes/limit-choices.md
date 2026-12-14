# A single failure after countably many relaxations

14 December 2026 · 17-ARBITRARY · A113 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7697988791) · Formal base b643bf5a4f7deb0049431937514ec3c8adc2cafa

## Route before implementation

Take Fₖ of [C108](predicate-choices.md) and the **full** Mendler equation at an arbitrary T. What additional constraint does the first map impose? In the structural graph semantics let J denote the interpretation of T, always comparing on closed graphs only. A strict relaxation L contains J and at least one graph outside it. Can the constructor accept different relaxations at different tests of T? A simpler question with the same proposed obstruction is whether the constructor can map the intersection of the Fₖ(Lᵢ) into J for any countable sequence of strict relaxations Lᵢ. This varies the first map while leaving all labels, menus and other inputs fixed.

Take one fresh label b permitting precisely the candidates {⊥,mᵢ} where mᵢ is a structural code, different for each i ≥ 0. Keep every narrow label unrestricted. Pick zᵢ in Lᵢ outside J. Use one graph

    h(x)[A]s = s[b] j(x) ⊥ ⊥
    j(x)⊥ = ⊥,     j(x)m₀ = x,     j(x)mᵢ₊₁ = zᵢ.

Obtain a fixed point w of x ↦ C(h(x)) by taking the union of the chain from bottom. Every finite approximation passes J, using m₀. But if w passes, the recording step of [C099](arbitrary-carrier.md) supplies a candidate Q contained in J and missing w for which h(w) passes Fₖ(Q). The call in h should force w or one of the zᵢ into Q. Conversely h(w) passes Fₖ(Lᵢ) using mᵢ₊₁. Try to deduce the existence of one final spine test failing despite all these relaxations. A mere open inverse need not give the omission used here.

Check the boundary on the real iteration rule and the raw least predicate. At every carrier with a genuine iterator, does a passing w force a candidate including an actual outsider? Test the standard Mendler constructor by choosing outsiders that fail only at separate answer labels. Compare the two recovery and iteration packages at their original reader bodies, where there is no choice between these branches inside a single input.

### Proposed application

Consider T = ∀A.(Fₖ(D × A)→A)→A with an auxiliary closed type D and any typed projection d:T→D. Test constructors

    C(p)[A]g = g (Fₖ(λx.⟨d x, x[A]g⟩) p).

For a fixed outer label a, an outsider z which passes at that label and for which d z passes D mimics an element of T throughout the argument of g. Two such outsiders failing only at distinct labels suffice. To produce them, use the policy of C108 at disjoint labels and the localized graph z(u)[a]g = g(hₘ(u)) which is bottom away from a. At an unrestricted a this should pass exactly for the full k-choice problem, independently of D, by the recording and terminal tests. If d reflected this local failure even on all those inputs, D would itself have to have the full complexity. Check actual type substitution in the product and the effect of the extra label on the C108 matrix. Investigate whether the projection principle extends to an arbitrary typed C. A finite type may have equally complicated proper subtypes, so a bound on D by itself gives no complete descent.

### Generalization before implementation

The projection test need not assume a Church fold. For each legal type label i let Jᵢ be the test of T with the **first universal on the result path** restricted to i. All preceding arrow arguments and all subsequent choices stay arbitrary. Thus J is the intersection of Jᵢ. Allow one auxiliary check Kᵢ(x) per i with J ⊆ Kᵢ. Suppose C carries Fₖ(Jᵢ ∩ Kᵢ) into Jᵢ for each i. The countable relaxation result then forces J = Jᵢ ∩ Kᵢ at some i.

Give every label i at least one distinct copy j with the very same permitted predicates. If the last equality holds, J(x) is the conjunction of two Kᵢ tests alone. In the first, replace the first universal response at i by bottom. In the second, return the original response at i on label j and bottom everywhere else. Leave all term arguments untouched. These are graph operations. Both results automatically pass Jᵢ and together their J tests are exactly J(x). This works even if T begins with arrows. A first-order menu containing these copies and the choices for C108 would force some Kᵢ outside Σ[k]. Aim for a stronger result allowing arbitrary finite sets of labels per check, by allocating infinitely many copies. Countably many tests can be indexed by syntax or natural numbers. No uniform computability is needed for the list of relaxations.

### A parameter in the same trial

An independent proposal adds one free branch u before all the zᵢ. The resulting w(u) is in the closure of J under increasing countable unions and J(w(u)) iff J(u). A finite token demand on w(u) is witnessed at a finite stage. Thus the entire operation is represented by one graph, making a low-complexity exception to the proposed cover of tests insufficient. A uniformly Σ[k] family indexed by arbitrary graph parameters can be folded into a single Kᵢ with a universal graph quantifier. This keeps it Σ[k] by C108. No continuum-sized menu is needed in this case.

## Result

Fix k ≥ 2 and Fₖ of [C108](predicate-choices.md), so F₂ = H. Use the full law with term-closed, typed C and R at any closed finite T. At independent open Y,g,p the right side is

    R[Y] g (C p) =βη g[T] id (R[Y] g) p.

Work in the unmarked structural graph semantics of [C100](carrier-amplification.md). All membership comparisons are on G, the closed graphs. The symbol C also denotes the actual graph of the constructor. Let W allow all candidates at every label that is not rigid and wider than both programs. Require also freedom at other(T) of [C099](arbitrary-carrier.md), either O or I. At one legal b use the marker menu of the plan. Such policies exist. In particular the explicit policy below has these properties.

Let J be the interpretation of T. A candidate is a predicate containing bottom. At a candidate L write Fₖ(L) for the interpretation of the body with its free parameter assigned L. The L used below need **no permission** at any label.

**Theorem.** For any sequence Lᵢ of candidates, each containing some closed graph outside J, there is one closed p in every Fₖ(Lᵢ) such that Cp is outside J but is the increasing union of a sequence in J. Moreover there is one graph function f such that for every u ∈ G

    f u ∈ ⋂ᵢ Fₖ(Lᵢ),
    C(f u) is an increasing union of members of J,
    J(C(f u)) ⇔ J(u).

The two witnesses need not be the same. The first statement does not need J ⊆ Lᵢ either. If one insists on deriving it from the second, take any u outside J. Such u exists by the premise at i = 0. All unions here are unions of sets of tokens. They are closed under entailment. They need not be denotable by System F terms.

### Proof checked in Lean

[Branches](../formal/FrontierResearch/LimitChoices/Branches.lean) uses as mᵢ the code of the selector with i arguments, allowing zero. Given a sequence y of closed graphs, put

    j(y)(t) = ⋃ { yᵢ | t contains the key of mᵢ }
    trial(y)[A]s = s[b] j(y) ⊥ ⊥.

The union defines the action on arbitrary graph inputs and each requested token has a single supporting key. On bottom it is empty. A canonical marker selects its own entry exactly. Then

    trial(y) ∈ Fₖ(L)   ⇔   ∃i. yᵢ ∈ L.

A supporting branch permits the displayed handler call. In the other direction take the answer at O excluding the single record of these four arguments. A recording handler returning that record would have received exactly those arguments by injectivity. It would allow selection of a branch passing L. Without such a branch the handler passes and the trial fails. This proof uses the bottom payload at every depth and applies also at a type in place of the candidate L.

Choose zᵢ ∈ Lᵢ outside J. First put y = (x,z₀,z₁,…) and form

    B(x) = C(trial(y)),    x₀ = ⊥,    xₙ₊₁ = B(xₙ),    w = ⋃ₙ xₙ.

[Chain](../formal/FrontierResearch/LimitChoices/Chain.lean) checks positive finite dependence on x and applies [Height.chain](../formal/FrontierResearch/Height/Chain.lean). The sequence increases. Each xₙ passes J by the first branch and constructor typing. Every token in B(w) comes from some B(xₙ) and conversely. Thus B(w) = w. If w passed J, [recCut](../formal/FrontierResearch/ArbitraryCarrier/Cut.lean) would supply Q at T with Q ⊆ J omitting w and admitting trial(w,z₀,…) at Fₖ(Q). No branch can belong to Q. This proves [failure](../formal/FrontierResearch/LimitChoices/Exclusion.lean). Every Lᵢ has a branch, as required in [Relaxation](../formal/FrontierResearch/LimitChoices/Relaxation.lean).

Now insert u as branch one and move the outsiders down one place. The same argument forces u ∈ Q ⊆ J whenever w(u) ∈ J. If u ∈ J, that branch and constructor typing give w(u) ∈ J directly. Each finite approximation has positive finite dependence on u by induction. At the union choose a stage witnessing each output token. This verifies the graph of the function taking u to the final trial, in [Parameter](../formal/FrontierResearch/LimitChoices/Parameter.lean). The proof uses the open equation on graph inputs that need not pass their source type.

### Consequence for arbitrary representations

For S a set of type labels let V(S,x) test T at x with the **first universal on its result path** restricted to S. Preceding arrow arguments still range over the full interpretations of their domains. The universal tests all W-permitted predicates at the selected labels. Every subsequent test is unchanged. A closed finite type always meets such a universal. In particular V(all,x) is J(x), and V(∅,x) is true.

Use the following [explicit W](../formal/FrontierResearch/LimitChoices/Copies.lean). Choose d at least one and at least both program operand widths. Put the marker menu at the selector with d+1 arguments and use the C108 table menus at selectors with d+r+2 arguments for r ≥ 0. Give **each** label t countably many copies cⱼ(t), with the same menu as t. This includes copies of copies.

The labels cⱼ(t) are rigid, of width d+1 and distinct from all selectors. Write ℓ₀ = A and ℓₙ₊₁ = A→ℓₙ. Encode t by a simple arrow tree over A. Encode variable i as ℓ₀→ℓᵢ, an arrow s→t as ℓ₁→tree(s)→tree(t), and a universal over t as ℓ₂→tree(t). Then

    cⱼ(t) = ∀A.(ℓⱼ→tree(t))→ℓ_d.

The code has no proper closed subtree. It is injective in j,t. Only copies and the indicated selectors acquire restrictions. In Lean, Origin closes each designated selector under taking copies. It is a first-order relation on finite syntax in the C108 language with a finite numerical encoding, as can also be seen by checking a finite chain of copies. Decoding strictly shortens a copied tree. All other menus are unrestricted. The extra marker menu is first-order relative to the candidate. Its union is bottom and the selector codes, its intersection is bottom. Thus the C108 first-order calculation still applies for its universal matrix.

Suppose S misses one entire collection cⱼ(t) for legal t. This includes every finite S. For closed x relocate the responses at the first universal to these copies, returning bottom at all other labels and leaving earlier term arguments in place. This is one graph operation Hⱼ by dispatch on structural keys and abstraction. [Move](../formal/FrontierResearch/LimitChoices/Move.lean) checks

    V(S,Hⱼ x)    and    J(Hⱼ x) ⇔ J(x).

The check at a copy reads the old output at exactly the old candidates. No other test constrains a bottom output. This one relocation replaces the two proposed at the outset.

### The cost of separate checks

Write P ≤ Q if a closed graph h makes P(x) equivalent to Q(h x) on G. Take any sequence of sets Sᵢ as above. Take any auxiliary predicates Kᵢ containing J, and write Lᵢ(x) = V(Sᵢ,x) ∧ Kᵢ(x). Take any output tests Bᵢ and any one residual test E. Assume

1. For each i and each closed p, passage at Fₖ(Lᵢ) implies Bᵢ(C p).
2. At any increasing union x of members of J that passes all Bᵢ, membership J(x) is equivalent to E(x).

**Then J ≤ Kᵢ for some i, or J ≤ E.** If Lᵢ ⊆ J, the relocation reduces J to Kᵢ since the relocated input passes V(Sᵢ) automatically. Otherwise use f from the theorem. All C(f u) pass every Bᵢ, are increasing unions and preserve the membership question on u. This proves the second alternative. Neither a computable enumeration nor a uniform formula for the different i is required. [Cost](../formal/FrontierResearch/LimitChoices/Cost.lean) proves this disjunction, and [Controls](../formal/FrontierResearch/LimitChoices/Controls.lean) uses the checked C108 diagonal. For any table matrix M, at least one of the Kᵢ and E has complement **not reducible** to its k-choice demand.

With the [ordinary first-order argument of C108](predicate-choices.md#from-the-diagonal-to-a-syntax-bound) this excludes a family in which **each** Kᵢ and E is Σ[k] with graph parameters only. A family Kᵢ(a,x) with a varying over graphs can be combined into Kᵢ(x) by ∀a, still Σ[k] for a uniform definition at each i. This works for continuum many checks in each group. An arbitrary answer *predicate* parameter would be different. The formula for the universal closure could acquire another block.

For example if the tests Bᵢ cover all tests of T, one can set E identically true. One can also omit all individual tests whose acceptance is closed under increasing countable unions, since these pass every x needed by condition 2. No claim is made that all terminal tests are so closed.

### An application to constructors with a separate projection

This part is ordinary mathematics. Write D × A for ∀Z.(D→A→Z)→Z with its usual pairing term. Let D be any closed type and let d₀ be **any** closed typed map T→D at

    T = ∀A.(Fₖ(D × A)→A)→A.
    C(p)[A]g = g (Fₖ(λx.⟨d₀ x, x[A]g⟩) p).

Here Fₖ(f) sends p to ΛB.λs.p[B] (ΛX.λj r q.s[X] (λv.f(j v)) r q). This is typable by direct abstraction and application. B and X are fresh, and the Bₖ₋₂ input q is unchanged. The source T in C is closed and the product is formed in the answer context. The definition also works with extra arguments to the outer fold before g, for instance a fixed seed handler as in C104, provided the same arguments are used to evaluate the child.

Choose d large enough for all terms including d₀. Index by the legal labels i of the outer answer, a countable set, and take Sᵢ = {i}. Let Bᵢ be V(Sᵢ) on the output and Kᵢ(x) the test of D on d₀ x. Typing gives J ⊆ Kᵢ. Fix an outer test at i with candidate A and legal g. For each x in Lᵢ both d₀ x and x[i]g pass the required predicates. Their Church pair passes the product by applying any legal continuation to these values. Thus the graph f of the displayed child map sends Lᵢ to the product interpretation at this test. At any inner answer B, for each legal hidden candidate X, postcomposition by f takes legal first maps X→Lᵢ to legal first maps into that product. The other two inputs pass unchanged. By the definition of the arrow test Fₖ(f) sends every input at Fₖ(Lᵢ) to one accepted by g. Only the prescribed answer and hidden labels are used in evaluating the adapted handler. This proves condition 1 even though Lᵢ need not itself be permitted at a label. Condition 2 uses the constant true residual.

Consequently a full recursor for this C would require **a reduction of J to the interpretation of D**, by composing the reduction to a Kᵢ with d₀. In particular D must have a path of k alternating universal binders starting positively, by C108 with the copied menus. This applies at one fixed body to arbitrary choices of the stored projection into a lower-complexity D. The full type T may already meet the k-binder test by its Fₖ subexpression. For an inhabited example take D = I with the constant identity map. No surjectivity of d₀ is needed.

Neither the special shape nor the auxiliary upper bound follows for an arbitrary constructor. In particular the argument admits an auxiliary test Kᵢ = J, which makes Lᵢ = J. Whether a smaller interface can always be forced is the issue.

### Controls and limits

[Iteration](../formal/FrontierResearch/LimitChoices/Iteration.lean) takes

    M = ∀A.(∀X.(X→A)→H(X)→A)→A
    wrap(p)[A]s = s[M] (λx.x[A]s)p
    iter[A]s x  = x[A]s.

The open iteration equation holds. At any permitted answer and legal s, it suffices for p to pass H(L) for any L permitted at M whose members all pass this particular answer test. Thus taking L₀ to skip all tests at O and L₁ to skip all tests at I suffices for the intersection of the two input predicates to imply wrap(p) passes M. Both are strict relaxations. An outsider for either returns a fixed nonbottom value on that label and bottom elsewhere. The bottom-only answer and bottom handler reject it. Take d large enough for the width of M and both programs. All these permissions hold. The countable theorem, repeating the two tests, now excludes every typed full recursor at wrap. In the more general setting, [escapes](../formal/FrontierResearch/LimitChoices/Exclusion.lean) shows that if the cyclic output passes under iteration, the actual omission witness must accept some listed zᵢ. Under the outsider hypothesis this explains precisely how the iterator can pass.

For Joint and Binary the [original readers](../formal/FrontierResearch/LimitChoices/Readers.lean) preserve intersections. If the common closed members of Lᵢ all pass the carrier, a reader passing at every Lᵢ has every legal reply in that carrier. In the Boolean case this uses independence of the closed Bool type from the output assignment. Thus the real constructors carry the intersection into the carrier, even for proper relaxations formed by adjoining distinct outsiders. Two distinct outsiders exist by pulsing at O and I as above, since each actual type also has the form ∀A.U(A)→A. These facts are consistent with their recovery and iteration laws. Applying the countable theorem indiscriminately to the original reader bodies would be false. In the copied policy [both packages](../formal/FrontierResearch/LimitChoices/Controls.lean) still meet the two-choice demand of C108.

A further check in ordinary mathematics limits the size of the family one can hope to treat in this way. Take the raw least J of C107 for Fₖ in the copied policy with the universal matrix. Then

    Fₖ(J) = ⋂ { Fₖ(J ∪ {u}) | u ∈ G outside J }.

Inclusion to the right is positivity. If a closed p were in the right side and outside the left, then u outside J would be equivalent to passage of p at Fₖ(J ∪ {u}). The latter is Π[k] with graph parameters only. Indeed J is Π[k] by C108, adjoining u keeps that upper bound, and the positive supersets argument of C108 applies. This would imply J is Σ[k], contradicting its matching lower bound. The raw least predicate thus rules out extending the countable assertion to every family of strict relaxations on the same policy using the abstract laws alone. This says nothing about changing the policy along with the family.

**Next question.** When a typed constructor calls a child at a label obtained inside a callback, how much of the actual carrier test can reach that callback? A positive binder in a proper subtype might support many different labels. One must account for its actual arguments, including which tests an individual handler can supply at once.
