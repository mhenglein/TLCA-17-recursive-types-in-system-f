# An increasing chain of typed constructor outputs defeats exact closure

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · base deff940ad87dfbfa9c63485da4499af9533a0584 · ordinary proof, no Lean check

## Target and proposed route

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about Mendler recursive types. Use the [source comparison](../sources/diagonal.md) and [C031](../research/claims/C031.md). For a positive source body F and a finite closed carrier N the test seeks closed explicit System F programs

    c : F(N) → N
    r : ∀Y.(∀X.(X→N)→(X→Y)→F(X)→Y)→N→Y
    r[Y] g (c p) =βη g[N] id_N (r[Y] g) p

with the last equation in the open context of Y, g and p, using raw term and type βη. A uniform exclusion should allow every such pair and unrestricted type applications. The result below refutes a proof method. It assumes no equation and provides no pair satisfying it.

Try to solve simultaneous exact equations at N and all detached closed proper subtrees. Then type c and r in the same policy, derive membership of w = c bottom, and apply the [self-child test](../formal/FrontierResearch/ProperSubtree/Law.lean). This bypasses transfer across unsafe binders. The obstruction occurs when trying to solve the equations by requiring closure under increasing unions, even just at N.

## What exactness would buy

Use [structural codes](../formal/FrontierResearch/Diagonal/Code.lean) and the [C039 semantics](proper-subtree.md). Work on entailment-closed token sets. Candidates contain bottom (the empty set). Arrows test every closed passing input. Universals test every closed type tag and every candidate allowed there, applying the value to the tag code. Write J(T) for the resulting interpretation of a closed type in one fixed policy.

Let S consist of N and all its detached closed proper subtrees. At each T in S allow only Q(T), with Q(T) = J(T) on closed values. Elsewhere allow all candidates. These are simultaneous equations, not definitions by induction.

Every actual instance is then admitted. For a pattern A with a closed assignment yielding T in S, each used free variable fills either the whole tree or a detached closed subtree of T, hence a member of S. Its assigned predicate agrees with the interpretation of that filling. Induction on A gives equality on closed values. Applications of closed functions to closed inputs are closed, so both sides of each arrow use identical tests. Under a binder extend both environments by the same arbitrary allowed tag and predicate. Bound variables stay fixed and inserted closed types ignore the extension. For example, in ∀D.∀B.(Z→D)→B→Z with Z filled by I = ∀X.X→X, the same exact I predicate works at both signs. Replacing Z by a surrounding D through closed assignment is impossible. Outside S admission is automatic.

Thus ordinary typing gives w in Q(N) before testing the step. At tag N the recursive argument passes on w directly. At a fresh result tag outside finite S choose the accessibility predicate. The probe returns bottom on failure and grows the recursive output on success. The identity fires, so the equation forces an accessible value equal to its own growth. This conditional argument uses no safety test and needs no assumption about w to establish typing. Existence of the predicates is the missing premise.

## Obstruction independent of all other policy choices

More generally take **any** policy admitting the [accessibility candidate](../formal/FrontierResearch/Diagonal/Test.lean) at one closed tag R. No closure assumptions on the other candidates are needed. Write G for the closed semantic abstraction of grow, which makes a marked node with constant child. Its finite dependence and closedness follow from the pack and constant abstractions used in that file. G preserves accessibility by builds.

Put b₀ = bottom and bₙ₊₁ = G bₙ. These closed values increase by monotonicity. Their union b is closed and G b = b. Indeed each output token uses only finitely many input tokens, all present together at some stage. The reverse inclusion follows by monotonicity and b₀ empty. Thus b fails accessibility by noFix, although every bₙ passes. Equivalently the [edge](../formal/FrontierResearch/Height/Tree.lean) from b to itself uses index zero and bottom.

For **any** well-scoped K(D) with no other free variables take

    N = ∀D.(D→D)→K(D)→D.

For F(X) = X use the closed constructors, one per natural n,

    cₙ = λp:N. ΛD. λh:D→D. λk:K(D). hⁿ (p[D] h k).

Here h⁰ z = z and hⁿ⁺¹ z = h (hⁿ z). The sole type application in the body uses the bound variable D. Let wₙ be the semantic application of cₙ to bottom. At raw arguments t,h,k its abstraction body is hⁿ bottom because bottom applied to anything is bottom. In particular the sequence increases **as token sets**, not only on passing tests. For every raw h the iterates increase from bottom by monotonicity of application. Each nested [absD](../formal/FrontierResearch/Tags/Meaning.lean) preserves pointwise inclusion by evaluating at the hull of the token domain. Closedness follows from the model interpretation of terms.

Each wₙ passes J(N) directly. For every allowed candidate A at any D, a passing closed h preserves A on closed inputs, so hⁿ bottom belongs to A. No property of k is needed. But w = ⋃ₙ wₙ fails J(N). Test at R with accessibility, h = G and k = bottom, which passes K(R) by structural induction. Application at fixed inputs commutes with unions since each output token uses a single function token. Hence w[R] G bottom = b.

Consequently **no increasing-union-closed predicate can lie between {wₙ | n ≥ 0} and J(N)**. This holds separately for each policy, even one chosen after inspecting a program. In particular no exact solution with chain closure at N exists. A simultaneous lower and upper construction also fails if its lower bound contains this chain, is chain closed and sits inside J(N), or if a chain-closed upper bound containing J(N) must eventually equal it. The argument does not require all outputs of a single constructor to form this chain.

## Controls and limits

- K(D) = D gives Church numerals. The unsafe binder here is the outer positive one. This already defeats chain closure at a numeral component under the same fresh test, even though C031 excludes this carrier by another route.
- Take K(D) = ∀X.(X→X)→X→D→X. Its binder is negative in N and unsafe because the first domain X→X uses X negatively. There is no detached closed proper subtree. At D false, K(D) is true (it has the term ΛX.λf:X→X.λx:X.λd:D.x), so N is propositionally false. The recursor type is inhabited for F(X) = X by ΛY.λg:Step(Y).λp:N.p[Y] (λy:Y.y) (ΛX.λf:X→X.λx:X.λd:Y.x), where Step(Y) is the displayed handler type. No computation is claimed. This checks a genuine unsafe negative occurrence, although the chain ignores k.
- K(D) = I tests a detached identity. The failure at N leaves the exact identity result of C039 intact. At I the free-tag behavior on a fixed input x is confined to bottom or x under unrestricted free tests. Here the endofunction input permits arbitrarily many iterations.
- Restricting every free candidate to increasing-union-closed sets loses accessibility itself. More generally a chain-closed result containing bottom and preserved by G contains b, so it cannot reject every fixed point of G.

The proof rules out this closure requirement even for a chain of typed outputs. It does not rule out exact predicates without it, a requirement containing only one chosen w, or a different self-child test. No uniform exclusion follows. The next question is whether approximation can recover only values whose cuts all pass, without taking limits of arbitrary increasing chains. Such a proof must distinguish the union above from the approximants it actually uses.
