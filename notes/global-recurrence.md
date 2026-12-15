# Infinite alternating calls at one type

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7726131825) · local 07b244c42d9e17aa8ff4cdca393d8ccde6052bae, main 1d39ddc.

## Route

The [successive head argument](global-successive.md) requires repeated use of one fixed type operand. Forget the last open test at S temporarily. Can a closed pair e:Z(S)→S, d:S→Z(S) in System F with any fixed auxiliary variables implement just the uniform successive branch? The E instruction supplies an exterior neutral p at its chosen type A with argument λx.f(E x). The D instruction continues a neutral g on D(v), introducing a fresh result at the next step. An external variable must actually be the one bound on the preceding visit, at the precise type, every time. Look for a way to model this as a termination requirement for finite terms, or for an explicit fixed pair on which the branch is unending but the final open identity fails. Test the iterator and the positive reader examples. Retain fresh type equality and fresh names through the comparisons. Pivot at the exploration limit.

## A fixed operand suffices for every proper prefix

Use the standard [weakly final coalgebra encoding](https://members.loria.fr/RPechoux/files/talks/coalgebraELICA.pdf#page=33). With Z(X)=∀A.(X→A)→A take

    N = ∀B.(∀X.(X→Z(X))→X→B)→B
    pack_X(a,x)[B] k = k[X] a x
    d n = n[Z(N)] (ΛX.λa x.Z(λy.pack_X(a,y)) (a x))
    e p = pack_{Z(N)}(Z(d),p).

Here and below Z on a term denotes its structural map. No auxiliary variables are needed. Put j=e ∘ d. On arbitrary open p,

    d(e p) = Z(e) (Z(d) p) = Z(j) p,        d ∘ j = Z(j) ∘ d.       (1)

The first equality uses just the selected handler at the exhibited type argument. All identities with maps follow by βη, including Z(g) (Z(f) p)=Z(g∘f) p. In particular no naturality of p is used.

For the two iterated programs of [the previous note](global-successive.md#the-same-execution-must-return), at every n,k≥0 one gets

    Dₙ (jᵏ (Eₙ p)) = Zⁿ(jᵏ⁺ⁿ) p.                                  (2)

Induct on n for all k. At zero this is the statement itself. The outermost d moves past all k copies by (1) and cancels the e up to one further j. This leaves under Z just the preceding-level composite with exponent k+1. This proves (2) and in particular the exponent n on the original n-layer test. It applies also to any other fixed pair with (1) and j=e ∘ d.

Thus **one fixed pair** gives every prescribed fresh head, in the prescribed order, with the prescribed bare operands through the last continuation before the base. The next variable xₙ:N is supplied as jⁿ(xₙ). This is already enough for the recurring execution argument. At the public root the D program opens the package at Z(N), independently of n>0. E sends the single chosen state type Z(N) to the handler. These are distinct executions. In fact

    Dₘ₊₁(pack_X(a,x))[L] g = (a x)[L] (λy.g (Dₘ(pack_X(a,y)))).

D uses the hidden state through its supplied step. The intervening repackaging and opening are private to D, retaining the original X and a. Every invocation of a=Z(d) on that step forces its state at the original E mark. Thus the very same choice continues to mediate the later exchanges. Merely deriving an arbitrarily late opening at a fixed type cannot contradict System F normalization.

### The last argument matters

For n>0 the final term jⁿ(xₙ) starts with the constructor e. On an arbitrary xₙ, after a fresh B,k it has head k. The required term has head xₙ. The head mismatch survives all later normalizations. Along the outer Z arguments the long form compares these terms directly.

The explanation is stronger than a failure of this one equality. The chosen d loses distinctions. Take I=∀A.A→A with i its closed identity. Put K=I→I with u=id at I. Define a_X(x)=pure x where pure x[A] f=f x. Then d(pack_X(a_X,x)) is pure(pack_X(a_X,x)), so this particular family does preserve the state. To exhibit an actual collision, allow a fixed b:O with O=∀A.A. Use the constant step

    a_X x = ΛA.λf:X→A.b[A].

At X=I,x=i and X=K,x=u these two packages differ on a free outer handler by their literal type operands. Yet their observations by d are both ΛA.λf:N→A.b[A]. Hence j itself cannot have any left inverse, even with arbitrary fixed auxiliary terms. This excludes a repair by postcomposing d with Z of such an inverse. It makes no assertion about an unrelated decoder on N.

### A new closed collision at every depth

Here is a stronger test from independent review, using finite projections in place of numerals. For each r≥1 take X=∀A.A→⋯→A with r+1 term arguments, and projections v₀,…,vᵣ in order. Use

    δ x = x[X] v₀ v₀ v₁ … vᵣ₋₁
    a x = pure (δ x)
    nᵢ = pack_X(a,vᵢ)                  c t = e (pure t).

Then j nᵢ=c n_{max(i−1,0)} and j(c t)=c(j t) by (1). Thus

    jᵏ nᵢ = cᵏ n_{max(i−k,0)}.

The packages are pairwise different by their last arguments to a fresh handler. Also c reflects βη equality. In its expansion the last argument to that handler is pure t, and equality of these arguments gives equality of t by evaluation at N with identity. Consequently jʳ⁻¹ distinguishes nᵣ₋₁ and nᵣ but jʳ identifies them. Each additional use loses a new distinction on **closed** N values. The type inside the packages can vary with r. Neither N nor the programs change.

## Check of the fixed choice

On 07b244c plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/recurrence.py` (SHA-256 `124288d39529ad5b1eff39fddfa283761574d6b7cdc91284a578853a9f464f6e`) passed 54 checks with 10,201 cached contractions. The equations in (2) were tested at n=0,…,7 and k=0,1,3. The open identity failed as required for n>0. The checks include the collision with b, the new closed losses at r=1,…,6, the pure-state comparison and both actual reader controls. The bounded normalizer has a 20,000 contraction limit.

For an independent traversal put an inert marker of type Z(N)→Z(N) around the state used by the **outermost** step alone. Follow each successive spine with fresh variables and erase each marker only when it is the head. The marker is reached at counts 0,2,…,2n−2 and the last head on the base argument is the fresh handler. All earlier heads and type operands agree with the requested ones. The limit of 500 marker iterations per exposed head was not reached. These calculations test particular terms. They do not prove the preceding universal statements.

The [consumer criterion](global-deep.md#one-restriction-on-each-sign) does exclude a self split of Z at N. The leading B is not mixed in the arguments. The negative X has a single negative input in X→Z(X), directly at X. The other nontrivial choices within Z have only the positive terminal answer in the handler. Thus the failure at the end is consistent with the earlier restriction.

Independent readback checked the exponent, the original state mark and the losses. These are ordinary arguments. The unrestricted problem is **open**. A termination proof using just fresh alternating heads is impossible. The next question is whether exact recovery at the last variable imposes a separate constraint on how one entire interaction can pass through another copy of the same programs.
