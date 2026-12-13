# Does a natural-number measure suffice?

13 December 2026 · 17-AH · [issue 34](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/34) · A034 · codex/tlca-17-tower · main 5be909141bab7eaebea0f7b9117f870cd3857b34

## Target before implementation

If a map from closed types to natural numbers never decreases along a βη embedding, could it prove non-embedding of F(T) into T by increasing strictly at F(T) for every closed T? Test a closed unary type operation F with one closed polymorphic term mapping arrows. Require identity and composition by actual βη on variables at closed types. No equality by parametricity. The test must handle the Scott operator G(X)=∀A.A→(X→A)→A, where each iteration adds another pair of arrow domains and a dependent answer binder.

## Route

First take any closed type R with terms e:R→F(R) and p:F(R)→R. The two are not required to compose to an identity. Let U=∀X.(R→X)→(F X→X)→X. Write M for the action on arrows. Define the usual constructor functions and fold by

```text
leaf r [X] l a = l r
node y [X] l a = a (M (fold X l a) y)
fold X l a u = u[X] l a
```

For a fixed pair type J = U × F U, use Church pairs with projections on constructed pairs only. Take l r = pair (leaf r) (M leaf (e r)), and a q = pair (node z) z with z = M fst q. Put b = fst ∘ fold J l a, d = snd ∘ fold J l a. Projection gives b (leaf r) = leaf r and d (node y) = M b y, b (node y) = node (M b y). In particular this is not a general proof of d (node y) = y.

Let T₀=R, Tₘ₊₁=F(Tₘ). Encode by c₀=leaf and cₘ₊₁=node ∘ M cₘ. Decode by d₀=fold R id p and dₘ₊₁=M dₘ ∘ d. Prove simultaneously b(cₘ x)=cₘ x and dₘ(cₘ x)=x on a variable. Check m=0 and both equations at the successor, using only typed maps, the two βη functor laws and the projections. All Tₘ embed into one fixed U.

The seed is always available for a uniform functor. Take R=∀X.(F X→X)→X, p the usual constructor and e the fold at F R with step M p. No use of an open inverse for these. Hence any candidate natural rank would satisfy rank(Tₘ)≤rank(U) for all m, contradicting strict increase for m=rank(U)+1.

## Boundary tests

Check an explicit Scott action, count increase of domain crossings and show why a step on the constructor images leaves open data unmatched. Check that b is not simply the identity on a free U input. Try a concrete γ with a non-invertible seed. Examine the proof for any implicit eta for pairs or arbitrary Church folds. Keep an explicitly conditional Lean theorem separate from the paper calculation for syntactic positive bodies. Check existing work on Church induction and destructor calculations, ordinary proof, independent definitions and proof review, exact audits, clean kernel replay, PDF and links, clean reproduction, GitHub and releases.

## Stronger boundary test before implementation

Use R=U(F,O) for the general existence proof, where O=∀X.X. The old proposal also works. The new choice reuses node as p. Its opposite map folds at F(R) with absurd leaves and M p as step.

For G, can *any* decoder invert this particular node on a variable? Try the raw model. For arbitrary child u, node (inSucc u) at X,l,a returns a (inSucc (u[X] l a)). Compare u=bottom with the principal point for token 2. The second only returns nonbottom when the third argument a contains ground. Then a is greatest, so the two outer answers agree anyway. Thus the two whole outputs should agree by extensionality at all three arguments. The input injections differ by projecting with an arbitrary default (even a raw parameter), as the second branch recovers u. Test this without requiring R inhabited. If it works, it excludes all decoders for this particular constructor, but does not exclude all constructors. Countercheck b separately by giving a free input the raw identity value. No restriction on the raw environment apart from closure of the values.
