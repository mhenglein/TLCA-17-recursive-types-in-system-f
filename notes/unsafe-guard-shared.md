# One shared type for the value and the function

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · base 9f1998ddb657d812b2a3132cc29c04f4a0a2a5a9. Ordinary proof with [scoped Lean checks](../formal/FrontierResearch/UnsafeGuard/Shared.lean).

## Result

The counterexample at **(∀Y.Y→(Y→B)→B)→B** is overcome. Both inputs keep the same tag and predicate. A smaller test is selected **after** seeing the direct value. To admit literal N in the smaller policy, test the D endomorphism of the carrier as well as its handler.

    V(B)   = ∀Y.Y→(Y→B)→B
    J(Z)   = ∀A.A→∀B.(V(B)→B)→Z→B
    K(X,D) = ∀Z.(Z→Z)→Z→J(Z)→X→D→Z
    N      = ∀X.X→∀D.(D→D)→K(X,D)→D.

For every closed typed c : F(N)→N, the constant tuple of w = c bottom belongs to the large interpretation of N below. Consequently no closed typed pair at this N satisfies the [full open Mendler law](../research/claims/C031.md) for any source body F. The recursor and equation are

    r : ∀D.(∀X.(X→N)→(X→D)→F(X)→D)→N→D
    r[D] g (c p) =βη g[N] id_N (r[D] g) p.

The equation is raw open term and type βη conversion in D,g,p. The proof places no restriction on type instances in either program. Membership needs only a closed constructor input type. The unsafe negative binder Z in K is allowed. Its Z→Z domain fails the C031 safety test. The proof uses this specific carrier shape and gives no general retraction exclusion.

## Policy

Use four [closed semantic values](../formal/FrontierResearch/Model.lean) in a square, with pointwise application, a common structural type tag at each universal and a predicate on tuples containing the all-bottom tuple. Write δv for the constant tuple, 0 for bottom and H for the greatest value. Write C = {0,e₀,e₁}, where e₀,e₁ are distinct closed type codes. In C only eⱼ shows its [key](../formal/FrontierResearch/Diagonal/Code.lean) aⱼ. None shows ground.

Let Δ be the three constant tuples in C⁴. Rows and Cols require equality within rows or within columns respectively, with entries in C. Their intersection is Δ. Put Pⱼ = {δ0,δeⱼ}. The large policy W allows the following choices. Small policy Wᵢ deletes only Δ at the indicated i.

| Common tag | Allowed predicates |
| --- | --- |
| Each spare i among i₀,i₁,i₂ | P₀, P₁, Rows, Cols, Δ |
| Separate output tag T | Δ alone |
| N | Every candidate containing δw or one of the three δvᵢ |
| Other tags | Every candidate |

Here w is the raw constructor denotation applied to 0. The probes vᵢ are defined below without membership assumptions. The [old witness](unsafe-guard-functional.md#boundary-and-checks) used an input δe₀ and diagonal identity at Δ. The same inputs now pass at P₀ for an output test Δ, so the old witness fails a required small test.

## Transferring the shared input

### An unchanged B predicate

Fix any B predicate b. At a tag t, take an allowed large Y predicate Q and any y ∈ Q. There exists a small predicate Q' at t with y ∈ Q' ⊆ Q. Keep Q if possible. Otherwise Q is Δ at i. Use Pⱼ for y = δeⱼ and either one for δ0. Thus every h mapping Q into b still passes on Q', **with the same y**. A small member of V(b) passes the large test. Consequently a large member of V(b)→b passes the small test. No assumption on b was used.

### Moving both inputs together

For a map m of the four positions write m*u for the tuple with entry u at position m(k) placed at k. Write m*Q for the direct image of Q under that operation. Fix distinct target positions p,q and arbitrary source positions j,k, possibly equal. Choose rows or columns separating p from q. Repeat j throughout the block containing p and k throughout the other. This gives m(p) = j and m(q) = k.

If Q is legal in W at t, **m*Q is legal in W at t**.

- Every constant tuple is fixed, preserving bottom and any diagonal guard witness at N. This handles all unrestricted and guarded choices. Each predicate consisting only of constant tuples is unchanged.
- If Q is Rows or Cols, consider its original blocks. If j,k share a block, the image is Δ. Otherwise the two values can be chosen independently in C and the image is precisely the partition used to repeat them.

Now let y ∈ Q and h map Q to Δ. Choose the retained small predicate Q' containing m*y inside m*Q by the preceding unchanged-B argument. Then m*h maps Q' into Δ. Indeed every input there is m*u for some u ∈ Q, and pointwise application gives

    (m*h)(m*u) = m*(h u) = h u.

This step keeps the value paired with its own function in each selected position. It also covers a non-diagonal original Q at N.

### The missing B test

Suppose f passes V(Δ)→Δ in W. Choose E equal to Rows or Cols and take any d passing V(E) in Wᵢ. Let p,q be distinct positions in one E block. Form d' by keeping dₚ at p and repeating d_q everywhere else.

Claim that d' passes V(Δ) in W. Fix a large test t,Q,y,h with y ∈ Q and h mapping Q into Δ. For any j,k move y,h as above. The moved function passes from Q' to E because Δ ⊆ E. Testing d in Wᵢ gives

    dₚ[t] yⱼ hⱼ = d_q[t] yₖ hₖ ∈ C.

This holds for every j,k, so all four replies of d' on the original inputs agree in C. This proves the claim.

Now f applied to d' has equal entries in C at p,q. Those entries are unchanged from f applied to d. Every position has a partner, proving that f sends the whole small V(E) into E. Thus **both** Rows and Cols tests admit the original f.

## Why the constructor still passes

The earlier bottom-only option at the spare tags must be removed. The zero-preserving swap below preserves {δ0}, and the handler can return its final D input there. Keeping this option would allow the new probe to fire in the small test. The zero direct Y argument is already covered by either Pⱼ.

For one local handler k set fₖ(y) = k[T] 0 0 0 0 y. Here the input X is fixed at 0 and the last input D varies. On local main inputs t,x,s,h,k the new probe vᵢ returns H precisely on the following finite conjunction and 0 otherwise.

    s shows key(i),
    h e₀ shows a₁ and h e₁ shows a₀,
    fₖ(e₀) shows a₀ and fₖ(e₁) shows a₁.

The tag test now concerns **D**, not X. All gates are positive observations on applications at fixed closed inputs, so [finAp, closedAbs and eval](../formal/FrontierResearch/Tags/Meaning.lean) give closed semantic functions with this behavior. Each coordinate observes only its own inputs.

Under Wᵢ, firing requires D at i. With its assigned predicate Q, the endomorphism tuple h must preserve Q. The tuple of functions fₖ must map Q into Δ by the fixed T test, since every other input to k is bottom. Silence follows in all cases.

- If Q = Pⱼ, the h reply on δeⱼ cannot show the other color at any coordinate.
- If Q is Rows or Cols, the four local fₖ agree on C by testing constant inputs. If one coordinate fires, they all fix both colors. An input with one color on each block would then give a nonconstant output, contrary to Δ.

Thus δvᵢ passes N in Wᵢ, before typing c. To check type applications, choose the three spares and T distinct and wider than N, the free result tag R = other N and all type arguments in the fixed programs by [Supply](../formal/FrontierResearch/Probes/Supply.lean). N and each private tag have no detached closed proper subtree. In particular V(B) still uses B, the two quantified parts of J retain Z, K retains X,D and the main D suffix retains X. A compound instance filling to N or a private tag must be literal, since replacing a free occurrence inserts a detached closed proper subtree even beneath binders. Width excludes private literals. Variables have assigned predicates. All remaining tags are unrestricted except N. At literal N use the probe membership just proved.

Hence the [pointwise typing argument](unsafe-guard.md#three-copy-interpretation-and-site-check) with four copies, common structural tags and actual substitution types c in each Wᵢ. Supplying δ0 gives δw there. There is no assumption of membership of w in applying the guard.

## From membership to the open law

At fixed Z predicate test a small reader with any large inputs. At a missing A predicate use Rows instead of Δ. A does not occur again. At unchanged B use the first transfer above. At a missing B predicate the original f passes at both Rows and Cols. The same reader reply lies in their intersection Δ. Hence small J membership implies large J membership. At fixed X,D predicates every large K input passes in Wᵢ, since each small Z choice remains legal in W and its reader now passes there. Given any large spine test at N choose i different from both X and D tags. All the inputs pass in Wᵢ. Thus δw passes N in W, admitting literal N for typing r.

For separation at i, take X at R with {δ0} and x = δ0. Take D at i with Δ. Supply the diagonal of the swap h* that returns the union of e₁ when a₀ is observed and e₀ when a₁ is observed, with empty union 0. On C this interchanges the two colors and fixes 0. Supply the diagonal handler

    k*[t] s z d x y = y if t shows key(T), and 0 otherwise.

It passes because D has predicate Δ and T requires Δ. The probe vᵢ now returns H, while no large N member can show ground in the first position on this test because the reply belongs to Δ.

At result tag R use accessibility in position one. The [finite step](unsafe-guard.md#separation-without-communication-between-coordinates) fires on tag N and the three local ground observations of j vᵢ at the updated inputs, then returns grow(u w). It returns 0 on silence and ignores the layer. If the first position fires, no δvᵢ belongs to the hidden candidate, because j would send it into N. The guard supplies δw. The recursive reply in position one is therefore accessible and remains so under grow. Silence is also accessible. The identity fires all tests. At p = 0 the [raw computation](../formal/FrontierResearch/Joins/Criterion.lean) makes the accessible first result equal to its own growth, contradicting [noFix](../formal/FrontierResearch/Diagonal/Test.lean).

## Checks and scope

[Shared.lean](../formal/FrontierResearch/UnsafeGuard/Shared.lean) checks the abstract policy and transfer implications on arbitrary total semantic application. Take D in the file to be the subtype of closed filter values, and take the tag type to be the closed System F types. The following declarations were checked with Lean 4.33.1 using `lean -j1 -DwarningAsError=true FrontierResearch/UnsafeGuard/Shared.lean` from formal/.

- instances proves both predicate selection properties, including the direct-image argument. Its ordinary free tags use guarded with a total guard. At N the guard selects w or a probe.
- sameBase and missingBase prove the two transfers for V(B)→B. partnerAxis supplies the partners for each partition.
- silent proves the incompatibility of the local swap and fixed-output tests with a passing small input, assuming only the two key characterizations in C and the two function membership premises.

The axiom readbacks used no axioms for sameBase, propext for missingBase and silent, and propext, Classical.choice and Quot.sound for instances. The full program and open equation argument is an ordinary proof pending independent review.

This Python 3.9.6 control checks all 160 images of the five spare-tag predicates under row and column repetition, including repeated source positions. It also checks the concrete swap and identity slice and the failure if the bottom-only option were restored.

```python
from itertools import product
C=range(3)
diag=lambda x: (x,)*4
D={diag(x) for x in C}
rows={(a,a,b,b) for a,b in product(C,repeat=2)}
cols={(a,b,a,b) for a,b in product(C,repeat=2)}
small=[rows,cols,{diag(0),diag(1)},{diag(0),diag(2)}]
big=small+[D]
moves=0
for Q in big:
    for x,y in product(range(4),repeat=2):
        for m in ((x,x,y,y),(x,y,x,y)):
            image={tuple(v[j] for j in m) for v in Q}
            assert image in big
            for u in image:
                assert any(u in q and q<=image for q in small)
            moves+=1
swap=lambda v: tuple((0,2,1)[x] for x in v)
def fires(Q):
    return all(swap(v) in Q for v in Q) and Q<=D
assert [q for q in big if fires(q)]==[D]
assert fires({diag(0)})
print(moves, 'images checked')
```

### More slots and a boundary

For any fixed finite numbers of direct Y inputs and Y→B inputs under the same binder, in any order, the same ordinary argument works. If there are m direct inputs use l = max(2,m+1) colors. Replace P₀,P₁ by all constant-tuple predicates on zero plus a nonempty proper subset of the colors. A list at Δ uses at most m nonzero colors, so some retained predicate covers it. The same holds after taking an image, as all the direct slots use the same repetition. All function slots then pass on that one predicate. The two-position comparison moves the entire input list together. Replace the swap by a cycle through all colors and test every edge. Every nonempty proper subset has a missing successor. Testing all colors on the handler still rules out both nonconstant partitions. Every other step is unchanged. This extension is not part of the Lean check.

A **Y→Y** argument changes the situation. For V'(B) = ∀Y.Y→(Y→Y)→(Y→B)→B, set B at T with Δ. Let d[t] y h f ignore y and emit H when t shows key(i), h shows both swap edges and f shows both fixed colors, returning 0 otherwise. Exactly the silence proof puts δd in V'(B) under Wᵢ. In W the Δ choice at i with y zero, the swap and identity makes it fail. Hence the diagonal of the function returning H when k[i] 0 h* id shows ground, and 0 otherwise, passes V'(B)→B in W but fails on δd in Wᵢ. This refutes this input transfer only.

### Positive control from issue 62

I checked the [reader construction](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/notes/finite-specialisation.md) and the statements typed and recovery in [FiniteSpecialisation.Reader](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/formal/FrontierResearch/FiniteSpecialisation/Reader.lean). For R A = ∀Z.Z→A or Bool→A, with Bool = ∀Z.Z→Z→Z, they give C : R T→T and D : T→R T with D(C x) =βη x on an open variable at the corresponding T = ∀A.(Q A→A)→A, Q A = ∀B.(B→A)→(A→B)→B→R A. Here T denotes their carrier, independent of the private tag above.

In the Boolean case take open x,y:T. Define P x y = C (λb:Bool. b[T] x y), L t = D t true and Rgt t = D t false. Substitution in recovery followed by β gives L(P x y) =βη x and Rgt(P x y) =βη y by the two selectors. This confirms shared open pairing at that carrier. Neither the recovery nor these projections supply the recursive step of the full law. The [separation theorem](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/formal/FrontierResearch/FiniteSpecialisation/Separation.lean) applies C045 there. Those carriers have safe negative binders. The present N has an unsafe negative binder and uses the particular D endomorphism and final D input of K. No general obstruction to open pairing or arbitrary carriers is claimed.
