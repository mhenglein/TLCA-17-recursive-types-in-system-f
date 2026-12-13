# Recovering the functional input by keeping the bottom-only test

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · base 1d923bd0e3cae0f50157a89a095249b994af6235. Ordinary proof, with [Lean transfer lemmas](../formal/FrontierResearch/UnsafeGuard/Functional.lean) for the requested input.

## Result

The four-copy argument now admits **(∀Y.(Y→B)→B)→B**. The [earlier counterexample](unsafe-guard-quantified.md#a-boundary-with-a-functional-y-argument) remains valid for the old policy. Two changes work together. At each private test tag keep the bottom-only predicate, so a function can be tested on a smaller domain. Require the carrier probe to see a nonbottom X input, so that this new choice cannot trigger it.

Use the closed finite carrier

    J(Z)   = ∀A.A→∀B.S₁→…→Sₙ→Z→B
    K(X,D) = ∀Z.(Z→Z)→Z→J(Z)→X→D→Z
    N      = ∀X.X→∀D.(D→D)→K(X,D)→D.

The single input in the question means n = 1 and S₁ = (∀Y.(Y→B)→B)→B, with the local binder renamed to avoid confusion with X in K. More generally allow any finite list, even empty, with

    S ::= B | S→S | ∀Y.Y→…→Y→S | ∀Y.(Y→S)→S.

The direct Y list has arbitrary finite length, including zero. At each universal Y is fresh for all displayed S subexpressions. Thus these families may occur on either side of arbitrarily many arrows. The two forms of universal use separate binders.

For every closed explicitly typed c : F(N)→N, the constant tuple of c applied to bottom passes the new large interpretation of N. Consequently **no pair of closed typed programs satisfies the full open law at this N** for any source body F of [C031](../research/claims/C031.md). The second program and the raw open term and type βη equation are

    r : ∀D.(∀X.(X→N)→(X→D)→F(X)→D)→N→D
    r[D] g (c p) =βη g[N] id_N (r[D] g) p.

The argument admits all well-scoped instances, even compound types under binders. The grammar restricts the reader, not the programs. For the constructor membership claim alone its input can be any closed type.

## Policy and the failure of the old witness

Use the [four-copy model](unsafe-guard.md#arbitrary-simple-inputs-over-b---four-copies-remove-the-singleton). Arrange four entailment-closed [filter values](../formal/FrontierResearch/Model.lean) in a square. Application is pointwise and type tags are common to all positions. Write δx for a constant tuple, 0 for bottom and H for the greatest value. Every candidate contains δ0. Arrows test all passing closed tuples, and universals test every closed type tag with each allowed predicate at that tag. Take C = {0,e₀,e₁}, where the two nonzero elements are distinct [closed type codes](../formal/FrontierResearch/Diagonal/Code.lean). Within C only eⱼ shows its key aⱼ.

For a set L of values write diag(L) = {δx | x ∈ L}. Put E = diag({0}) and Δ = diag(C). In C⁴ let Rows require equality within each row and Cols within each column. Their intersection is Δ. Use the following large policy W. As before w is the raw denotation of c applied to 0, and vᵢ is a fixed semantic value defined below. The small policy Vᵢ deletes only Δ at i.

| Common tag | Allowed predicates in W |
| --- | --- |
| Each private tag i among i₀,i₁,i₂ | E, Rows, Cols, Δ |
| Fixed output tag T | Δ alone |
| Carrier N | All candidates containing δw or at least one δvᵢ |
| Other tags | All candidates |

For U(B) = ∀Y.(Y→B)→B at B assigned Δ, the old witness returned H at i when h e₀ and h e₁ showed their respective keys. Now E is legal at i even in Vᵢ. The diagonal identity maps E into Δ, so the witness returns δH on a required small test. Thus it no longer passes U(B). This also explains why one cannot just reuse the old carrier probe. That probe ignored its X input and would fire on the diagonal handler returning X at tag T, even with X assigned E.

## Why the two policies agree on the functional input

### A common family of smaller predicates

At each tag t, the following diagonal predicates are allowed in both policies. Every allowed predicate in either policy contains at least one of the listed predicates for its tag.

| Tag t | Common tests |
| --- | --- |
| Private i or unrestricted tag | E |
| T | Δ |
| N | diag({0,v}) for each v among w,vᵢ₀,vᵢ₁,vᵢ₂ |

At N these tests need not be comparable. It would be wrong to assume E is allowed at N. The table uses only the definition of the guard, with no typing premise for w.

At any fixed B predicate Q, to test d at U(B) it suffices to test d[t] h on every map h from each listed diagonal predicate into Q. Indeed if h passes from some allowed predicate into Q, it passes on the smaller listed domain it contains. Conversely each listed domain is allowed. Thus U(B) has exactly the same interpretation under W and Vᵢ. So does U(B)→B. This proves the unchanged-B case even for arbitrary Q.

### Recovering the missing B test

Take f passing U(B)→B under W at B = Δ. We need it to pass under Vᵢ at B = Rows and at B = Cols. Fix either partition and take a tuple d passing U(B) at that partition. Choose two different positions p,q in one block. Complete d to a new tuple d' by keeping d at p and repeating its q entry at every other position.

**Claim.** The completed tuple passes U(B) at Δ under W. Fix t, a listed domain diag(L), and a tuple of functions h mapping this domain into Δ. For each x in L, all four functions give the same result in C on x. Consequently any reordering or repetition of the four functions still sends diag(L) into Δ, hence also into the chosen partition. For arbitrary indices j,k put hⱼ at p and hₖ at q, filling the other positions by repetition. Testing d gives

    dₚ[t] hⱼ = d_q[t] hₖ ∈ C.

As j,k vary, all these outputs agree. This proves the claim by the common tests above. No equality away from L was used.

Apply f to d'. The p and q entries of the output agree in C and are exactly those of f applied to the original d at p,q. Every position has a partner. This proves both required transfers.

[Functional.lean](../formal/FrontierResearch/UnsafeGuard/Functional.lean) proves the common-test reduction, the arbitrary-Q equality, the pair completion and both missing-test inclusions. The theorem basisFor derives the common tests from the policy clauses. In its ordinary case only availability of E and membership of δ0 in every allowed predicate matter. At T use Δ. At N use the predicate on values selecting w and the three probes. The application type is the subtype of closed values, with total application by [closedAp](../formal/FrontierResearch/Tags/Meaning.lean).

## Closure under the displayed grammar

Here is the ordinary induction for arbitrary nesting. For an unchanged B predicate use structural equality of interpretations. At an arrow use equality on both sides. At a direct Y family the deleted Δ test is redundant because Rows admits the same list of direct arguments, using a single predicate for the entire list. At ∀Y.(Y→S)→R use the common smaller tests above, now mapping into S and returning R. Both body interpretations agree by induction and neither depends on Y.

For B assigned Δ, Rows or Cols, describe membership by a symmetric transitive binary relation at each type. The relation is independent of the partition and of the policy. Membership means that entries at any two distinct positions within a block are related. Every block has at least two positions. The [earlier pair characterization](unsafe-guard-quantified.md#the-pair-characterization) applies at B and arrows. At direct Y families its table of projections is unchanged by adding E. In particular Rows or Cols can separate any two distinct positions, and E introduces no new projected pairs.

For the new case ∀Y.(Y→S)→R, denote the relations at S,R by ≈ₛ,≈ᵣ. For each listed diag(L) relate h and h' when h x ≈ₛ h' x for every x in L. Relate d,d' when for every t, every listed L there, and every such h,h',

    d[t] h ≈ᵣ d'[t] h'.

This is symmetric and transitive by the arrow argument applied to each test. A tuple maps diag(L) to the interpretation of S exactly when all its within-block pairs satisfy the displayed input condition on h,h', by induction at S. Hence related d entries suffice for membership by induction at R. Conversely any related h,h' can be tested at two linked positions, filling the rest with h'. Symmetry and transitivity guarantee the required self-relations. The output pair gives the desired comparison. This proves the characterization.

Full agreement therefore implies both row and column agreement at every S. The same tuple of reader arguments works under both tests, including when it mixes direct and functional families. This grammar extension is an ordinary argument. The new Lean file checks the particular U(B)→B case directly.

## Constructor membership and the open law

1. Choose i₀,i₁,i₂,T pairwise distinct from [Supply](../formal/FrontierResearch/Probes/Supply.lean), wider than N, the free tag R = other N, and every actual type argument of both fixed programs. Each S still has B free and every new universal retains that free variable. Every detached subtree of a Y→S slot contains a free variable. The rest of the carrier has the same no-closed-proper-subtree check as before. Each private tag has this property too. A nonvariable instance filling to a private tag or N must be literal, since any used free variable would insert a detached closed proper subtree even under binders. Width excludes private literals. Variables have assigned predicates. Thus the [pointwise typing induction](unsafe-guard.md#three-copy-interpretation-and-site-check) with actual structural codes needs only admission of the literal N.
2. On local inputs t,x,s,h,k let vᵢ return H exactly when t shows key(i), **x shows a₀**, and k[T] 0 0 0 eⱼ 0 shows aⱼ for both j. Otherwise return 0. These are finite positive observations, giving closed semantic abstractions by finAp and closedAbs. In small policy i, only the X tag i can trigger the first observation. If X has predicate E, the new x test fails. If X has Rows or Cols, the functions y ↦ k[T] 0 0 0 y 0 send that predicate into Δ, since the other inputs are bottom. They agree on C by testing constant tuples. If even one coordinate fires they all fix both colors. Giving e₀ on one block and e₁ on the other contradicts the constant output requirement. Thus δvᵢ passes N, admitting literal N in Vᵢ before typing c. Supplying δ0 then gives small membership of δw.
3. For any Z predicate, test a small reader at large inputs. If the A test is missing, use Rows instead. A occurs nowhere else. The two transfer results admit the supplied S arguments at each unchanged B predicate and at both enlargements in the missing case. Their common reply then belongs to Rows ∩ Cols = Δ. At fixed X,D assignments, a large K input therefore passes in the small policy. Its Z choices remain legal in the large policy and its small J arguments pass there. For any large spine test of N choose i unused by the two main tags X,D. All inputs stay legal in Vᵢ, so δw passes N under W. This admits literal N to type r.
4. At X tag i with Δ, supply **δe₀** as the direct X input. Take D tag R with E, the zero endomorphism and the diagonal handler returning its X argument at T and bottom elsewhere. It passes and makes vᵢ fire. Every large member of N returns δ0 on that test. At R take the result predicate requiring accessibility in the first position. Use the [local step](unsafe-guard.md#separation-without-communication-between-coordinates) testing the hidden tag for N and ground on j vᵢ at the updated inputs for all three i. Success in position one excludes all diagonal probes from the hidden predicate because j maps it into N. The guard supplies δw, so the recursive result there is accessible and can be grown. Silence is accessible as well. Identity fires. The [raw open computation](../formal/FrontierResearch/Joins/Criterion.lean) at p = 0 now forces an accessible entry equal to its own growth, contradicting [noFix](../formal/FrontierResearch/Diagonal/Test.lean).

## Boundary and checks

The two forms of Y binder cannot simply be merged. Let V(B) = ∀Y.Y→(Y→B)→B and fix B at T with Δ. Define d[t] y h to return H when t shows key(i), y shows a₀, and h eⱼ shows aⱼ for both j, and 0 otherwise. In Vᵢ the E test cannot fire because y is zero. At Rows or Cols the same mixed-color calculation as for the probe prevents firing. Thus δd passes V(B) in Vᵢ. In W choose Y tag i at Δ, y = δe₀ and h the diagonal identity. The result δH fails Δ.

For the input V(B)→B let f(k) return H when k[i] e₀ id shows ground, and 0 otherwise. It passes diagonally in W since this test of any passing k returns a member of Δ and no color shows ground. It fails in Vᵢ on δd. This is a counterexample to transfer for this stronger input and these policies. It gives no typed pair for the open equation.

From formal/ run `lean -j1 FrontierResearch/UnsafeGuard/Functional.lean` with Lean 4.33.1. The scoped check passed. The axiom readbacks for sameBase, missingBase and basisFor gave respectively propext and Quot.sound, propext alone, and no axioms. The full carrier application, grammar induction and boundary are ordinary proofs pending independent review.
