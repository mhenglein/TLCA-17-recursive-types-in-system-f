# Repeated substitution at a fixed representation

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7736912400) · local a299a6dc28e319af64f29974217c91325d3eb4ab, main fe58fdf.

## Route

The [step-field countertest](global-step-scope.md#two-possible-fields) shows that even a bare variable can hold a code with a companion function doing the decoding. Change to the whole open split Z(S) ≤ S for fixed Z(X)=∀A.(X→A)→A. It is required by the full law for Z, by using Z of the first map. Seek an obstruction to all finite closed S, even allowing b:∀A.A. Use the [single public root](global-projection.md#isolating-a-single-use-of-the-encoder) and the [substitution of visits](global-layer-origins.md#exact-replacement-of-visits) in the whole identity. Record both parities and actual counts. Determine what rewriting can preserve at the shallowest recurring addresses when their parents have disappeared from later passes. Test repeated uses of one slot, private detours, the [one carrier admitting all finite layers](../research/claims/C028.md) and both actual reader controls. Check the argument independently and pivot at the exploration limit if no genuine descent emerges.

## Counting visits and type arguments separately

Assume a split with programs e:Z(S)→S and d:S→Z(S) on one closed S. Use the [ordinary delayed calculation](global-composition.md#replaying-one-pass-inside-the-next-iterate). A spine of S has one address and ends at a type variable. Quantifiers on a spine have separate slots. Count an arrow by moving to the address of its domain. Use epoch n for clocks 2n and 2n+1 on the branch of the iterates before the last variable. Always take enough layers to include the requested epochs. The prefix through those heads agrees on further extension.

Use the following finite matrices with actual multiplicities.

* For addresses a,b let N(a,b) count the visits to b in the pass σ(a) of the residual identity at S. For j=0,1 let xⱼ be the row counting visits at clock j. Then xⱼ Nⁿ counts visits at clock 2n+j by [exact substitution](global-layer-origins.md#exact-replacement-of-visits).
* For slots X,Y of S let M(X,Y) count edges through Y on the [transfer path](global-composition.md#a-tree-for-each-fresh-type) of X in that identity. An edge is an execution, so different edges can use the same Y. Every row has positive odd sum.
* Write B(a,X)=1 if X binds the terminal of a, zero otherwise. Write J(a,X) for this entry times (−1) to the number of domain steps from X to a.

Then

    N J = J M,            N B = B M + 2 Q                        (1)

for an entrywise nonnegative integer matrix Q. In the pass of a, every edge on the path of its terminal's binder is traversed once in net, forwards at even distance of the terminal and backwards at odd distance. Each forward crossing uses an even terminal of the corresponding slot and each backward crossing an odd one. The remaining visits are balanced pairs, including every private scrutinee and constructor by the [stack calculation](global-pruning.md#a-stack-for-successive-pairs-of-heads). Thus Q counts pairs by their common slot. It is important to count the private visits too.

There is a corresponding signed version weighting each address and slot by its own sign from the root. If D and H are the diagonal sign matrices on addresses and slots, J=D B H. Hence (D N D) B = B (H M H). In particular the signed row sums of D N D and H M H are 1, by the alternation of sides during each pass or transfer path. The ordinary unsigned powers have **no** such upper bound. Iteration of the second equality in (1) gives

    Nⁿ B = B Mⁿ + 2 ∑_{i=0}^{n−1} Nⁱ Q Mⁿ⁻¹⁻ⁱ.                (2)

This leaves out which execution a balanced pair belongs to. That distinction gives a separate estimate.

## Looking for the same assignment in every block

Choose one particular execution e₀ assigning a public type slot X, born during epoch t. Let K>t. In the traversal with K layers, stop after the first 2K exterior heads. The remaining calculation is an identity at a fresh x:S. For each spine address a of S record in its pass the subsequence of visits whose terminal uses **the assignment e₀**, including the signs measured from X. This is a calculation on free inputs. Record the actual execution, even if another opening supplied an equal type at the same address.

**Block claim.** At epoch n≥K, take a particular visit to a at epoch n−K, on the same half of the epoch. In the ordered block replacing it through the outer K layers, the subsequence for e₀ is exactly the recorded one.

Indeed factor the iterates as K outer copies and the remaining inner copies. At the K exterior layers the arguments of the old free heads have their wrapper substitutions. This is the [pass replay](global-composition.md#replaying-one-pass-inside-the-next-iterate) with the K-layer composite as a single split of Zᴷ(S) into S. It is helpful to verify what is held fixed. After exposing each neutral for the outer prefix, descend into its indicated argument. The old head steps are stable until the next required neutral. The newly inserted code substitutes inner programs for the final argument variable and applies the inner observation to the argument recovered from the last handler. Thus when the inner calculation first reaches that variable, the residual identity at S is interposed, with **one already assigned prefix**. The first 2K heads and their visits have been performed once. They are not executed afresh at each entry to that identity.

On entering the residual identity for a visit at a, follow its original pass, stopping before entering the required neutral. Its public visits now have the actual arguments received at this visit or those carried in the associated earlier child references. No fresh visit giving a new assignment is e₀. A reference captured before the cut points to its old assignments. On moving to a child, the declarations of the new arguments inherit these references or the assignments made in the invocation just completed. They have the same earlier origins as on the open branch for that child. In particular whether a terminal is bound by e₀ is unchanged. This is induction on the address of the inner reference and the delayed steps within the pass. At a private lookup a copied value retains the assignments of its original reference. If a formerly fresh type is instantiated, further eliminations wait until the old head is reached. They do not change the block. Following the two wrappers at an ordinary argument does not evaluate the argument before its lookup. Thus other earlier visits in the inner calculation cannot rebind e₀. This argument tracks declarations and origins, without requiring the concrete arguments at repeated visits to agree.

Every recorded subsequence is balanced at this assignment. In the residual identity the free S variables are introduced after e₀ was chosen. No edge carrying one of them can be e₀. On a pass the net contributions at e₀ therefore vanish by the transfer walk and internal pair calculation. The same argument at the level of execution labels works even if there are further visits to X in the block. Write z(a) for the number of plus visits in that subsequence. Then the number of uses of each sign of e₀ at clock 2(K+r)+j is exactly

    xⱼ Nʳ z.                                                       (3)

## Many executions at every sufficiently late epoch

**Ordinary consequence.** For some j and positive period l, at every epoch n≥n₀ there are at least

    1 + floor((n−n₀)/l)

distinct assignments used in **both** directions at the one clock 2n+j. These are all persistent with the same compound type up to shifting external names. The birth epochs form an arithmetic progression. One written slot suffices within each of finitely many residue classes, after possibly increasing n₀ and l.

Take the [persistent assignment](global-successive.md#the-same-execution-must-return) with compound operand. There is a parity j with infinitely many matching times. Set K=t+1. The support of xⱼ Nʳ evolves by direct image under a relation on a finite set. By (3) acceptance at r is intersection with the support of z. Take an accepted walk of length at least the number of addresses. Repeat one simple cycle in that walk arbitrarily often. Thus e₀ has both signs at epochs n₀+li, i≥0 on parity j, for l no larger than the number of addresses.

At n≥n₀ lift these visits by h=n−n₀−li layers for all i with h≥0. Use the [simultaneous shift](global-composition.md#lifting-the-assignment) on both signs. The execution reached by h shifts is born at t+h. It remains persistent because the same edges carry the later terminals too. Distinct values of h give distinct birth epochs. Always taking the first edge makes the slot follow a fixed function on slots. Its powers are eventually periodic. Omit initial powers up to a preperiod by increasing n₀ by that preperiod. Use a common multiple of both periods for the new l. At fixed n the retained powers have one residue and one slot.

There is a stronger multiplicity estimate. Let u_X be the unit row at the original slot. Componentwise,

    xⱼ N^(K+n) B  ≥  2 ∑_{h=0}ⁿ (xⱼ N^(n−h) z) u_X Mʰ.            (4)

Use **all** path edges at each of h successive lifts. Different edges of a path are different executions of slots. Descendants of distinct assignments cannot merge. Different originating visits have different replacement blocks. The paths of two different slots on one visit carry different fresh variables in the pass calculation. Actual substitution leaves them distinct as executions or slots. Different input terminal visits have disjoint blocks, and different h give different birth epochs. No claim is made that a lifted compound operand would still be classified as a private choice.

If X reaches two distinct return walks of the same positive length at one slot of M, the number of visits grows at least exponentially on this parity. Repeat either walk independently and use arbitrary edges for the remaining steps. Every row of M is nonempty. In (4) take n−h fixed at one accepted length. A bounded number of visits on just one parity would still leave the other parity possible.

Also xⱼ Nʳ Q must be nonzero on a progression. Otherwise every sufficiently late substitution on this parity uses only principal visits. All its terminal assignments then come from the transfer paths of the original bindings, shifting their births by one epoch. Iterating K times precludes birth at t<K, contradicting (3) for the chosen execution. The progression again follows by finite support. The estimate (4) controls a particular execution even if Q counts many other detours.

## A descent the counts alone miss

Use the [graph of groups](global-dependence.md#a-finite-graph-of-choices) on a type T. Drop vacuous slots. Group slots on a spine by co-occurrence free in a child, transitively. A child mentioning any member is assigned to the group. Write h(T) for directed height counting **every** group, where an edge H→G requires a variable of H to occur free in a child assigned to the strictly lower G.

Use a second height q(T) counting groups, with a step H▷G whenever the spine of G lies **anywhere** in a child assigned to H, including on that child's root. In particular every directed edge gives a step. For either height an empty graph gives zero. Arbitrarily many steps can occur at h=1. A closed T always has a group since the result variable is bound.

**Ordinary result.** Suppose U ≤ V on finite closed types, allowing b:∀A.A. If h(V)=1 then q(U)≤q(V). In particular **no** S of directed height one admits Z(S) ≤ S. This covers all its programs, even when arbitrary deep mixed occurrences and private cases are allowed. Hence the full law for Z on any such S fails.

Here is the stronger property used in the proof. Let X belong to a source group G, let G▷L, and take **any** transfer on P_X. Its target slot belongs to a group H, by the [terminal walk](global-composition.md#every-terminal-uses-the-whole-path). For **each** variable Y of L there is a transfer on P_Y in a group H′ with H▷H′, at a proper descendant of that very activation.

Take the whole branch from the beginning through the pass introducing X. Form components of the actual public slot openings joined by co-occurrence at term gates, **before** adding any columns. Each component with a nonvacuous slot lies at a single activation in a single group. Two local choices used at the same gate are grouped by the child containing it. Two choices at different depths in one gate would give a directed edge into the lower one's group. Choices at incomparable activations cannot occur free together there.

In the component of the given X transfer the signed count for X is nonzero. Every transfer there has the same weight for X since the supplying side is fixed at that activation. By [conservation](global-pass-parents.md#counting-from-the-two-ends) this component has the same signed count for every member of G. Take a member whose free occurrence assigns the child containing L. Apply [the column equality (3)](global-attachments.md#a-separate-type-at-each-crossing-even-on-repeated-use) to this member and Y, with the [actual argument copies](global-attachments.md#distinguishing-actual-calls-in-3). Some column must touch the original component directly. Otherwise the component stays separate with a nonzero count and no columns. At this incident gate a member of H occurs free. The gate is in or at a child assigned to H. The column is a Y transfer strictly under that activation in this very child. Its slot is nonvacuous by the terminal walk. This proves the property. No sign assumption about other components after adding columns was used.

Start with any transfer of the first member chosen on a longest ▷ chain. Repeat the property at the selected transfer each time. The resulting strict steps prove the bound. The extra binder of Z(S) has its only child assigned to it, with **all** of S inside. Consequently q(Z(S))=1+q(S), as needed. For q(U)=0 there is no step to check.

Two steps need more work beyond h=1. A transfer might be in a component of zero count. Even for nonzero count, the incident gate need only be below the [shallowest participating group](global-pass-parents.md#common-ancestry). At the next pass the new component could rise back up through older choices. The single-activation argument avoids both difficulties at h=1.

**Countertest at h=2.** Put O=∀X.X and V=∀A.(O→A)→(Z(A)→A)→A. Then h(V)=q(V)=2. The group A reaches the group in Z(A), and contains O separately. Yet q(Z²(O))=3 and Z²(O) ≤ V by [C028](../research/claims/C028.md). For the two seed maps use the continuation unit and application at O with identity. At every finite n the encoder and decoder can change with n. Unrestricted monotonicity of q is false. This is why the preceding argument needs a constraint on the interaction of opposite transfers at different activations.

## A false numerical witness

Consider the following **abstract** substitution. No term realizing it is asserted.

    K = ∀Y.(∀W.((W→W)→Y)→Y)→Y
    S = ∀A.(∀X.((X→X)→A)→K→A)→A

    address        r    d    a    b    c    y      z    u    v    w
    terminal       A+   A−   A+   X+   X−   Y+     Y−   Y+   W+   W−
    opening        A    X                   Y      W
    σ              y    z    u    v    w    abcdy  z    u    v    w

Addresses are in pre-order. The initial words are rdy and z. Use singleton paths A↦Y, X↦W, Y↦Y and W↦W. All Q entries vanish except Q(y,A)=Q(y,X)=1. The signed and unsigned tests (1) hold. The words grow linearly, and the new pairs always leave the component of y in the address graph.

For the counts, allocate b,c of every new abcd to the original X opening at d of the initial rdy. Its contribution z(a) in (3) for K=1 is one at y only (here K denotes the epoch cutoff). On the even clocks there is one pair for this X at epoch one and two at every later epoch. Indeed there are now two y's, including the image of r. At each lift of a pair use the indicated W receiving that copy of X, contributing v,w. The pairs persist since v,w are fixed. Thus there are n distinct birth epochs at epoch n>0 even though M is deterministic. The other old pair a,d uses the initial A. These are compatible counts in (2)–(4), without an assertion that actual typed closures can have these references.

The column test already rejects this substitution. Apply it to A,Y of the **residual S**, at the pass of r. At this prefix the only transfer of A is the new y in σ(r). All gates of its activation that mention Y are below it, and K is closed. There has been no deeper activation under this new y. The single column for Y is the new y in σ(y), at the same depth. It cannot touch this component. The count would be one with no column. Observe that this particular failure occurs at h(S)=2. No general height-two bound is inferred.

## Evidence and open question

On a299a6d with these additions, Python 3.13.13, run `python3 -B experiments/global-projection/transfer_matrix.py` (SHA-256 `4082eed718c2b19c821cf441c4e1bd6ff814d258ad4e7a5b3467c6b9ccd4b1a5`). The direct words and pair propagation passed on both parities through epoch 64. An initial prediction of just one occurrence of y at positive epochs missed σ(r). Checking all 10,180 closed types through ten nodes gave 10,114 at height one, of which 1,560 have q≥2. These are raw counts with vacuous slots permitted and no filtering for previous exclusions. The check verifies h≤q and the effect of Z. It does not test the games. The 13 open checks used 663 cached contractions against 20,000. They cover the stated countertest, an iterator at four layers, three successive transfer edges with pending eliminations and both reader controls. Joint and Binary with their own payloads each give (h,q)=(3,4) on both sides. `python3 scripts/check.py --experiments` passed (35 tests, E001–E004, formal checks not run).

**Lean question.** Given a progression of uses, simultaneous lifting and a period for the written slot after a preperiod, does the stated count with distinct birth epochs hold also between successive uses?

**Pass.** From formal/ with Lean v4.33.1, one thread, `lake env lean --stdin`. The first attempt needed reduction of the displayed functions before the final arithmetic. The accepted theorem `Birth17.simultaneous` uses propext and Quot.sound. Interpret use at an epoch as both signs for a persistent assignment with the indicated birth and slot. The period l must already be common to the progression and the slot. The hypotheses include the lifting result. This checks the count alone.

<details>
<summary>Lean input</summary>

```lean
import Init
namespace Birth17
variable {Slot : Type}
theorem simultaneous (n t a l b : Nat) (hl : 0 < l)
    (ha : a+b ≤ n)
    (use : Nat → Slot → Nat → Prop) (path : Nat → Slot)
    (period : ∀ h, b ≤ h → path (h+l) = path h)
    (lift : ∀ i h, use (t+h) (path h) (a+l*i+h)) :
    ∃ (s : Slot) (birth : Nat → Nat),
      (∀ i, i ≤ (n-(a+b))/l → use (birth i) s n) ∧
      (∀ i j, i < j → j ≤ (n-(a+b))/l → birth j < birth i) := by
  have room (i : Nat) (hi : i ≤ (n-(a+b))/l) : l*i ≤ n-(a+b) := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hl).mp hi
  have repeatPath (h i : Nat) (hh : b ≤ h) : path (h+l*i) = path h := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,period _ (by omega),ih]
  refine ⟨path (n-a),fun i => t+(n-a-l*i),?_,?_⟩
  · intro i hi
    have := room i hi
    let h := n-a-l*i
    have eq : path (n-a) = path h := by
      have e := repeatPath h i (by unfold h; omega)
      rwa [show h+l*i = n-a by unfold h; omega] at e
    have u := lift i h
    rw [show a+l*i+h = n by unfold h; omega,← eq] at u
    exact u
  · intro i j e hj
    dsimp
    have := room j hj
    have := Nat.mul_lt_mul_of_pos_left e hl
    omega
#print axioms simultaneous
end Birth17
```
</details>

Independent review checked the fixed earlier references at repeated blocks, the progression argument, and the height-one proof and suggested the O countertest. These general System F arguments are ordinary proofs dependent on the cited traversal and comparison lemmas. **TLCA 17 remains open.** Can a component with nonzero count attach to a later group exclusively through transfers in components of count zero, and if so which earlier public assignments are needed to connect them?
