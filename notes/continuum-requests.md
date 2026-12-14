# Can a single graph cover every exceptional relation?

14 December 2026 · 17-ARBITRARY · A109 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7695382948)

## Route before implementation

Try to go beyond [C103](../research/claims/C103.md) at positive binders. Keep the open H split and arbitrary finite closed T. Mark the type variables introduced on the result spine of T as fixed. For each positive binder ∀Z.S away from that spine try to permit either a body negative in Z, or a body in which every domain E on its result path has one of two forms.

* Z has only negative occurrences in E.
* E ends in Z. All domains along the result path of E have free variables only among the fixed variables and the earlier local universals of E on this path. In particular they are independent of Z and of intervening off-spine binders. Permit arbitrary closed domains, relevant outer variables and internal universal inputs.

Examples of the latter are Z, P Z, Bool→Z, and A→Z for a fixed A. The simple endofunction Z→Z need not survive the new proof. A successful comparison would be complementary to the staged one.

### A menu with many deletions

Use static row semantics with one main coordinate, one signature slot and one flag slot for every r in an index set R of the cardinality of the continuum. Every row of graphs acts coordinatewise and candidates need only contain the bottom row. Retain the two unrestricted labels O and I as in C103 and prove the same reflection and exact request by excluding a whole row. No stages are needed. Choose closed graphs in(r), out(r), both families injective, with disjoint markers. They can store a closed graph in a record. A fixed continuous operation sends in(r) to out(r) and everything else used in the main coordinate to bottom. Check the graph by hand, including monotonicity where the keys are incomparable.

Let Bᵣ have main graph in(r), a source flag at r and bottom elsewhere. Let Cᵣ have main graph out(r), a target flag at r and bottom elsewhere. Let D(K,L) have bottom main graph, nonbottom bit codes in all signature slots describing K ⊆ R, and an alarm flag at exactly the positions in L ⊆ R. Distinguish all three flag values by independent structural keys.

For J ⊆ S ⊆ R let V(S,J) consist exactly of

    bottom
    Bᵣ for r ∈ S
    Cᵣ for r ∈ J
    D(K,L) when K ≠ S or S is not a subset of L.

At private c allow all V(S,J) and total. In policy U_S delete just V(S,S), retaining V(S,S minus {r}) for any r ∈ S. This changes a full relation by precisely the one Cᵣ. At a separate private b permit exactly the candidates containing bottom and one selected row e(x_S) defined below. These choices are independent of the policy interpretation since e and x_S are fixed raw rows. Other tags are unrestricted.

### One trial for every subset

At answer tag c let x_S[A]s return D(S,L), with an alarm at r exactly if the flag coordinate at r of the following expression contains the target key.

    s[O] ⊥ (λ_.Bᵣ) ⊥

At other legal tags return bottom. Each coordinate is a continuous graph. It uses only its own inputs. At a passing handler for V(S,J), every call with r ∈ S is legal. If J misses r, no possible result can show the target key there. Thus a complete alarm is impossible. At V(S',J') with S' different from S the signature automatically passes. This should prove that x_S passes H(T) in U_S. At V(S,S) the handler applying its second map at bottom and translating Bᵣ to Cᵣ passes, yet every required flag lights, contradicting the test at c. For S empty the same rejection is automatic. A single request at b with the identity first map and bottom reader now forces a single row passing T after every deletion and failing before deletion.

### One failure and a diagonal argument

Retain the actual failing outer-spine test before choosing S. This fixes all earlier spine assignments and finitely many choices to avoid deleting. For a domain E of the second form and main graph h, collect the r such that some full-policy test of E on the result path of h leads to main output out(r). Quantify over all legal local tags, candidates and good passing term inputs. This set depends on the fixed spine assignment but not on Z or any other varying outer assignment, by the independence requirement. For fixed assignments there are at most continuum many such sets and finite unions. Choose S outside this family and the finitely many forbidden choices. Try to implement this by taking R to encode finite lists of type syntax and closed main graphs and using diagonalization instead of cardinal arithmetic.

At a missing V(S,S) case, retain a single failed path in the binder body. Every actual argument of the second form can produce only out(r) with r ∈ S, whenever it produces an output code at all. The finite union of their index sets must omit some r ∈ S. Those same arguments therefore still pass after removing Cᵣ. Negative domains survive by variance. A terminal failure survives by shrinking. Restore in the full interpretation after moving the body at every common candidate. A wholly negative body uses total. This should contradict passage after every deletion. Test quantifier order, legal choices at private labels, bottom and empty cases, and whether a free varying outer assignment can invalidate the counting argument.

### Proposed controls

Try Q(A) = ∀B.(B→A)→(A→B)→A, L(A) = ∀X.(X→Q(A))→P X→A, T₀ = ∀A.L(A)→A. At B the new test permits A→B and both C103 exclusions miss T₀. Check inhabited program types. Inspect the actual Joint and Binary first map slots and the failure of the other argument in each package. Try a second test with an outer variable that is not fixed. The translation Bᵣ to Cᵣ is itself an endomorphism that loses admissibility under a single removal. Do not infer passage for arbitrary higher-order arguments.

### Refinement before the trial

A distinction between the two main codes is unnecessary. Use the same nonbottom injective record out(r) for Bᵣ and Cᵣ, and identity at the main coordinate. Send both the source and target flags to the target flag, all alarm flags to bottom and erase every signature coordinate. Thus Bᵣ and Cᵣ both go to Cᵣ. For counting, allow all closed graphs as indices. Encode the finite lists by nested records. Retain the initial assignments separately at every visited point on the outer spine and combine the forbidden families by disjoint injections into the same index type.

## Checked result

[C105](../research/claims/C105.md) proves the planned exclusion with the refined main coordinate.

### One row sensitive to every deletion

Work with the [relation](../formal/FrontierResearch/ContinuumRequests/Relation.lean) on arbitrary rows, with one main coordinate and a bit and flag for every closed graph r. No definability of these graphs is required. Applications act pointwise. Candidates contain the bottom row. Arrow inputs range over rows of closed graphs passing the domain. A universal tests every closed type tag and every candidate allowed at it. Use the C103 marking at O = ∀X.X. Nonvariable type operands other than the literal O become I = ∀X.X→X. Both tags admit all candidates. The open βη inverse is preserved by [the split argument](../formal/FrontierResearch/StagedRequests/Split.lean), separately at each coordinate. This does not assume a marking theorem for arbitrary untyped equations.

Let e,d be the closed programs of a split H(T) ≤ T. Write E for pointwise application of the marked e. For any row x of closed graphs, E x passes T iff x passes H(T). One direction uses typing of e. The other uses d and the inverse on a variable. At a closed tag b take

    h[A] s = s[b] id ⊥ ⊥.

Then [E h passes T](../formal/FrontierResearch/ContinuumRequests/Request.lean) iff some candidate at b has every good member passing T. A good row means every graph is entailment closed in the model. Sufficiency is direct. Otherwise test at O with the answer forbidding just the record of the four displayed arguments. The recording handler passes since any forbidden record would supply such a candidate. It returns the forbidden value at h.

Take b,c to be the selectors with two and three arguments. At c allow total and all [V(S,J)](../formal/FrontierResearch/ContinuumRequests/Menu.lean) of the plan, for J ⊆ S ⊆ R, where R consists of all closed graphs. The same injective nonempty main code is used for Bᵣ and Cᵣ, distinguished by flags at r. A signal D(K,L) has bottom main graph, one of two nonbottom codes at each bit according to K, and a separate alarm code at the flags in L. It passes V(S,J) just when K differs from S or S is not contained in L. The signature is visible even when empty. Write Uₛ for deletion of V(S,S) at c only, and W for the undeleted policy.

For each S let the [trial](../formal/FrontierResearch/ContinuumRequests/Trial.lean) xₛ be the row from the plan. At c it emits D(S,L). A handler puts r in L exactly when

    s[O] ⊥ (λ_.Bᵣ) ⊥

shows the target key at flag r. Each coordinate uses only local arguments and a finite observation for each output token. At other tags the trial returns bottom.

* In Uₛ, at V(S,J) with J strictly smaller, every r in S gives a legal call. Only the row Cᵣ can exhibit the requested key, so r in S outside J cannot be in L. A different signature passes without any alarm restriction, and total accepts everything. Thus xₛ passes H(T).
* In W, use V(S,S) and the [handler](../formal/FrontierResearch/ContinuumRequests/Handler.lean) applying the second map at bottom and then translating. It sends Bᵣ and Cᵣ to Cᵣ, bottom and every signal to bottom. The handler passes, but all required alarms light. The trial fails. This includes S empty.

At b let the choices in both policies be exactly the candidates {bottom, E xₛ}, one for each S. At other tags impose no restriction. There is no circularity. The rows E xₛ are raw graph values fixed before any type is interpreted. By [the two equivalences](../formal/FrontierResearch/ContinuumRequests/Witness.lean) the **same** E h passes T in every Uₛ and fails in W.

### What can detect so many deletions?

Suppose E h fails in W. Follow one failed test down the result path of T. At each universal keep the actual candidate. It rules out at most one deletion, since Cᵣ identifies the subset in V(S,S). At each arrow fix the assignment σ of types on the path so far, independently of the eventual deletion. To preserve failure it suffices to transfer this one passing argument from W to Uₛ.

Within that domain propagate transfer with reversed direction at each arrow input. A positive universal of T off its result path needs passage from Uₛ to W. First transfer the common cases of its body to W. Only a test at c with V(S,S) may be missing. If its body is negative in the bound variable Z, total suffices by variance. Otherwise try to preserve a single failed path in its body, this time **entirely in W**, when V(S,S) is replaced by V(S,S minus {r}). A failed terminal result stays failed by inclusion. A domain negative in Z remains passed by variance.

Consider another actual argument f at a domain F ending in Z, whose own result-path inputs involve only variables bound within F and the variables fixed at σ. For the [projection](../formal/FrontierResearch/ContinuumRequests/Projection.lean) use the main graph of f. Vary the local choices in F over every legal tag, candidate and good passing input in W. Collect r whenever the final main output is out(r). The collection is determined by F, the number of intervening universals, σ and that main graph. Replacing all intervening choices by total changes no input test. This includes intervening universals **inside** the body after Z is bound but before F is reached. A passing f has its collection contained in S. If r is absent, f still passes at the smaller candidate, since Cᵣ cannot occur as a result.

A [failed path](../formal/FrontierResearch/ContinuumRequests/Transfer.lean) yields a finite list of such collections. Any r in S outside their union would preserve the failure at one common retained choice. Therefore the union must equal S. This argument takes actual arguments from the failure, which can depend on S. Only the **family of possible unions** has to be fixed beforehand.

The [counting proof](../formal/FrontierResearch/ContinuumRequests/Counting.lean) codes finite lists of syntax, depth and closed main graph into a single closed graph by nested records with bottom terminator. Thus for a fixed σ the possible unions are covered by a partial function on R. No countability of predicates or assignments is asserted. At the outer path combine finitely many such families and singletons by disjoint injections into R. A partial function f on R misses the set of all r with no defined f(r) containing r. Hence [some deletion preserves failure](../formal/FrontierResearch/ContinuumRequests/Boundary.lean), a contradiction.

### Controls and the remaining obstruction

The proposed T₀ [works as a control](../formal/FrontierResearch/ContinuumRequests/Controls.lean). The program types are inhabited. The constructor can extract the first available child via the first map at the I projection. The recursor at Y can ignore the step and use

    t[Y] (ΛX.λf p.(f (p[I] id))[Y] id id).

Neither C103 exclusion applies. In Q(A) the domain A→B is independent of everything varying except its final B. The new exclusion applies. Conversely an endomorphism B→B has a dependent input. Translation itself preserves V(S,S) but after deleting Cᵣ it sends Bᵣ to the missing row. The staged comparison and this comparison have different scopes.

One cannot simply let the earlier assignment vary. In ∀Z.(A→Z)→Z, choose A = V(S,S) **after** S is specified. At c return D(S,L), testing f Bᵣ for the target flag. In Uₛ all calls for r in S are legal at matching signatures, and a missing target keeps the signal admissible. In W translation is legal at the full relation and lights every required alarm. At other tags use bottom. This is an ordinary counterexample to uniform local transfer, with a different assignment for each S.

For both actual recovery and iteration packages the obstruction is more specific. Write F for the quantified or Boolean reader, K(B) = ∀X.(X→B)→F X→B and L(B) = F B→(K(B)→B)→B. Set

    k[X] f p = translate (f ⊥)           l p g = g k.

[One good row l](../formal/FrontierResearch/ContinuumRequests/Field.lean) passes L at V(S,S) for both readers. Whenever r belongs to S, test after deleting Cᵣ with g(k') = k'[O] (λ_.Bᵣ) ⊥. This g passes and l returns the missing Cᵣ. Thus no single deletion preserves even this one argument. The split and iteration equations on both original constructors are unchanged.

Both examples can store the trial handler because it ignores the first map. The next question is whether a test can force that map to exclude a choice that the payload and recursive map together cannot exclude. The original problem remains open.
