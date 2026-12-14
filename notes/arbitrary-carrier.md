# A single answer test at arbitrary carriers

14 December 2026 · 17-ARBITRARY · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105) · Base b8739ebe0adbfd378c63726c5ce5ef104b20ec79

## Route before formalization

Fix any closed finite carrier T, closed terms C : P T → T and R : ∀Y.(∀X.(X→T)→(X→Y)→P X→Y)→T→Y, and P X = ∀Z.Z→X. Use the full [open rule](../sources/mendler.md) with independent variables Y, g and p.

    R[Y] g (C p) =βη g[T] id (R[Y] g) p

[C097](../research/claims/C097.md) forces the first map to answer a trial at one carrier. Try to remove the package grammar entirely by using the payload in [C070](../research/claims/C070.md). For one fixed answer predicate, let the free step record a proposed type, payload and constructor output as well as the four actual arguments. Reject a record exactly when the codes and payloads match, the first map is identity and the recorded recursive call on the proposed output returns this record. Store the proposal in the step, so the same answer test works even when the proposal varies. Check that no untyped graph comparison occurs in a program.

Use the structural model at every permitted type application, including proper substitutions. Pack any countable sequence of passing T values into a single graph of type P T by returning its nth value at the nth private code, ignoring the term argument. Seek an allowed predicate Q on the exact T code containing the sequence but omitting the actual output. Identity should give inclusion in T. Diagonalize against countably many proposed upper bounds on such proper subpredicates. Repeat without the first map and locate the lost implication at the recovery and iteration controls. The decisive issue is whether one can justify all substitutions with a bound only on the predicates lying inside T.

## Result

The [countable obstruction](../research/claims/C099.md) holds conditionally for every T. It gives one way to test whether a proposed policy can settle a representation. The construction of such policies for all T is open. The stronger test at the **specific output** matters even on the two controls below.

### Interpretation and assumptions

Use the [structural interpretation](../formal/FrontierResearch/Diagonal/Policy.lean) and the original graph interpretation of [conversion](../formal/FrontierResearch/Diagonal/Sound.lean). Graphs here are sets of tokens. A closed graph is closed under entailment. It need not denote a program. A candidate is any predicate on graphs containing bottom, the empty graph. A policy W permits candidates at structural type codes. At an arrow test every closed passing input. At a universal test every closed type i with every permitted candidate Q at i, supplying code(i) as argument and Q for the bound variable. Write J(T) for the closed graphs passing T. Membership in a candidate alone does not imply closedness.

The two [Ready](../formal/FrontierResearch/ArbitraryCarrier/Reader.lean) hypotheses are as follows.

* For every assignment of legal closed types to variables and candidates permitted at those types, the interpretation of **each** type expression is permitted at its substituted code. This is [accepts W W](../formal/FrontierResearch/ProperSubtree/Policy.lean) with no rigidity assumption. In particular it includes matches by a nonliteral compound expression.
* At one legal answer tag other(T) admit the single predicate Y below. The tag is ∀X.X unless that is T, in which case it is ∀X.X→X. The predicate is the same for every code, policy and pair of terms.

This suffices for semantic typing of the two programs. It also supplies a permitted choice at every closed code, by applying the first hypothesis to its literal syntax. No condition on the set of closed subtrees is needed.

### The single answer

For graphs x, u, j, t, s write E(s,t,j,u,x) for the [record](../formal/FrontierResearch/ArbitraryCarrier/Record.lean) with fields t,j,u and the pair (s,x). Store a proposal s = (code(N),(p,w)). The fixed predicate Y rejects y just if for **some** N,p,w,u

    y = E((code(N),(p,w)), code(N), id, u, p)    and    u w = y.

Every record is nonempty, so Y contains bottom. The stored proposal and the actual arguments are separate. Take the semantic step g(t,j,u,x) = E(s,t,j,u,x). Packing has finite support for each output token, and this is a closed graph for a closed s. The comparisons above belong to Y alone. Injectivity of the pairs and keys shows that rejection at this g forces t = code(N), j = id, x = p and u w = g(t,j,u,x).

Now take any closed p such that w = C p belongs to J(T), store N = T and put r = R[other(T)] g. By the [interpreted open law](../formal/FrontierResearch/ArbitraryCarrier/Cut.lean),

    r w = E(s,code(T),id,r,p).

Thus r w fails Y. R passes its type and w passes T, so g must fail a step test. Take its witnesses. By rejection the candidate Q of the test is permitted at T, the supplied payload is exactly p and the first map is identity. Its typing gives Q ⊆ J(T) **on closed graphs**. Moreover u maps closed members of Q into Y, yet u w fails Y. Hence w is absent from Q. The witness u need not equal r. The argument does not assume this equality.

For iteration delete the first map, placing a dummy identity in the record. The same rejection forces the same payload and the same omission. There is now no reason for Q to be inside J(T). The two extraction lemmas allow an arbitrary payload expression under the result and hidden type binders.

### Simultaneous replies and diagonal

For i starting at zero, take Lᵢ = ∀Z.Z→⋯→Z with i arguments of type Z. The types are distinct. For a sequence xᵢ in J(T) take the closed graph

    p[t] z = union of xᵢ for which t contains key(Lᵢ).

No test for absence occurs. For each output token one key suffices. On an exact structural tag this returns xᵢ at Lᵢ and bottom on every other tag. Thus p passes P(T) and C p passes T. Test the payload in the extracted step at Lᵢ, with any available candidate and bottom as term input. This puts xᵢ in Q for every i. In particular, the omission at the parent C p is strict, even if the sequence repeats, is constantly bottom or contains semantically undefinable graphs.

Suppose Aᵢ are any predicates, each missing some member of J(T). Choose one such xᵢ for each i. No Aᵢ covers the trace Q ∩ J(T) just obtained. Thus no countable family of proper subsets of J(T) covers all proper inside choices by inclusion in the sense of [dominates](../formal/FrontierResearch/ArbitraryCarrier/Countable.lean). Proper means missing a member of J(T). Aᵢ may contain outsiders and need not be candidates. For iteration the trace cannot be bounded if one considers **all** permitted proper choices. If only the inside choices are bounded, iteration has to use an outsider on some such reader.

### Actual controls and a failed converse

* The unrestricted policy is ready at every T. The [exact bottom-type policy](../formal/FrontierResearch/ProperSubtree/Both.lean) is ready at ∀X.X and has no proper choices there. Constantly empty Aᵢ work since bottom passes. This tests compatibility of the semantic hypotheses.
* Use [Joint](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean) and [Binary](../research/claims/C062.md). Each has open recovery and iteration with one constructor. Use the unary policies of [C064](../research/claims/C064.md) and [C063](../research/claims/C063.md) respectively. The latter includes the repair at the Boolean subtree. At the bottom payload an iteration witness exists. Every permitted Q omitting that constructor output contains a pulse whose own tag detects a forbidden value. Hence every such Q has a closed member outside J(T). This checks the lost implication on actual programs. It uses no unreviewed exclusion for all Binary constructors.
* Even a bound on inside choices fails for this Joint policy. More generally, suppose an iterator works for P and some v in J(T) has the property that **all** candidates containing v are permitted at T. Prepend v to the sequence chosen in the diagonal. Intersect the resulting Q with J(T). The intersection is still permitted, still omits the parent and still defeats every Aᵢ. [The Lean proof](../formal/FrontierResearch/ArbitraryCarrier/Limit.lean) takes v to be the bottom-input output at Joint. The omitted parent of the longer sequence cannot be v. This explains why the countable criterion alone misses a failure detected by the prescribed omission.

The [original family lemma](../research/claims/C070.md) lets one prescribe an arbitrary set of payloads with an answer depending on the set and the recursor. Here one predicate suffices for all individual payloads, including every countable reader. The simultaneous conclusion concerns the replies of **one** reader. It does not assert omission at every possible parent of those replies.

**Next question.** For each putative full solution, can one select a policy and one passing output whose precise required omission is impossible inside J(T), while allowing witnesses outside for iteration? Mere abundance of proper inside choices cannot answer this.
