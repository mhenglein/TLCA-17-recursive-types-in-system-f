# How many dependent choices can a finite carrier express?

14 December 2026 · 17-ARBITRARY · A112 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7697445189) · Base fddc8ce1d42a2ee1217754af5580f03dbcec8064

## Route before implementation

[C107](../research/claims/C107.md) rules out reducing the interpretation of a proposed carrier to the union or intersection at any one label in the tested policy. Try to obtain a sharper bound without naming the carrier in the policy. Seek a reduction from **all** formulas of the form ∀A ∃B φ(A,B,z), quantifying over predicates on closed graphs with a first-order matrix φ and graph parameters z. A first-order predicate here may quantify over graphs. It may use application, syntax codes, finite records and fixed graph parameters. No predicate for truth, type interpretation or membership of the carrier is to be assumed. Show that the interpretation of every carrier for H lies outside the dual class. Check the precise boundary on both recovery and iteration packages and on the raw least predicate.

### Force the inner choice to remember the outer one

At a fresh answer label a admit a candidate U(A) for each predicate A. Include bottom and signed records P(x,i) for each x with the unique Boolean i giving membership in A. At another fresh label b admit certificates X with a prompt z, a complete signed prediction of A, some predicate B, and evidence for φ(A,B,z). Use disjoint fields. Admit the total candidate at b as well, to make the union trivial. A first map in the second slot extracts the signed records and returns bottom elsewhere. It must map the entire candidate X into U(A). This forces equality of the prediction with A and excludes total. The reader p(z) is constant at the prompt. It passes exactly for the correct prompt on certificates.

At answer a try the graph h(z)[a]s = s[b] ⊥ f p(z), bottom elsewhere. Let U(A) exclude the exact records (z,b,f,p(z)) for every prompt z. Use a handler recording z, the hidden tag and the two inputs, ignoring the first map. It passes if no certificate supports these inputs, and the graph then fails at this handler. If there is a certificate, every passing handler admits the graph on those inputs. Thus H(U) tests ∀A ∃B φ(A,B,z) regardless of U. Apply the split and [the fixed point](../formal/FrontierResearch/MenuDiagonal/Loop.lean) of the graph reduction for a purported definition of the complement of the carrier. Prove the matching reduction at both packages using the actual common extra field L and the same certificate menu. Verify separate upper bounds including Boolean inputs.


### Test the hierarchy, including the exact logical cost

Take a universal family of prompts. A certificate supplies its own first-order satisfaction table for the indicated formula and subformulas. Its local Tarski conditions must be first-order when the certificate predicate is supplied as a parameter. This dispenses with a universal first-order truth predicate. Make syntax well-formedness, assignments, empty tuples, quantification, the coding of finite graph lists, the three different kinds of parameters and prompts explicit. The definition of the menu should be independent of the interpretation of the tested type. The only dependence on the programs is through the choice of fresh labels. Check closure under graph quantification by coding families of predicates.

For k ≥ 2 try the following body.

    B₀(Z)     = P Z
    Bₘ₊₁(Z)   = ∀X.(X→Z)→Bₘ(X)→Z
    Fₖ(T)     = ∀A.(∀X.(X→T)→(X→A)→Bₖ₋₂(X)→A)→A

F₂ = H. Use k labels for a sequence of cumulative signed tables. Each arrow X→Z tests that a longer table extends its prefix. At each further negative universal force one more application recorded on the preceding label. Each step in the recursion should take the complement of an existential over compatible extensions. Choose the sign of the final certificate accordingly. Check optimality on the semantic least predicate and on representations that could use larger types. Do not exchange “for every bound, some body” with “one body for every bound”. An exclusion with a growing body alone does not answer TLCA 17.

### Further test

Can a fixed body gain arbitrary predicate depth by reusing a representation or by exploiting the typed maps? First test the least predicate of [C107](../research/claims/C107.md). For a monotone formula positive in a predicate, quantify over all its pre-fixed sets. Count the quantifiers carefully before interpreting iteration as a strict increase. If that test blocks the route, examine how the actual graph of a typed program would have to carry a choice to a dependent test.

### Simplification before formalization

Use identity itself for the map between candidates. Read the sequence backwards from the terminal certificate at label b₀. At the other labels bᵣ keep all prompts, both signed records at any slot still undecided, and exactly the correct sign at assigned slots. Predicting a further predicate can only shrink this set. In a disjoint region keep the same set of allowed application records at all intermediate stages. At level r let the prohibited records be

    (r,z,bᵣ₋₁,id,pᵣ₋₁(z))       for every z.

Here p₀(z) copies the prompt and pᵣ(z)[X] f q records (r,z,X,f,q) for r positive. The recording handler at the outer level drops the additional first map. In the terminal candidates store only a single prompt and complete signed data, including the final witness with any needed auxiliary table folded into it. Identity now tests agreement of the assigned prefix. Ensure all intermediate candidates omit a fixed value so total can never be selected. The marker at the outside of each record is fixed before forming its payload to avoid a circular definition. Check this recurrence for k = 2 and k = 3 before taking arbitrary k.

Use one infinite sequence of private labels bᵣ, with bᵣ the selector having d+r+1 arguments for a fixed d larger than the operand widths. A complete assignment A has one predicate Aᵢ on closed graphs per natural i. At bᵣ the rows with indices at least r are fixed, those below r undetermined. The terminal relation K(A,z) is arbitrary in the Lean reduction. For the logical application it must be first-order, with the satisfaction table folded into A₀. At the outermost label the tail of still higher indices is harmless for formulas ignoring them. Thus the same policy can be tested at any finite depth. A witness for an inner choice must agree with the **entire tail** already fixed.

## Result and scope

[C108](../research/claims/C108.md) gives a necessary condition on the shape of **arbitrary finite representations**, one for each k ≥ 2. Read a path in T from the root down through either side of an arrow or through a universal. A binder is positive if the path to it enters an even number of arrow domains.

**Some path in any representation for Fₖ must contain, in order, k universal binders with signs +, −, +, −, …**. Other nodes may intervene. This holds under any of the following hypotheses, with closed typed programs and open equations.

* Full Mendler recursion for Fₖ.
* Mendler iteration for Fₖ, with the first map absent.
* A split Fₖ(T) ≤ T.

It follows that no uniform bound on this depth can suffice over all the Fₖ. The quantifier order matters. Each k has its own body. This does **not** exclude every T at any single body. The need for this depth also follows already from iteration, which is available for each body.

[Lean](../formal/FrontierResearch/PredicateChoices/Diagonal.lean) checks the reduction and the diagonal obstruction for **any matrix**, along with the controls. The passage from that theorem to the syntactic bound uses an ordinary proof about first-order definitions and predicate quantification given below. The latter and the resulting applications to finite syntax are outside Lean.

### Checked reduction

In [Body](../formal/FrontierResearch/PredicateChoices/Body.lean), the index m counts the additional operations after H, so F m is Fₘ₊₂ in the notation of this note. The recursive parameter occurs once under two arrow domains. Substitution for it gives the stated constructor input and the open step payload is F m applied to variable zero. At m = 0 this is literally H.

Use the structural [graph semantics of C100](carrier-amplification.md#which-choices-can-change). Let G be the set of closed graphs. Use ℕ-indexed tables A of predicates on G. Fix any matrix K(A,z), z ∈ G, and a number d at least the maximum operand width of either program. Let bᵣ be the selector with d+r+2 arguments. Then the chosen [policy](../formal/FrontierResearch/PredicateChoices/Policy.lean) is unrestricted away from those labels, in particular at O and I. The following are its exact menus.

* At bᵣ, r ≥ 1, take Uᵣ(A) for all tables A. This candidate excludes the bad records below. At a signed record (i,x,bit), if i ≥ r require the bit to be the actual truth value of Aᵢ(x). At i < r both bits pass. All other graphs pass.
* At b₀ take total and every terminal candidate V(A,z) with K(A,z). It is U₀(A) restricted on prompt records to precisely prompt(z). Here z is an arbitrary closed graph.
* All markers are [disjoint and injective](../formal/FrontierResearch/PredicateChoices/Record.lean). A header code makes the record nonempty. The definitions allow arbitrary graphs as fields where indicated, but the signed data and prohibited records use closed parameters. Bottom is never lost.

For each z put

    p₀(z)[D] x     = prompt(z)
    pᵣ₊₁(z)[X] f q = record(r,z,X,f,q)
    bad(r,z)       = record(r,z,bᵣ,id,pᵣ(z)).

All U candidates exclude **all** these bad records, including ones with other indices. The number r in a record determines its required tag and payload. These tests are on whole graphs. No term performs the comparisons. The [payload graphs](../formal/FrontierResearch/PredicateChoices/Payload.lean) exist with positive finite dependence on z.

Write A ≡ᵣ L for agreement at each index i ≥ r over all of G. Then for i ≤ r the identity maps Uᵢ(L) into Uᵣ(A) precisely when A ≡ᵣ L. It maps V(L,z) into Uᵣ(A) under exactly the same condition. To see necessity use the correct signed record for each fixed i and each x. For sufficiency all record exclusions are shared and the source already imposes every required signed constraint. Total never maps into an intermediate candidate since it contains a closed bad record. These comparisons concern [closed members only](../formal/FrontierResearch/PredicateChoices/Menu.lean).

Define Wᵣ(A,z) recursively, using W here only for this predicate.

    W₀(A,z)   ⇔ ∃L. A ≡₁ L ∧ K(L,z)
    Wᵣ₊₁(A,z) ⇔ ∃L. A ≡ᵣ₊₂ L ∧ ¬Wᵣ(L,z)
    Dₘ(z)     ⇔ ∀A. Wₘ(A,z)

[Choices](../formal/FrontierResearch/PredicateChoices/Choices.lean) identifies Wᵣ(A,z) with the existence at bᵣ of a predicate X mapped by identity into Uᵣ₊₁(A), with pᵣ(z) passing Bᵣ(X). At zero, test the reader at O on bottom to recover its exact prompt. Total cannot be used. At a successor choose Uᵣ₊₁(L). A failed test of pᵣ₊₁(z) requires the **exact** bad record, so its arguments are bᵣ, identity and pᵣ(z). Thus the payload passes if and only if there is no legal such call. This is the negation in the recurrence.

[Prefix](../formal/FrontierResearch/PredicateChoices/Prefix.lean) checks the equivalent form with a single new predicate at each move. At Wᵣ one can change just row r, leaving all the earlier rows, and even the currently irrelevant lower rows, intact. Only rows above r affect the value of Wᵣ before this move.

For arbitrary carrier predicate or type, use the graph hₘ(z) giving bottom except at answer bₘ₊₁, where

    hₘ(z)[bₘ₊₁] s = s[bₘ] ⊥ id pₘ(z).

Its membership in Fₘ₊₂ is [equivalent to Dₘ(z)](../formal/FrontierResearch/PredicateChoices/Query.lean). At each answer Uₘ₊₁(A) a supporting X makes the indicated call legal. If none exists, a handler ignoring the first map and recording (m,z,X,f,q) passes. Returning a prohibited record would supply exactly such an X. The trial then returns the prohibited record. This also explains why using an arbitrary first map into the carrier is unnecessary in this calculation.

### The program hypothesis

Write J for interpretation at the proposed T. With C the actual constructor or encoder, the [transfer theorem](../formal/FrontierResearch/PredicateChoices/Program.lean) proves

    J(C hₘ(z)) ⇔ Dₘ(z).

The forward direction uses the [C099 omission proofs](../formal/FrontierResearch/ArbitraryCarrier/Cut.lean) for full recursion and iteration. A passing output forces passage of the actual input at the payload with **some** candidate for X, by the equation at a recording step. The test hₘ(z) has exactly the same condition for all X. No containment of that X inside T is used. For a split, directly apply the decoder to the encoded graph. In all three cases the reverse direction is constructor typing. Although the terminal menus are special, every actual operand is valid by the width and rigidity argument for C100. The answer needed for the omission is permitted, including when T is O. The open equations hold on all closed graphs in the raw interpretation.

Now for any closed graph f take a raw fixed point of x ↦ C hₘ(f x) as in [C107](menu-diagonal.md#single-graphs-both-signs). There must be a closed x such that J(x) iff Dₘ(f x). Thus no such f reduces **the complement** of J to Dₘ. The policy used in this statement may depend on K and the operand bound d. The proof does not first decide J and insert it at a label.

## From the diagonal to a syntax bound

The following is ordinary set theory with choice. No algorithm for evaluating a set quantifier is used.

### Language and classes

Use a fixed finite first-order relational language on G. Include equality, application, bottom, pairing by [pack](../formal/FrontierResearch/Halving/Pack.lean), the marked copy of ℕ, elementary arithmetic on that copy, and coding of finite types with the closedness test, the selector constructor and the graph of the structural code operation. A function mentioned here can be replaced by its graph relation. The natural numbers are represented by the distinct structural codes of the selectors with that many arguments. All finite syntax below has an ordinary numerical coding. Include relations for reading the format, immediate subformulas, variable indices and other fields of a finite formula on the marked naturals. One can reserve a finite number of relation symbols for these operations, fix the grammar, then interpret the symbols by the parsing operations on **strings**. They never check the truth of a formula. There is no predicate for J, K or satisfaction in this language.

Allow finitely many graph parameters. Write Π[k] for predicates expressible by k alternating blocks of unary predicate quantifiers over **all** subsets of G starting universally, followed by a first-order formula. For Σ[k] start existentially. Use a first-order formula for k = 0. A displayed predicate argument, such as a candidate Q in a membership test, can be a free predicate of a relative definition. The lower bound for J itself permits **no free predicate parameters**.

Several elementary closure facts are useful.

1. Pairing is injective. Sections of one predicate code any finite tuple of predicates, or families indexed by a graph. Relations of finite arity can be coded in the same way. A table on ℕ × G can be treated as one predicate. Quantifying over all codes of tables gives all tables.
2. For each k the class is closed under both first-order quantifiers. For instance, to put a formula ∀x ∃Q ψ(x,Q) in prefix form, choose simultaneously one witness Q for every x and use a single predicate with sections Qₓ. Conversely its sections witness the original formula. Move the remaining ∀x through the shorter prefix by induction. Quantifiers of the same kind commute. Negation gives the dual exchange. Analogous reasoning covers finite conjunction and disjunction by giving independent subformulas separate variables in each block, padding with unused variables. Substituting first-order definitions of free predicate and graph parameters costs no block.
3. Every sequence of members of G can be coded by a graph u, with entry i obtained by applying u at the ith selector and bottom. This is [reader and select](../formal/FrontierResearch/ArbitraryCarrier/Reader.lean). Finite tuples use bottom padding and include the empty tuple. Thus assignment lookup, agreement except at a given index, and the domain of assignments for a first-order satisfaction table can all use first-order formulas. Multiple codes of one assignment have the same entries.

### One first-order matrix for the lower bound

Fix k = m+2. Consider **any** Π[k] formula in one graph variable x with graph parameters. Take one predicate per block using pairing. Write these predicates in prefix order as Aₘ₊₁, Aₘ, …, A₀. The last symbol here refers to a data predicate to be encoded within row zero. Relationalize the first-order matrix, so atoms need only refer to variables and relation symbols. Put x, the formula code and its graph parameters into a tagged prompt z with disjoint fields. This map from x to z is application of a closed graph, by finite support of pairing and abstraction on a free argument.

Use the following fixed first-order test K on a table and a prompt. Reserve two different dummy prompts outside the image of the tagged formula prompts. Accept either dummy with every table. Reject other malformed prompts. In row zero use two disjoint regions given by pairing with different fixed codes.

* One region stores the data predicate for the last block.
* The other stores a table of truth values indexed by a subformula occurrence of the coded first-order matrix and an assignment graph u. Membership denotes truth.

Require the ordinary Tarski clauses at every such index. Atomic relation symbols use their fixed interpretations. A predicate atom reads the assigned row, using **only the data region** for the last predicate. Conjunction reads both children, negation reverses the indicated bit, and an existential graph quantifier asks for an assignment with the same entries away from its bound index and a true entry for the child. This finite list of clauses is one first-order condition on the supplied table. The finite vocabulary is fixed, including the parsing operations. The predicate indices are checked against the row numbers of the prefix. A constraint on the root entry uses the given x and parameters, with unused slots set to bottom.

Require root truth for even k and root falsity for odd k. For every choice of the data predicates the actual satisfaction relation supplies the auxiliary entries. Conversely induction on finite subformulas forces the prescribed truth value on every relevant entry, including for multiple assignment codes. Every required change of assignment is representable by point 3. Thus for even k, existence of row zero amounts to existence of the last predicate making the matrix true. For odd k, absence of a row zero witnessing falsity means every choice of the last predicate makes the matrix true. A badly filled table cannot be a counterexample.

After the outer universal assignment, the remaining choices in [the prefix calculation](../formal/FrontierResearch/PredicateChoices/Prefix.lean) range over rows m down to zero. The matrix ignores rows above m+1. The first cases are

    k = 2    ∀A₁ ∃A₀ K(A,z)
    k = 3    ∀A₂ ∃A₁ ∀A₀ ¬K(A,z).

This proves that the same Dₘ for the fixed K receives graph reductions of **all** Π[k] predicates with graph parameters. K may be fixed before T, C, the operand bound, and the particular formula to encode. Formula codes and parameters enter only the prompt. In particular if J were Σ[k], coding its complement would contradict the checked diagonal. Thus J is outside Σ[k].

### Why menu membership has not smuggled in another block

We need a first-order test for membership of a candidate Q in the policy **relative to Q itself**, rather than an existential quantifier over tables. It suffices to characterize the restrictions of allowed candidates to G. Initial interpretations, results of graph application and all tested arguments are closed. Every admitted restriction below has an extension to an actual candidate by the definitions.

All record forms in the policy are first-order. For example a graph equals p₀(z) iff on every pair of closed arguments it returns the prompt record. For pᵣ₊₁(z) check the three applications with the appropriate recording result. Equality here follows from graph extensionality, by [η](../formal/FrontierResearch/Tags/Meaning.lean) and the closed hull used by abstraction. This defines the bad records uniformly in r. The form prompt(y) in the terminal condition even recovers y from the record by the two projections of pack. If the prompt is closed, its field is closed, so considering only G loses no test.

At bᵣ for r ≥ 1 recover Aᵢ(x) from membership in Q of the true pin at i,x for i ≥ r. Fill the lower rows by false. Now check the defining biconditional for Uᵣ at every graph, substituting this first-order definition of A. Conversely if Q passes that check it agrees with the indicated candidate. At b₀ accept total, or recover **every** row this way and the unique prompt via its graph field. Check the terminal biconditional and K with those decoded rows. The Tarski clauses defining K are first-order relative to the rows, so this uses graph quantifiers only. At every other tag just require bottom. The bound d is a marked natural parameter.

The **union** at each label is also first-order. For r ≥ 1 it is exactly the complement of all bad records. A single graph constrains at most one signed bit by injectivity, and the corresponding table can be chosen. At zero total is present. Elsewhere the menu is unrestricted. This matters for the upper bound on P below. First-order recognition of a candidate alone would not imply first-order recognition of a union.

### Reading the signs

Expand membership at T with the [structural semantics](../formal/FrontierResearch/Diagonal/Policy.lean). Arrows contribute graph quantifiers and implication. Universals quantify over a legal type label and a candidate passing the stated first-order test. After pushing negations inward a positive binder contributes a universal predicate quantifier and a negative binder contributes an existential one. A candidate variable used in the matrix costs no further block.

If no path contains k alternating binders starting positively, fit each path into k blocks starting **existentially**. Use block one for an initial negative binder and block two for an initial positive one. Stay in the same block for repeated signs and move up by one on a change. Exceeding k would supply the prohibited subsequence. Induct up the resulting formula, using the closure facts above to align independent branches and move graph quantifiers inward. Membership would be Σ[k]. This contradicts the diagonal, proving the claimed path condition.

One can sharpen this test when parts of the formula are independent. For example at H let O = ∀X.X and put

    V = ∀B.(B→O)→(O→B)→((B→B)→B)→O→O
    T = ∀A.(A→A)→(V→V)→A.

Here a first attempt to make O first-order from just the union computation was inadequate. O needs the **intersection**. At the terminal label with an arbitrary matrix a valid certificate need not even exist. This is why the chosen matrix accepts two dummy prompts with every table. They do not affect the reductions on formula prompts.

At the terminal label the intersection now excludes all bad records, all signed pins and all prompts. Use an opposing bit in a dummy table for each pin and one of the two dummy prompts different from each proposed prompt. Every other graph is in each candidate. At bᵣ with r positive the intersection excludes bad records and pins at indices at least r. At unrestricted labels it is bottom only. Hence O is first-order. V has a single universal predicate block. In testing T, the second argument has a type independent of the candidate for A and the value of the first argument. Move its graph quantifier to the outside. The test of V→V is a first-order combination of Π[1] predicates, hence in both classes at level two. For each fixed second argument the rest of the test, including the choice of A, is Π[1]. Thus J(T) is Σ[2], a contradiction for H even though T has the required alternating path. The [control](../formal/FrontierResearch/PredicateChoices/Controls.lean) checks the two program types are inhabited and T escapes the two staged tests of [C103](../research/claims/C103.md) and the first-map test of [C106](../research/claims/C106.md). This last exclusion uses the ordinary logic argument.

## Tests of sharpness

### Raw least predicate

The upper bound is Π[k] for Fₖ at a predicate parameter. Indeed P(X) uses only the first-order unions just computed, so is first-order relative to X. Then Bⱼ for j ≥ 1 is Π[j] by induction. In an input condition the previous B is negated, and a universal candidate comes first. The same placement of the two outermost binders makes Fₖ a Π[k] test. For each fixed Q the section p ↦ Fₖ(Q,p) is outside Σ[k] **when only graph parameters are allowed**. Indeed hₘ reduces Dₘ to this section. Dₘ itself cannot be Σ[k], since then the same coding of its complement and a graph fixed point would give a contradiction.

A stronger relative lower bound would be false. By positivity take a fixed point of Q ↦ {⊥} ∪ {pin(0,true,p) | p passes Fₖ(Q)} on the powerset of G. Since the pins are injective and nonempty, Fₖ(Q,p) is then just Q(pin(0,true,p)), first-order relative to that Q. The distinction matters when reusing the actual carrier predicate.

For the [raw least predicate](menu-diagonal.md#what-raw-graphs-can-already-do), test membership of w by

    ∀Q. Q(w) or ∃p. p passes Fₖ(Q) and Q(C p) fails,

where Q ranges over candidates. This is Π[k], since the displayed ∀Q joins the first block. The [checked control](../formal/FrontierResearch/PredicateChoices/Least.lean) shows C hₘ(z) belongs to this predicate exactly when Dₘ(z) holds. This gives the matching lower bound. It does not require that the predicate be a finite type.

More generally for any carrier predicate S containing bottom, positivity gives

    x passes Fₖ(S) ⇔ ∀Q. S ⊆ Q implies x passes Fₖ(Q).

If S is Π[r], with r positive, then ¬(S ⊆ Q) is Π[r]. Hence the new predicate is Π[max(k,r)]. Repeating a fixed body in this way cannot force arbitrarily many blocks. The Lean supersets lemma uses inclusion on all graphs. In the comparison on G one may extend all predicates by false outside G, since only closed values occur in the tests.

### Both recovery and iteration packages

Write R for the quantified reader P or the Boolean reader Bool→X. Recall the [actual](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean) [types](../formal/FrontierResearch/SharedIteration/Example.lean).

    K(B) = ∀X.(X→B)→R(X)→B
    L(B) = R(B)→(K(B)→B)→B
    Q(A) = ∀B.(B→A)→(A→B)→L(B)→A
    N    = ∀A.(Q(A)→A)→A

Here K(B) denotes the step type, distinct from the matrix above. Bool is Π[1], so its arrow into a predicate is Σ[1]. The quantified reader is first-order. With predicate parameters, K and L are Π[1] in both cases, Q and N are Π[2]. This follows by counting signs and merging blocks, including the two negations on K inside L and on Q inside N. Thus the previous lower bound excludes both of these N for F₃ and every higher member of the family, even with iteration alone. The result for F₃ uses the ordinary argument. These hypotheses concern a new body. They leave the original positive examples intact.

There is also a matching [Lean reduction](../formal/FrontierResearch/PredicateChoices/Packages.lean) of D₀ to each N at **the very same policy**. Write

    M(x,y) = record(0,x,b₀,id,p₀(y)).

At each Uᵣ this passes exactly when x ≠ y on closed arguments. At B = U₁(A) the recording graph k(z) of the quantified iterator is p₁(z). For the Boolean one replace the final supplied p in the record by a constant quantified reader returning p ⊥. A Boolean call is legal on bottom. Conversely a terminal certificate permits the constant Boolean reader returning prompt(z). Therefore for both K(B) the [recording graph](../formal/FrontierResearch/PredicateChoices/Field.lean) passes exactly when W₀(A,z) fails.

The graph l(z) = λp v.v k(z) has the same condition at L(B). If k(z) fails, take v(t) = M(t,k(z)) and p bottom to detect this. Define

    q(z)[B] f g l = f(M(l,l(z)))    at label b₁, bottom elsewhere
    n(z)[A] h     = h q(z).

If D₀(z) holds, each legal l at b₁ differs from l(z). Thus the argument to f passes and q(z) passes Q at every answer. If W₀(A,z) fails, choose U₁(A) as the answer at b₁ and use h(q) = q[b₁] id ⊥ l(z). This legal handler yields the prohibited equal pair. Hence n(z) passes N exactly when D₀(z) holds. The two reduction graphs are fixed before the policy and matrix are selected.

**Next question.** For H, can one force a dependence on the whole carrier at a specific call of the full recursor that no finite local context can supply? A proof using the bottom first map alone also applies to the actual iterator, and the raw least predicate blocks simple growth by composition.
