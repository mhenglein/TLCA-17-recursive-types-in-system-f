# Staged requests at arbitrary carriers

14 December 2026 · 17-ARBITRARY · Proposed route A107 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105)

## Question

For the open split H(T) ≤ T of [C100](../research/claims/C100.md), can the conditions at both required binders allow **all** simple types built from Z by arrows? Keep T arbitrary. Test the conclusion on real packages. A positive result would move past the [failure of finite deletions](positive-requests.md). A counterexample must identify which change of interpretation fails.

## Route before implementation

Use the increasing tuple relations of [Growth](../formal/FrontierResearch/Growth/Relation.lean). Rows have one main graph and one auxiliary graph per natural number. Arrows and universals test every later stage, including the current one. Keep ∀Z.Z and I unrestricted. Mark the split programs at ∀Z.Z via Finite.conversion, preserving the inverse on an open variable and using Growth.typed even at policies with arbitrary menus at other tags.

At a fixed stage m, use a candidate excluding one **whole row** of records through m and admitting everything later. This forces an actual common candidate at the requested tag at m. Merely excluding the record forever could extract only a later witness. The first map and reader have to work also at later stages.

Let M be Growth.full. In M, token i in the main graph requires a ground signal in auxiliary i, and each row has some finite bound on active auxiliaries. The band with offset k at stage m uses the particular bound m+k. By Growth.eventually each passing simple argument transfers at that stage to every sufficiently large offset. Follow a single failed test of the binder body, retaining its finite list of arguments and later stages. The list has a common offset. A domain negative in Z transfers by variance.

* Negative occurrence. At c allow M alone. At b allow all bands and two different one-row enlargements of M, adding M in the larger policy. Lift the C100 query, using the fixed menu at c. At every current stage each band misses a legal M row, and each enlargement contains an outsider. The two enlargements permit transfer also when every domain on the result path is positive in Z.
* Positive occurrence off the result path. Give each of more private tags than outer universal tests the options M, every band and total. At a single private tag delete M. Use Growth.probe on H(T) itself, since the handler receives three arguments and can ignore all of them. On the chosen tag this takes the componentwise union of the handler's replies at countably many type labels on bottom arguments. A band at the current stage contains the union of any family of replies in it. In M a handler can activate a different coordinate at each label, and the union fails. Combine the trials by one exact request as in [C101](positive-requests.md). Retain the actual failing outer test, then choose a private tag outside its finite list.

These are two separate policies. Neither part infers a solution from failure of the exclusion. A reader P Z or a function from an independent outer type variable into Z might defeat any common offset. Check precisely which barriers persist.

## Checked result

[C103](../research/claims/C103.md) establishes both implications above. The body is H, with the open computation and specialization in [C100](carrier-amplification.md#checked-reduction-and-membership-test). Write T for the unknown representation. No condition on its proper subtrees enters the argument.

### The time of the witness

Use [rows](../formal/FrontierResearch/Growth/Relation.lean) of graphs closed under entailment, applying them coordinatewise. A candidate Q(m) includes the bottom row and increases with the stage m. Arrows and universals at m test all stages k ≥ m. Candidate assignments and the menus W do not vary with time. A candidate need not itself consist only of closed rows. Tests of term arguments require closedness at each coordinate.

[Split.lean](../formal/FrontierResearch/StagedRequests/Split.lean) uses O = ∀Z.Z and I = ∀Z.Z→Z. Mark each compound type operand as O if literally O and I otherwise. Retain variables. A compound expression filling to O by closed substitution was already O. Thus marking commutes with the substitutions needed for conversion. Use the original typing derivations with [Growth.typed](../formal/FrontierResearch/Growth/Typing.lean) and unrestricted menus at O and I. We need no typing derivations for the marked expressions. At each coordinate the open inverse holds on every closed graph, including graphs failing the source test. Thus e z passes T at m iff z passes H(T) at m for every good row z. Here e,d denote these fixed semantic interpretations, acting on rows.

For fixed good rows j,p take the [request](../formal/FrontierResearch/StagedRequests/Request.lean) h[A]s = s[b] j ⊥ p. Then e h passes T at m iff **one Q permitted at b** supports j : Q→T and p : P Q from m onwards. Given Q, apply the handler at that choice. Conversely suppose no such Q exists. At answer tag O use a candidate excluding the whole row of records (b,j,⊥,p) through stage m and admitting everything later. The excluded row differs from bottom. The recording handler could fail only by making this row at a stage t ≤ m. Starting at m forces all intermediate stages to equal m. Equality of records recovers the label and all three rows, and the handler test supplies a Q supporting both inputs there. Thus the handler passes. Yet h at O and this handler returns precisely the excluded row, a contradiction.

Lift [the same query](carrier-amplification.md#one-graph-for-an-arbitrary-union) pointwise. Let U(c,k) be the union of the candidates permitted at c evaluated at k, restricted to good rows. The inner request with a constant reader for good x passes at k iff x belongs to U(c,k), by persistence and the bottom input at O. The outer reader echoes its input at c and returns bottom elsewhere. Thus [the query](../formal/FrontierResearch/StagedRequests/Union.lean) passes T at m iff **one Q at b agrees on good rows with U(c,k) for every k ≥ m**. Neither distinct labels nor nonempty menus at b,c are hypotheses.

### Transfer at a missing choice

At a binder ∀Z.S follow S through arrow results and universal bodies. Each arrow contributes its domain to a list. A domain qualifies if Z has only negative occurrences in it, including absence, or if it is built solely from Z by arrows. In the latter case the [comparison of C036](../formal/FrontierResearch/Growth/Comparison.lean) applies at arbitrary order and arity.

Assume all domains qualify and a test of S fails with M at stage m. Choose a single failed test down to the result variable. At each arrow retain its actual stage and good argument. At each universal keep its actual tag, candidate and stage. A negative domain preserves its argument on replacing M by any band, since the band lies inside M at all times. For a simple type the comparison gives an offset threshold depending on that argument and stage. Take a maximum over the finite path, using zero for an empty path. Above this threshold the same test still fails. Its final predicate either stays the same or shrinks. [Transfer.lean](../formal/FrontierResearch/StagedRequests/Transfer.lean) accounts for intervening universals by shifting the index. Consequently passing S for all bands implies passing S at M.

[Change.lean](../formal/FrontierResearch/StagedRequests/Change.lean) uses this implication to restore a deleted M. For an arrow transfer the argument contravariantly and the result covariantly. Transferring a universal from the large menu to the small one needs only inclusion and body transfer. In reverse, first transfer the body at every common choice. Restore M **in the large policy**, which interprets all nested types in the preceding paragraph. Two additional cases use different menus.

* For the negative test S can instead have all its domains positive in Z. Test the same arguments with both enlargements. They still pass by variance, and the intersection at the result is M.
* For the positive test S can instead be negative in Z. The total candidate alone suffices by variance.

### The two contradictions

In [the negative test](../formal/FrontierResearch/StagedRequests/Negative.lean) each extra row has all auxiliaries greatest and main coordinate either empty or greatest. Both are good and neither belongs to M. No band of offset b agrees with M even at m, since it misses the single reply active at m+b. Thus the query separates the larger from the smaller policy. If every negative binder satisfied either of the two sufficient criteria, transfer would contradict this separation.

In [the positive test](../formal/FrontierResearch/StagedRequests/Positive.lean) permit every candidate at the selection tag that at stage zero contains the diagonal code of at least one private tag. This permits total and the candidate consisting of bottom and any one of those codes, persistently. For each i the [trial](../formal/FrontierResearch/StagedRequests/Trial.lean) at H(T) passes when M is deleted at i. Every label has total, even if a reply label doubles as a private or selection label. All replies are tested at the same stage, so one band bound holds throughout their union. With M restored, the handler returning the linked singleton for each reply label passes regardless of the three term inputs. The main graph of the union contains every numbered token, impossible in M.

Apply e to these trials. Use [a single selection request](../formal/FrontierResearch/StagedRequests/Selection.lean) with bottom payload and a first map sending each diagonal code to the corresponding encoded trial. The exact request yields an existential choice of a passing trial. The resulting row passes T with any one deletion and fails in the large policy. [Fix the actual failure](../formal/FrontierResearch/StagedRequests/Spine.lean) along the result path of T and retain its finitely many type choices. Delete M at a spare private tag. The same outer choices remain. All actual arrow inputs transfer under the proposed restriction on positive off-spine binders. This contradicts passage at that deletion.

### Controls and boundary

[Controls.lean](../formal/FrontierResearch/StagedRequests/Controls.lean) checks the following closed type. Let Num be the Church numeral type.

    ∀A.(∀X.((X→X)→X)→Num→(X→A)→X→A)→A

The higher-order domain at X defeats C100. The endofunction domain in Num defeats C101. Each new result excludes a solution independently. Both required types have inhabitants. The constructor selects a child through the first map of the H handler. The recursor ignores its step and uses the X→A map on the X input.

For the actual packages, [Joint](../research/claims/C097.md) and [Binary](../research/claims/C062.md), both tests leave the types possible. In the negative iterator binder the domain X→A is negative in X and the other domain is P X or Bool→X. This defeats both clauses. At the positive package binder ∀B the domain A→B uses an outer variable. The original decoder and iterator conversions hold in each case. C097 independently excludes the full P rule at Joint, hence by C059 excludes an H split there.

The [quantified control](../formal/FrontierResearch/Growth/Control.lean) already defeats direct extension of the comparison to P Z. At an outer variable Y assigned M, identity passes Y→Z when Z is M and fails for every band at the same stage. A single band comparison applied indiscriminately to all outer assignments cannot handle even this case. Can one vary the answer predicate with the outer test so that it cannot already have been supplied by the outer assignment?
