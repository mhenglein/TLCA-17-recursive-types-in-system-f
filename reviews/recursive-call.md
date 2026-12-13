# Readback of the recursive-call tests

13 December 2026 · [Current inventory](parallel-integration.md) · [Checks](../results/recursive-call.md) · [Combined declarations](../formal/FrontierResearch.lean)

These are internal Codex checks. The scope of each independent reading is recorded below. Replaying an implication with a hypothesis does not establish the hypothesis.

## Where the call is lost

Use the [open source test](../research/claims/C031.md) with independent Y, g and p. In g[T] id (R[Y] g) p the type T is fixed, the first function must return the entire child, the second is the very same call, and p is unchanged. An iteration step has no first function. A one-observation step has a different type for that function.

| Test | What survives | Exact limit |
| --- | --- | --- |
| [#55](../research/claims/C055.md) | p and the same call, with a preselected L | The map observes a child at L. The proposed exclusion for arbitrary constructors on Observed.T needs a sequence of valid changed calls. |
| [#62](../research/claims/C059.md) | A single constructor supplies both reader recovery and iteration | Its iteration step has no X→N argument. The sufficient split d(e t)=t is on all open t:T(U), a different domain. |
| [#65 and #67](../research/claims/C060.md) | An open reader at an unsafe carrier, with two probes of the identity | A necessary site condition holds under selector coverage. The two-probe failure uses a particular outer application for every filling K. |
| [#66](../research/claims/C061.md) | Repeated use of the same recursive slot | Passing upper bounds contradict that descent. There is a sufficient condition for such a bound. Mixed occurrence alone is insufficient. |
| [#68](../research/claims/C062.md) | The repeated stages now come from one actual constructor, with both projections and exact iteration | There is no bound in the given models. That failure already follows from the iterator. The first map is absent. |
| [#69](../research/claims/C063.md) | The first map would preserve two distinct probes. The joint iterator can test just one type per invocation. | Every typed recursor fails for this constructor. The extension to another constructor assumes agreement at bottom. |
| [#70](../research/claims/C064.md) | Two quantified constructors admit the same open reader and iterator, with arbitrary handlers allowed for the exclusion. | The finite-list test is necessary under rigidity. A contradiction requires passing at bottom for one list. |

### Fresh versus fixed answers

For #55 I read the proposed [two-context argument](../notes/open-residual.md#all-constructors-at-observedt) and [Shadow](../formal/FrontierResearch/OpenResidual/Shadow.lean). At a fixed W, a split for a **fresh** L would be impossible. If D:W→L and E:L→W have D(E l)=l uniformly, set L=W→W. At a fresh s:W→W let z=λw.s ((D w) w). Then z(E z) is convertible to s(z(E z)), which finite normal forms exclude. This calculation needs W fixed before L. Type aliases leading to an earlier copy of T on the recursor side must keep that T. Treating every such copy as a constructor literal would break the argument.

The semantic theorem starts with c and r typed at the single Observed.T, alters type operands of c, proves accessibility, then rules out any sequence starting at the indicated semantic root with the prescribed growth. The open equation does not appear in `noTrace`. I retain the proposed simulation as an ordinary argument under review. In particular, the proof must justify the saved context, pending eliminations and local type of each new representative for arbitrarily many demands. The separate [fixed construction on #62](finite-specialisation.md) has its own independent reading. Its different fields prevent transferring a proof by renaming variables.

For #62 the first projection uses one consumer for the reader and ignores the iterator. The second consumer selects the iterator, which passes the actual argument to k. The identity map is absent. For the stronger split I expanded the equation at U. The decoder can now be run first on an arbitrary input. Applying it to the image of the packaged step cancels on that open package. The new aggregate declaration `at_target` supplies both typed programs. Applying `Paths.Mixed.quantified` gives `mixed_targets`. The ordinary transfer to mutual retracts requires **both** retractions. It does not transport a bare full rule by changing the carrier type argument of g.

### Independent challenge to the trace argument

A second reader tested [the #55 proposal](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/56780e579facece63b872fe815c69265c659c74a/notes/open-residual.md#all-constructors-at-observedt) against the conditional theorem and found no typed counterexample. The reader accepted the diagonal at Q even when the argument of D uses every fresh input. The reader withheld approval of the proposed implication from the open equation to the infinite trace. I agree that four invariants need an explicit proof together.

1. Definitions of names must depend only on earlier names, including the arguments suspended on the stack.
2. A repeated request at the same actual type can receive a new local name. The simulation must still represent a stored value which the original program reuses there. The two requests must keep their different return rules.
3. To infer independence at P, the proof must place the creation of that particular B and its argument before the four fresh test inputs. The intended order chooses K before testing K[Z] m n t. One must show that every allowed return respects this order.
4. A literal T created in the constructor changes to O in the second reading. A T supplied by the recursor through a variable can survive. Classification must follow the origin through every alias.

The [two alias examples](../notes/open-residual.md#adversarial-checks-on-the-procedure) test these points. Examples do not show that every later demand meets them. [C055](../research/claims/C055.md) retains only the conditional result.

### Restrictions on constructors and carriers

- The [#65 review](boolean-pairing/unsafe.md) checks the change-of-constructor condition, including equality at bottom. The [#67 review](boolean-pairing/head.md) checks the two probes. I checked the quantifier over K against `Head.noRule`. The tested continuation always supplies u[X] K under the same j[T]. This is stricter than allowing arbitrary maps into T. The semantic proof needs no inhabitant of the empty type.
- [#66 descent](polymorphic-matching/descent.md) and [finite refinement](polymorphic-matching/mixed.md) have separate readings. The positive final-result test agrees with #55 for P. The mixed proof instead retains finitely many values needed by each argument. Two isolated passing values can have a failing union. The increasing-sequence result uses monotonicity and a whole-stage inclusion. An antichain of selected tokens cannot stand in for that hypothesis.
- For [#61](../notes/selector-reader.md), an independent reader checked [e795f65](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/e795f65d290e701c29917b55447264dd5921fe61) against #59. The reader traced simultaneous bounds, guarded admission, arbitrary instances and the fallback when the carrier itself is I or B. The example has both components at both signs. The #62 Boolean example has a closed Bool subtree outside this class. The quantified example satisfies it. The joint example fails safety. The independent verdict was positive for exactly I and B with safety. The [separate test](../experiments/selector-reader/Reader62.lean) is a control and is not imported by the theorem.
- For [#54](../notes/unsafe-guard-endo.md) I checked that the deletion position can depend on the reply as well as the input. The proof has to restore the omitted entry on each tested function argument. `readerTransfer` quantifies over policies with `lifts` and an eventually constant j. It is not a theorem about full recursion. The application to the whole carrier, its generalization and the later failing policy remain ordinary work awaiting independent review.
- For [#56](../notes/off-spine.md#a-support-bound-for-every-finite-arity) the source number k is d+2. A failure to choose a controlling argument at each of k distinct positions would let all k inputs fit k−1 active slots each, while the output uses k. The count applies to one operation. The later [mixed argument](../notes/off-spine.md#mixed-inputs-and-a-limit-for-every-fixed-capacity) breaks the old single-coordinate test by varying the other coordinate. I checked that the source term has type N→N for every command length and that the sampling argument assumes distinct whole triples. The scan in the model, the fixed-list counterexample and the flat-list theorem are ordinary proposals. The constructor may depend on the fixed capacity. No one program defeating every possible bound was verified.
- For [#58](../results/child-transform/reader-family.md), the program checks three open examples at N(S). Each case keeps the same N(S) and changes the reader parameter from the earlier word type. I checked the distinction between these case equations and the pair of equations at Q itself. The negative root result applies to Q. The extraction from N(Q), later extensions and two fixed-constructor arguments are separate ordinary arguments under review. Test failures of proposed full steps are failures of those programs.

## Three probes on the quantified reader

[At #70](../notes/quantified-probes.md), I compared the [new constructor](../formal/FrontierResearch/SharedIteration/Quantified.lean) against [Joint.make](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean) and [the open equation](../formal/FrontierResearch/Algebra/Law.lean). The only replaced part is the argument v of k[N]. In the original, `single (var 5)` is definitionally the old map. In the new handler under q,z,n,k,l,g,f,h,p, n has index 2 and h has index 7. The type A is at index 2 under Z,B,A. So the nested handler can use the original child at A even inside the argument to n[B]. On the iterator path both uses of l select the iteration field. On the reader path the outer l discards the new part. The tested equations use free variables.

The general conclusion in `finite_test` is a negation of membership, conditional on the full law and rigidity. The needed positive membership in this application is a separate proof, `Probes.passes`, for each of the two specified expressions with arbitrary handler terms. `Probes.spare` chooses the silent probe after A and B are given, but from the same three types on every run. The first draft of the rewrite in `sameStart` needed an explicit change to an equivalent type expression. The compiled extension requires equality of the semantic starts and does not assert equality of open terms.

## Two probes on the joint constructor

An independent reader first reconstructed the [argument](../notes/iterator-probes.md) at [3d13f88](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/3d13f880a33212ddb9d34bc6674fb8a0baa63776), then checked [Probes.lean](../formal/FrontierResearch/SharedIteration/Probes.lean), the policy, selectors, recursor, observation criterion and model definitions. This was a read-only check, separate from the build. The reader found no typing or quantifier error.

- The step at k uses the model argument g applied to bottom. Both tested inputs give this same result. The proof of `field` receives precisely its membership proof from `pg bot cb P.base`. Strictness of g is unnecessary.
- `sameSelector` recovers a test at N by two enlargements with distinct probes. `coverage` and `complete` justify arbitrary recursor instances. For a map into N that preserves both signals, the admitted **domain candidate** must contain w. This does not assert that w is a syntactic term.
- The control ignores the entire step. `noFull` uses the exact Boolean step and open equation. `sameStart` permits arbitrary changed constructor syntax but assumes equality at bottom in this model and uses `Algebra.Law`. Model equality is used only as a consequence of conversion and to transfer membership at the same semantic input.
- The first map is essential here. The #66 descent alone cannot prove this separation, since #68 gives a counterexample to obtaining a common bound just from pairing and iteration. The new theorem leaves other constructors at N open.

## Independent reconstruction of the actual stages

A separate reader first read the [#68 note](../notes/shared-iteration.md), then read the [terms](../formal/FrontierResearch/SharedIteration/Example.lean), [stage proof](../formal/FrontierResearch/SharedIteration/Towers.lean) and imported definitions. This reading involved no builds. The reader recovered the transports and both cancellations, traced the exact iterator step and reconstructed the finite-tower contradiction. No type or mathematical error was reported. The following qualifications matter.

1. A bound here is a semantic value closed under entailment. It need not be denoted by a closed term.
2. `exampleStages` quantifies over arbitrary code families and worlds permitting zero. `separated` proves inequality for the raw stages. Its proof chooses one such policy as a witness. The raw sequence is independent of that choice. Together with the monotonicity lemma this gives strict increase.
3. The example has both sharing and iteration. The no-bound proof needs the iterator only. It follows that even shared pairing cannot guarantee a bound in these models. It does not follow that pairing always prevents a bound.

The first attempt to type the Boolean reader used an index from the extra type abstraction of the quantified reader. The checker rejected the constructor, open typing and cancellation. Recomputing the index under B fixed all three. In a separate scratch readback an option name was invalid. The first public wrapper test also resolved an unqualified name to an older separation theorem. I qualified that reference before committing and verified the exact dependencies. No rejected proof is in the proof root.
