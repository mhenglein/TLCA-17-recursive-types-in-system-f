# Current research state

**Partial negative result.** [Theorem 2](output/pdf/one-test.pdf) excludes every carrier where every positive universal off its right spine returns its own variable. The appendix also excludes [a family of nested callbacks](research/claims/C005.md), [a positive occurrence of the answer parameter](research/claims/C006.md) and [a family of closed callback types](research/claims/C009.md). The [finite count in Theorem 7](research/claims/C013.md) excludes bodies built from arbitrary arrows and P, including under one binder for the final answer. The [six-input argument in Theorem 8](research/claims/C014.md) covers an independently quantified input. [Theorem 11](research/claims/C017.md) strengthens Theorems 9 and 10 by testing the receiving quantifier as well as the type supplied to it. [Theorem 12](research/claims/C018.md) limits this argument. [Theorem 13](research/claims/C019.md) gives a descent condition on the constructor with unrestricted instances. [Theorem 14](research/claims/C020.md) excludes the Mendler iterator carrier at P and a class of nested steps. [Theorem 15](research/claims/C021.md) builds an embedding from a single open case rule, subject to a same-type hypothesis. [Theorem 16](research/claims/C022.md) rules out every choice of case programs at the Church numeral type and other bodies with one answer binder. The [original question](research/problem.md) remains open here.

## What passed

- [C002](research/claims/C002.md) derives the proposed embedding directly from one Mendler R computation. [C001](research/claims/C001.md) obtains a proper self-retraction.
- [C008](research/claims/C008.md) strengthens [C003](research/claims/C003.md). [C004](research/claims/C004.md) still refutes extending the unchanged support lemma.
- [Evidence](results/lean-milestone.md) names the exact proof commit, fresh replay, the first eleven declarations and review limits. These are local results. No novelty or external acceptance is claimed.

## Remaining gap

Any remaining carrier must be false under all propositional assignments by [C011](research/claims/C011.md). It must also have a positive quantifier below at least two arrow domains that ends at a different variable. The [combined conversion restrictions](formal/FrontierResearch.lean) exclude further families.

The previous example ∀A. ((P((A → A) → A) → A) → A) is excluded by [C013](research/claims/C013.md). This argument counts different predicates that can result from fixing one input in a two-input test. It works at any function order. The [composition example](research/claims/C010.md) still prevents a uniform bound on the number of calls.

The earlier case T = ∀A. ((P(N → A) → A) → A) is now excluded for every closed prenex N, meaning all its quantifiers come first. For N = ∀B. (B → B) → B → B the finite count at N fails. The [new proof](notes/prenex.md) works anyway.

The missing step is to exclude the embedding at arbitrary finite T, obtain another general obstruction from the full computation law, or give a uniform interpretation. For example, keep this N and try T = ∀A. ((P(N → (A → A) → A) → A) → A). With A false the argument types N and A → A are both true, so T is false. The extra argument depends on A. This leaves the copying proof without an independent input relation, and N prevents a direct finite row count. A useful next step would have to control the interaction of such arguments using the proposed terms themselves. The exact 1999 clauses still need direct verification.

[C015](research/claims/C015.md) puts a necessary condition on the two maps in this missing case and every other one. At least one must instantiate a universal with a compound using a local type variable or with a type containing a binder used at both signs. The local step yielding D uses the instance P(T), so the new condition cannot simply be assumed for D. In particular a T containing the Church numeral type already has a mixed binder. [C016](research/claims/C016.md) bypasses D. It uses the open computation with a fresh result variable, choosing its relation at the last variable of a failed test. This gives the same necessary condition for C and R themselves.

[C017](research/claims/C017.md) extends both results to a test on the receiving binder. At ∀B. B → B any supplied type now works. A bounded number of pairs chosen independently suffices for an entire class of such binders. The [uniform count](formal/FrontierResearch/Rectangles/All.lean) includes the choices themselves among its arguments.

[C018](research/claims/C018.md) rules out the proposed extension to all type applications with a finite number of rows at each type. The closed term λn:N. n[P(N)] would force infinitely many rows at N by halving each count. It is insufficient to allow an arbitrarily large finite bound or a larger finite list. [C019](research/claims/C019.md) tests actual constructor values. Every value passing T is accessible for the relation obtained by following any branch of any constructor below it. This forces a strictly increasing sequence with no passing upper bound. The ordinary iterator at ∀A. (P(A) → A) → A satisfies descent, so proving that every typed constructor has a passing upper bound is impossible.

The descent step uses the recursive call. The decoder in C002 uses the map back to the carrier. [A024](research/approaches/A024.md) tests both via a conditional cast. Dropping the identity condition already makes the test loop. Whether the guarded test separates the terms is unknown. A proposed proof that substitutes the constructor and looks only at the head variable fails on a [typed example](formal/FrontierResearch/Height/Head.lean). The original equations are now [verified directly](sources/mendler.md) against the September 1987 thesis. The precise 1999 translation clauses are still missing.

[C020](research/claims/C020.md) reaches ∀A. (∀X.(X → A) → P(X) → A) → A. The step can reproduce the recursive call and predecessor exactly, and still lacks the original map into the carrier. The binder proof counts the rows of a relation after both functions are included as inputs. For the remaining example involving N, the function X → X uses X in both positions. It cannot be handled by taking the inverse image of a fixed relation. Any extension by finite observations must address [the Church test](research/claims/C018.md). [A026](research/approaches/A026.md) refutes a finite count restricted to a typed encoder's actual outputs on the private inputs. The program and its model tests distinguish all finite words. The example already has no decoder by C014. Any repair must exploit more information.

[C021](research/claims/C021.md) gives an alternative target. Can one implement the two open case equations at E = P(O)→O for any closed N with M=N? The usual Church successor fails. Its raw interpretation is not injective. The [source comparison](sources/stream.md) explains why the natural-number shape in Mendler's rules would need to pass. An impossibility for this test at every N would suffice for a negative answer under the working interpretation. A successful case program would supply only the local embedding.

[C022](research/claims/C022.md) now excludes all three operations together on N = ∀A.U, where U is a body as in C013 ending at A. The proof counts observations of U after reading at one tag. A new mask before every step keeps the other tests satisfied. In particular the proof covers Church N without asserting that the global test on Church numerals has finitely many rows. The next problem is to handle positions with an independently quantified input, for example ∀A.(N→A)→A with N the Church type. The observation count there would have to handle an infinite family of inputs.

## Ownership

[The next replay](results/stages.md) covers thirteen declarations. The checked attempts on branches codex/tlca-17-{sources,split,pure,mendler,tags,nested} are recorded in [the index](research/INDEX.md). Their individual writer assignments are released to the integrator. [Issue 1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/1) tracks the missing primary text. The source and task records are specific to this repository.

[Issue 7](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/7) uses two stages of tag availability and typing of C to exclude the original boundary example. Its branch was codex/tlca-17-worlds at base e3502c5, session 17-G.

[Issue 8](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/8) uses a four-place relation on answer bits. Session 17-H used codex/tlca-17-lattice at base 35ed33d. [Verification](results/four.md) covers fifteen public declarations. The completed writer assignments for issues 7 and 8 are released to the integrator.

[Issue 9](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/9) generalizes the four-input typing rule and checks the closed answer type. Session 17-I used codex/tlca-17-binder at base a878ba2. [Evidence](results/binder.md) covers seventeen public declarations. The writer releases these paths to the integrator.

[Issue 10](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/10) widens the main theorem. Session 17-J used codex/tlca-17-return at base 4c54d46, then integrated ab1bdd0. [Checks](results/returning.md) cover nineteen declarations. The writer releases these paths to the integrator.

[Issue 11](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/11) proves a family result for every finite word length. Session 17-K used codex/tlca-17-tuples at base 0c307f5. [Verification](results/tuples.md) covers twenty-two declarations. The writer releases these paths to the integrator.

[Issue 12](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/12) tests composition. Session 17-L used codex/tlca-17-chain at base 1b17fae, incorporating 161284a. [Checks](results/chain.md) cover twenty-three declarations. The writer releases these paths to the integrator.

[Issue 13](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/13) applies the recursor type. Session 17-M used codex/tlca-17-truth at base fd43d5e. [Checks](results/truth.md) cover twenty-six declarations. The writer releases these paths to the integrator.

[Issue 14](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/14) sets aside occurrence counting after a typed control on codex/tlca-17-linear. [Issue 15](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/15) establishes the finite count on codex/tlca-17-fibre. Sessions 17-N and 17-O started at f803538 and release their paths to the integrator. [Checks](results/fibre.md) cover twenty-nine declarations.

[Issue 16](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/16) introduces a six-input argument at 4db9e49 on codex/tlca-17-six. [Issue 17](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/17) extends it on codex/tlca-17-prenex. Sessions 17-P and 17-Q release all paths to the integrator. [Verification](results/six.md) covers thirty-three declarations, including a counterexample to requiring equal input tests under restriction.

[Issue 18](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/18) found an obstruction to shared tables of full functions. [Issue 19](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/19) uses finite lists of relations for a restricted class of programs at arbitrary T. Sessions 17-R and 17-S started at 3a499af on codex/tlca-17-instances and codex/tlca-17-polar respectively. They release all assigned paths to the integrator. [Verification](results/instances.md) covers thirty-six declarations.

[Issue 20](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/20) uses the open R rule and extracts the lists for both results. Session 17-T started on codex/tlca-17-algebra at 04b15fd from main 3a499af, incorporated f455c8a after handoff, and releases all assigned paths to the integrator. [Checks](results/algebra.md) cover forty declarations.

[Issue 21](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/21) uses independent pairs at the receiving binder on codex/tlca-17-rectangles, from e939436 and main e102766. 17-U released all paths at [43037cd](results/rectangles.md) to 17-V. [Issue 22](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/22) uses that base on codex/tlca-17-halving. 17-V releases the combined documentation, ledger and all assigned paths to the integrator. [Checks](results/halving.md) cover 48 declarations.

[Issue 23](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/23) uses the full range of instances in the unary interpretation. Session 17-W on codex/tlca-17-height updated its e102766 base through 919cc27 and 7a4c141. It releases the proof, ledger, documentation and all assigned paths to the integrator. [Checks](results/height.md) cover 53 declarations.

[Issue 24](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/24) tests an auxiliary operation on codex/tlca-17-cast. Session 17-X started at 7a4c141 and incorporated c0672d7. It releases the note, review, ledger and all assigned paths to the integrator.

[Issue 25](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/25) starts at c0672d7 on codex/tlca-17-miterator. Session 17-Y received the ledger from 17-X at 2332747 and releases all assigned paths to the integrator. [Checks](results/miterator.md) cover 58 declarations including the earlier callers of the shared mask proof.

[Issue 26](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/26) at 9d73e5e on codex/tlca-17-prefix tests the exact sequence from Section 7. Session 17-Z releases the note, review, ledger and all assigned paths to the integrator.

[Issue 27](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/27) started at 9d73e5e on codex/tlca-17-stream. Session 17-AA received the ledger at fef307f after #26 and releases all assigned paths to the integrator. [Checks](results/stream.md) cover 63 declarations.

[Issue 28](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/28) started at 51041ed on codex/tlca-17-positions. Session 17-AB releases all assigned paths to the integrator. [Checks](results/positions.md) cover 66 declarations.
