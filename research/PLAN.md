# Research plan

## Working paper and verification

For this and every subsequent paper update, publish the [editable LaTeX](../paper/one-test.tex) with all local dependencies and its [compiled PDF](../output/pdf/one-test.pdf) together on public main. Keep direct links and the [build command](../README.md#build-the-working-paper) in the README. Use a standalone A4 article in 11 pt Latin Modern with 3 cm margins, numbered theorems, proofs, equations, references and a separate Lean verification section. Preserve the complete argument, credits, qualifications, section and theorem numbers, link destinations and public PDF path. Keep established results separate from conjectures, counterexamples to methods and open cases.

Use a bounded clean-source build, inspect the rendered pages and links, and verify the exact public source, PDF, branch and commit on GitHub. Record the evidence before marking publication complete. Apply this to every current paper, even when the problem remains open. [Issue 40](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/40) records the initial check. [Issue 51](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/51) records the change from the report layout to the article.

## Current question

The [short article](../paper/open-retractions.tex) and its [PDF](../output/pdf/open-retractions.pdf) have the same publication requirements as the detailed article. Check both at each release.

The P retraction, equal-position case and shared Boolean pairing tests all have positive witnesses. Return to the full equation on fresh Y,g,p. [C062](claims/C062.md) answers the question about actual stages. Sharing alone cannot supply the bound in these models. [C063](claims/C063.md) rules this out for the specific joint constructor by testing the identity at two distinct types. [C064](claims/C064.md) treats two types at the quantified reader, including handlers which use the child again. [C065](claims/C065.md) refutes the extension of this method to every constructor. [C066](claims/C066.md) tests the handler and still rules out that example. [C067](claims/C067.md) passes the package back to the outer handler and escapes both tests, even when mixed. [C068](claims/C068.md) rules out the shadow sequence. [C070](claims/C070.md) records the complete open step. [C069](claims/C069.md) excludes the live constructor by testing a second interpretation of the handler. The old history argument is separate. [C071](claims/C071.md) supplies a replacement which defeats the lower inequality while keeping both open equations. [C072](claims/C072.md) tests the whole input to tab. It excludes this replacement and two families in the same constructor. [C073](claims/C073.md) handles every direct package call, including a compound instance. [C074](claims/C074.md) combines finite observations, strictness and bounded range. [C075](claims/C075.md) gives one reply that evades all three conditions but fails an identity test. [C076](claims/C076.md) treats arbitrary uses of the child and input when the free outer handler h is absent. Any copy of F forces that h to fail at all fresh tags within its environment. [C077](claims/C077.md) fixes one h and five other inputs before varying t. [C078](claims/C078.md) uses one policy for all passing handlers at every named description and positive tag. The child can be forced to return bottom on all legal tags. This still allows information at other graph arguments. [C079](claims/C079.md) uses two lower typings to require n = ⊥ while retaining every original description. [C080](claims/C080.md) requires a single extension for a family of predicates. This excludes every typed reply in that position. [C081](claims/C081.md) covers finite combinations of whole calls in the stated grammar. [C082](claims/C082.md) explains why a blanket typing lemma for literal instances would presuppose the required result. Keep the question of individual instances separate. [C083](claims/C083.md) gives an exact call on all selected children of the joint constructor. [C084](claims/C084.md) rules out extracting an arbitrary answer from those answers alone. [C085](claims/C085.md) replaces the fresh function by the actual recursive call with g hidden. [C086](claims/C086.md) still rules out recovery using the step with only constant or forward first maps. Adding a reverse map restores the step. [C087](claims/C087.md) gives the program g in full but keeps h fresh. It separates the expression h (p[T→Y] h) from all selected answers. [Issue 94](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/94) keeps the actual call and asks the same step to receive p. [C088](claims/C088.md) treats a fresh function. [C089](claims/C089.md) excludes an iterator followed by the decoder. [C090](claims/C090.md) treats every h at the exact joint constructor by an ordinary proof. [C091](claims/C091.md) returns to the full law with an observer choosing its type later but changing the first map. [C092](claims/C092.md) also permits an arbitrary reply in the stated four-type context. [Issue 98](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/98) tests unrestricted uses of the child in the request with no literal T instance. One precise sufficient condition is [C059](claims/C059.md). The [comparison](../reviews/recursive-call.md) explains what to check before extending #55, #62 or #66. The [integration record](../reviews/parallel-integration.md) separates the assumptions and owners. A result about a fixed constructor must still address alternative constructors before it excludes a carrier. The main negative target needs every carrier for one body. A positive answer must cover all positive bodies.

[C038](claims/C038.md) extends [C037](claims/C037.md) to negative choices inside ordinary arguments. At the first positive choice off the result spine, a semantic input defeats admission for every offset. Test whether the actual definable inputs have a stronger property. [C041](claims/C041.md) repairs the two-input selector obstruction of [C039](claims/C039.md) using increasing unions. [C043](claims/C043.md) solves the two predicates together. [C045](claims/C045.md) admits all finite arities, even zero. In [issue 59](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/59), a compound instance can match a closed arrow with proper holes.

[C042](claims/C042.md) narrows the possible head of a changed call at the word carrier, extending [C040](claims/C040.md). [C044](claims/C044.md) excludes both case equations together at this N(W). [E001](../experiments/records/E001.md), [E002](../experiments/records/E002.md) and [E003](../experiments/records/E003.md) check examples only. For the [original question](problem.md), prioritize a uniform argument over case lists. One possible route is to handle all substitutions filling a closed subtree even at unsafe binders. A negative answer needs an obstruction for every representation at one source operator. A positive answer needs a uniform interpretation.

Parallel work has separate issue claims. [Issue 64](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/64) records active and released revisions. The steps below are the earlier route. The self-retraction principle in step 3 now has an explicit counterexample.

1. [A001](approaches/A001.md) checks provenance and the translation contract. A complete prior resolution takes precedence. Distinguish a later author's account from direct inspection.
2. First derive a test using only P(X) = ∀B. B → X. Look for a direct witness against any proposed invariant. In particular unrestricted syntactic depth already fails by Example 5.1.
3. Show exactly which missing implication a self-retraction principle would supply. Seek a proof for this one composite before attempting the general conjecture. Full impredicative instantiation and both η rules must survive the proof.
4. Review the ordinary proof independently of Lean. Audit the formal language against the sources, replay checked declarations from clean source and recheck priority.

On 13 December 2026 the first test was chosen from [Régnier and Urzyczyn, p. 3](../sources/README.md). A successful encoding of this test would require returning to the full source quantifiers.

## Update after the first Lean milestone

A004 now derives the embedding. A002 and A003 finish the self-map implication. A005 rules out the class with positive quantifiers confined to the spine. A006 shows why indiscriminately shrinking worlds fails. Next separate values obtainable by a typed encoder from arbitrary semantic values at a nested callback. A positive result for a single carrier would still require a general translation. A negative result for all carriers of P would suffice.

## Two stages

A007 exploits the typing of the encoder. This resolves the first nested example despite the counterexample to the one-stage lemma. The next test is K = P(A) in T = (K → A) → A. The larger late answer candidate enlarges K in this case, reversing the inclusion needed for the callback argument.

## The free answer parameter

A008 resolves K = P(A) for free A. A bound A changes the problem because a decoder can instantiate it with an arbitrary type. Test any uniform argument against both the balance relation and a relation that allows combining several tags. A proof for each fixed free answer relation would need a uniform bound to justify a passage to a quantifier.

## Binding the answer

A009 handles T = ∀A. (P(A) → A) → A by allowing every candidate at the default tag and a selected extra candidate at a private tag. The fixed-answer argument depends on P(A). Test how to handle a binder whose variable is also the result of its body. Seek a uniform bound before enumerating further carrier shapes.

## A stronger count

A010 removes every binder returning its own variable from the count and allows such positive binders anywhere. The earlier counterexample to a stronger statement used a different set of admissible pairs. For the remaining cases, seek a uniform support lemma for nested positive binders ending at other variables. A test family is T = ∀A. ((Pⁿ(A) → A) → A), where Pⁿ denotes n iterations of P. The proof for n = 1 selects one of two private tags. For n = 2 even a projection can require an ordered pair. The bound should depend on the carrier, not on the proposed terms.

## Words

A011 covers all n in that family, including zero. The changes from a callback's response at bottom satisfy a sum equation on unions and intersections of profiles. This replaces the enumeration of three private tags in A009. Change the last A in Pⁿ(A) to an arrow and test whether composing the replies invalidates omission.

## Composing replies

A012 refutes a bound for arbitrary callbacks at K = P(A → A). Check whether the recursor type itself excludes the surrounding carrier. If so, further stress tests should require carriers that satisfy the resulting typing condition.

## A constraint from R

A013 excludes the composition carrier for the Mendler presentation directly by typing. Keep the semantic failure as a warning about ordinary callback arguments. The next example should survive all current tests. For K = P((A → A) → A), the surrounding ∀A. ((K → A) → A) is false at A = false. A function parameter can still be used to pass results between calls. Look for an invariant using the recursor computation on open terms, including the recursive-call argument ignored by the basic embedding test.
