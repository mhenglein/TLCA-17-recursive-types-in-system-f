# Check the System F theorems

Use Lean 4.33.1 with Lake and leanchecker, Git and Python 3.11 or later. No Mathlib dependency. From the root of a clean source checkout run

```sh
./formal/check.sh
```

The checker builds the Lean library, compares named declarations to [the exact axiom inventory](audit.json) and invokes Lean’s kernel checker for the whole module tree. The last command replays the root and all imports with `leanchecker --fresh`. For a clean checkout with repository, experiment and formal receipts, use `python3 scripts/reproduce.py --formal --output /tmp/TLCA-17-fresh-receipt` with an unused output name outside the checkout.

## Latest recursive-call tests

The [root](FrontierResearch.lean) includes 168 results under `FrontierResearch.StageTests`. The [combined checks](../results/recursive-call.md) cover the target split, conditional trace, fixed outer head, mixed carriers, actual stages, [two probes against the joint iterator](FrontierResearch/SharedIteration/Probes.lean), [finite tests of the quantified reader](FrontierResearch/SharedIteration/Quantified.lean), [one escape from every original list](FrontierResearch/OpenQueries/Escape.lean), [the handler test](FrontierResearch/HandlerProbes/Exclusion.lean), [escape from finite samples](FrontierResearch/LivePackage/Samples.lean), [the literal call sequence](FrontierResearch/FreshField/Calls.lean), [the recorded step](FrontierResearch/ExactStep/Cut.lean), [the live constructor exclusion](FrontierResearch/Layered/Exclusion.lean), [a different reply](FrontierResearch/ReplyRange/Witness.lean), [two reply families](FrontierResearch/ReplyFunctions/Examples.lean), selector reader, fixed arity and shared-input transfer. See the [scope table](../reviews/recursive-call.md). The [open examples at N(S)](../results/child-transform/ReaderCases.lean) and [reader compatibility tests](../experiments/selector-reader/Reader62.lean) are separate scripts.

For the first live constructor, start with `StageTests.live_exclusion` and `live_inhabited`. [The two interpretations](../notes/layered.md) check the open equation at the original constructor without using any history extraction. `exact_cut` states the separate, conditional theorem for any family. `exact_control`, `exact_samples` and `layered_control` expose the hypotheses and controls.

The [replacement reply](../notes/reply-range.md) tests the scope of this method. `reply_control` checks the term and both open laws. `reply_read` shows exact equality to the lower reader in one permitted environment. `reply_range` gives a sufficient condition for inequality on all environments of a specified form. None of the three asserts a full recursor for the replacement.

The [next argument](../notes/reply-functions.md) excludes every typed recursor for this replacement. `reply_family` allows an arbitrary fixed final map out of T(A). `pointwise_exclusion` and `pointwise_control` apply this with T(A) = A→A. `reply_tag` handles calls to q at the current type D. `factor_boundary` exhibits a typed example of the latter kind with no factorization of the first kind. Both arguments fix the rest of the constructor.

[Arbitrary type arguments](../notes/reply-growth.md) are covered by `package_call` when the package is the head. `growth_criterion` gives the more general sufficient condition. `compound_example` uses P D. `constant_limit` supplies one reply that can agree with every test on all constant packages in an environment chosen for that test.

[Recording all the tags](../notes/reply-finite.md) handles this same reply. `finite_reply` quantifies over finite sets that can depend on the lower environment. `reply_syntax` gives the [sufficient syntactic test](FrontierResearch/ReplyFinite/Syntax.lean). `wrapped_exclusion` and `wrapped_control` apply it. `all_tags` shows why a bound on tags alone fails for a term which uses a fresh local variable. `combined_reply` allows three different reasons for inequality in different environments. It still fixes the enclosing constructor.

[Testing the first map](../notes/reply-arguments.md) separates a reply that evades all three sufficient conditions at every private domain. `reply_necessary` fixes a sample before choosing the earlier description. `three_tests_fail` gives the counterexample and proves that no passing environment copies F. `argument_exclusion` and `argument_control` check the full law, recovery, iteration and a closed inhabitant for the [specified constructor](FrontierResearch/ReplyArguments/Term.lean).

[One fresh tag](../notes/cofinal.md) covers any typed reply which avoids the outer handler, with every other slot available. `without_outer_handler` checks this up to conversion. `earlier_results` allows the [Via](FrontierResearch/Cofinal/Exclusion.lean) rules for precomputed results. `handler_necessary` and `handler_limit` track what must happen to the same handler at every fresh tag for one copying environment. `nonconstant_pair` and `cofinal_control` check the [worked example](FrontierResearch/Cofinal/Example.lean) which distinguishes the two earlier packages.

[Fixed earlier inputs](../notes/fixed-prefix.md) gives the new order of choices in `fixed_prefix` and `fixed_handler`. The exclusion `masked_handler` admits occurrences of the handler inside arguments to calls headed by the input. See `gated_control` for the laws and `outside_transfer` for a copy of F outside the earlier certificate. The [second example](FrontierResearch/FixedPrefix/Separation.lean) in `single_sample` separates the two tests for one sample.

[One choice before every handler](../notes/paired-probes.md) uses `every_handler` to put the earlier inputs before the lower description, positive tag and handler. See `child_arguments` for the syntactic exclusion. The [example](FrontierResearch/PairedProbes/Choice.lean) and [checks](FrontierResearch/PairedProbes/Control.lean) give `selecting_child`, `child_scope` and `old_sample`. The limits `tag_limit` and `bottom_probe` distinguish returning bottom at every tag from equality to bottom and test the record of two bottom values.

[The child can be fixed to bottom](../notes/bottom-child.md) retains the original lower descriptions in `bottom_child` and `keep_descriptions`. The exclusion `local_arguments` also covers instantiation at local variables. See `local_child` for the open controls. The [two observations](FrontierResearch/BottomChild/Control.lean) give `off_tag_change` and `local_separation`.

[All replies at the indirect request](../notes/all-predicates.md) proves `arbitrary_reply` for the fixed constructor. See `one_observation` for the proof with one tag, `extension_family` and `shared_maps` for the common choice, and `total_map_test` for the separate obstruction. The [controls](FrontierResearch/AllPredicates/Control.lean) give `pointwise_limit`, `shell_controls` and `row_inhabited`.

[Combining child calls](../notes/combined-calls.md) proves `combined_calls`. The single environment in `every_child_call` supplies the key hypothesis of [assemble](FrontierResearch/CombinedCalls/Expression.lean). See `later_variable`, `combined_output`, `call_examples`, `outside_check` and `two_call_equations` for the test at Z, the output, and the controls.

[The literal instance](../notes/literal-test.md) uses one short System F term to test the whole policy. See `literal_term`, `literal_test`, `literal_ready` and `literal_all_closed`. The [controls](FrontierResearch/LiteralTest/Control.lean) supply `literal_controls`, `literal_actual` and `literal_request`.

[Selected calls](../notes/selected-calls.md) checks the step with Sel→Y at the joint constructor. See `selected_rule`, `selected_separation`, `selected_examples` and [`selected_fresh`](FrontierResearch/SelectedCalls/Fresh.lean). The latter holds at every carrier.

[Selected answers](../notes/selected-answers.md) asks what a program given all such answers can do with a fresh h. See `selected_answers` for an arbitrary body and `selected_reader` for P. [`selected_typing`](FrontierResearch/SelectedAnswers/Typing.lean) types both sides. [`selected_controls`](FrontierResearch/SelectedAnswers/Controls.lean) tests a chosen answer, a constant payload and direct access to h.

[The actual call](../notes/actual-answers.md) replaces h by R[Y] g, given the full P law and no separate access to g. See `actual_hidden`, `actual_observations`, `actual_typing`, `actual_visible` and [`actual_controls`](FrontierResearch/ActualAnswers/Controls.lean).

[Access to the step](../notes/restricted-step.md) compares a constant, a forward map and a pair of maps. The open comparison `restricted_head` needs no recursion hypothesis. See `restricted_direct` and `restricted_constructor` for the two exclusions assuming a factorization. See `restricted_answer` for a fresh child, `restricted_type` for the constructor case, [`restore_step`](FrontierResearch/RestrictedStep/Reverse.lean) for the reverse map, `restricted_examples` and `identity_fails` for the controls.

[Passing the function to the payload](../notes/delayed-input.md) gives the program the full step but treats h as fresh. [The interpretation theorem](FrontierResearch/DelayedInput/Typing.lean) is `delayed_typing`. See `delayed_feed`, `delayed_answer` and [`delayed_step`](FrontierResearch/DelayedInput/Step.lean) for the three comparisons, `delayed_types` for their open types and [`delayed_controls`](FrontierResearch/DelayedInput/Controls.lean) for the variable example. The alternative argument using normal forms is outside Lean.

[The actual call and the original payload](../notes/open-payload.md) gives an ordinary exclusion for every program at Joint.make. The four Lean declarations cover parts of the argument. [`payload_separate`](FrontierResearch/OpenPayload/Relay.lean) separates the two first maps at a fresh type. [`payload_controls`, `payload_isolated`, `payload_step`](FrontierResearch/OpenPayload/Controls.lean) give an inhabited test and a working identity, the isolated recursive call and the specialization at free r,p,j. The auxiliary normalization and head comparisons are outside Lean.

[Substituting actual arguments](../notes/substituted-reply.md) uses [`reply_substitution`](FrontierResearch/SubstitutedReply/Substitution.lean) for simultaneous substitution and [`substituted_miss`](FrontierResearch/SubstitutedReply/Handler.lean) for the impossibility of obtaining a fresh handler. [`reply_inputs` and `reply_controls`](FrontierResearch/SubstitutedReply/Controls.lean) test both sides of the independence condition. The [application to constructors](../notes/late-observation.md) is an ordinary proof.

[The paired range test](../notes/paired-range.md) uses [`paired_miss`](FrontierResearch/PairedRange/Slots.lean) in arbitrary finite contexts satisfying the slot conditions. [`paired_contexts`](FrontierResearch/PairedRange/Controls.lean) checks the same handler value at the old and the late type. The relation on pairs, its use on iterators and termination of the tests are outside Lean.

## Read the statement first

Start with `FrontierResearch.Retractions` in the [public declarations](FrontierResearch.lean).

- [Case](FrontierResearch/OpenResidual/Case.lean) proves typing of the four closed terms and three equations. Its `Check` returns proofs in `Has` and `Conv`. Exhaustion returns reflexivity. [Bridge](FrontierResearch/OpenResidual/Bridge.lean) supplies the exact same N to both arguments of the stream construction.
- [Consequences](FrontierResearch/Mutual/Consequences.lean) separates zero from any successor and rules out every isomorphism using [Axes](FrontierResearch/Axes/Programs.lean).
- [Readers](FrontierResearch/Mutual/Readers.lean) combines [two reader retractions](FrontierResearch/FiniteSpecialisation/Reader.lean) with [open pairing](FrontierResearch/BooleanPairing/Proper.lean) and [table separation](FrontierResearch/PolymorphicMatching/Paths.lean). The flag true selects P and false selects the Boolean reader. In a path the bit false follows the first child by sampling Church true. The two flags have different roles.
- [Separation](FrontierResearch/FiniteSpecialisation/Separation.lean) and [Full](FrontierResearch/BooleanPairing/Full.lean) exclude the full equation even at the modified carrier with a map to the empty type. [Unroll](FrontierResearch/BooleanPairing/Unroll.lean) shows that consecutive calls always differ.
- The [article](../output/pdf/open-retractions.pdf) uses typed contractions. Lean separates endpoint typing from raw conversion. The arbitrary list of arguments is an ordinary proof. See the [review](../reviews/retractions.md) and [check record](../results/retractions.md).

- [SystemF](FrontierResearch/SystemF.lean) defines finite types and explicit terms with separate de Bruijn indices. Instantiation is capture avoiding. Type abstraction lifts the context. `Conv` is the raw congruence generated by term and type βη. Typing is imposed separately on the maps. A negative theorem for this relation allows arbitrary intermediate raw terms. No semantic equality is an equation rule.
- [Mendler](FrontierResearch/Mendler.lean) specializes the open R equation at one typed step. [Split](FrontierResearch/Split.lean) defines the one-sided embedding and the reverse pair. [Erase](FrontierResearch/Erase.lean) takes a collision to [untyped syntax](FrontierResearch/Pure.lean). [Model](FrontierResearch/Model.lean) separates the two variables.
- The carrier bound uses a different interpretation of type application. [Meaning](FrontierResearch/Tags/Meaning.lean) passes an extra tag. [Conversion](FrontierResearch/Tags/Conversion.lean) validates βη under arbitrary closed values. [Typing](FrontierResearch/Tags/Typing.lean) interprets all quantified instantiations. [Spine](FrontierResearch/Tags/Spine.lean) bounds the support of failure. [Witness](FrontierResearch/Tags/Witness.lean) needs one more tag. [Bound](FrontierResearch/Tags/Bound.lean) combines the results.
- [Public declarations](FrontierResearch.lean) include inhabited identity and reverse embeddings, a capture check and negative controls. The proof of separation uses a filter model instead of invoking confluence. The standard Lean axioms listed in the inventory pertain to the metatheory. There are no admitted object-language rules.

The main embedding test uses the strictly positive P. The later case test also follows from the positive operator G by an [ordinary derivation](../sources/stream.md). The case proofs start with two open equations. The [Scott calculation](FrontierResearch/Scott/Rule.lean) now derives those equations from a separate instance at G(N). The negative results leave arbitrary carriers and unrestricted programs together open.

## A nested callback

[Early](FrontierResearch/Worlds/Early.lean) combines a local predicate with the full test. [Callback](FrontierResearch/Worlds/Callback.lean) proves the polarity result exported as `callback_bound`. The [single-stage counterexample](FrontierResearch/Tags/Boundary.lean) remains part of the audit. It concerns arbitrary semantic values. The two-stage theorem instead uses the typing derivation of the proposed encoder.

## Four coordinates

[Relation](FrontierResearch/Lattice/Relation.lean) checks typing and arbitrary instantiation for four inputs. [Profile](FrontierResearch/Lattice/Profile.lean) computes the observations and their independence from the term arguments. [Selection](FrontierResearch/Lattice/Selection.lean) compares responses at full profiles. [Support](FrontierResearch/Lattice/Support.lean) handles the larger set of inputs allowed by a smaller set of tags. [Exclusion](FrontierResearch/Lattice/Exclusion.lean) gives the witness and contradiction. The root exports `square_bound` and `square_controls`.

## Bound answers

[Relation](FrontierResearch/Lattice/Relation.lean) accepts sets of tag and candidate pairs. The instantiation lemma `allowed` uses the existing pair for variables and the unrestricted default for every compound type. [Three](FrontierResearch/Binder/Three.lean) extends the selection proof to three private tags. [Bound](FrontierResearch/Binder/Bound.lean) tests arbitrary default instances and a chosen private instance separately. The root exports `bound_callback` and `bound_controls`.

## Quantifiers returning their own variable

[Spine](FrontierResearch/Returning/Spine.lean) tracks the final variable under arbitrary binders. A private tag is paired only with the total candidate. A binder that returns its variable needs no private tag. [Bound](FrontierResearch/Returning/Bound.lean) constructs the witness and proves the exclusion exported as `returning_bound`. The root also exports `returning_controls`. The proofs of C003 and the counterexample C004 keep their original semantics.

## Words of type arguments

[Words](FrontierResearch/Tuples/Words.lean) interprets spikes and profiles. [Inputs](FrontierResearch/Tuples/Inputs.lean) tests all term inputs along each word. [Events](FrontierResearch/Tuples/Events.lean) finds one tag whose event has zero change. [Remove](FrontierResearch/Tuples/Remove.lean) bounds partially tested arguments and [Bound](FrontierResearch/Tuples/Bound.lean) proves the contradiction. See `tuple_bound`, `tuple_controls` and `mendler_restrictions` in the root. The last theorem applies the exclusions directly to the source step hypothesis.

## A limit of the argument

[Composition](FrontierResearch/Chain/Compose.lean) shows that one semantic callback can require every listed nondefault tag. The declaration `composition_obstruction` concerns preservation of the balance relation. It makes no assertion that the model value is a term.

## Recursor typing

[Truth](FrontierResearch/Truth/Recursor.lean) interprets arbitrary instantiations as propositions in Lean. The conclusions `recursor_false` and `recursor_uninhabited` use only the type of R. The `truth_controls` declaration proves the contrast between the closed function carrier of the composition example and the entire word family.

## Arbitrary function order below one answer

[Rows](FrontierResearch/Fibre/Rows.lean) proves finiteness of the set of row predicates. [Body](FrontierResearch/Fibre/Body.lean) checks the grammar and shows that the extra choice does not change its interpretation at a fixed assignment. [Window](FrontierResearch/Fibre/Window.lean) isolates one observation. [Encode](FrontierResearch/Fibre/Encode.lean) proves that decoding reflects that observation. [Bound](FrontierResearch/Fibre/Bound.lean) constructs the impossible sequence. The public declarations `finite_body` and `finite_answer` assume only the syntactic grammar and, in the second case, the result variable test. The `finite_controls` declaration checks two higher-order examples.

## A separately quantified input

[Relation](FrontierResearch/Six/Relation.lean) checks the typing rules for six entries. [Argument](FrontierResearch/Six/Argument.lean) proves that five entries can be copied at a closed prenex type. [Balance](FrontierResearch/Six/Balance.lean) compares observations on the five protected entries. [Guard](FrontierResearch/Six/Guard.lean) constructs lower and upper bounds and [Drop](FrontierResearch/Six/Drop.lean) proves that an arbitrary callback still passes when one tag is omitted. [Carrier](FrontierResearch/Six/Carrier.lean), [Probe](FrontierResearch/Six/Probe.lean) and [Bound](FrontierResearch/Six/Bound.lean) give the embedding contradiction. See `independent_argument` and `independent_controls`.

[Infinite](FrontierResearch/Six/Infinite.lean) proves that the previous finite-row condition really does fail for the Church numeral argument in the four-place interpretation. [Missing](FrontierResearch/Six/Missing.lean) checks that the new six-place relation can strictly enlarge when one tag is dropped. The exports are `numeral_rows` and `strict_restriction`.

## Restrictions on instantiation

[Program](FrontierResearch/Instances/Program.lean) defines `uses us k m`. The list us contains the fixed instances to use under k layers of type abstraction. A variable always qualifies. A compound must come from this list after weakening, and its binders must each have a single sign. Type annotations on term abstractions need no such test.

[Table](FrontierResearch/Instances/Table.lean) proves finiteness at arbitrary types for each finite table of the given kind. [Variance](FrontierResearch/Instances/Variance.lean) proves stability at the selected instances. [Bound](FrontierResearch/Instances/Bound.lean) uses just the open left inverse. [Controls](FrontierResearch/Instances/Controls.lean) checks an inhabited reverse pair, index shifts, and a mixed binder whose relation really changes. The public statements are `instance_bound`, `instance_controls` and `mixed_binder_changes`.

## The open computation at a fresh result type

[Law](FrontierResearch/Algebra/Law.lean) shifts the terms under a fresh type variable Y and two term variables g and x. [Typing](FrontierResearch/Algebra/Typing.lean) checks both sides at Y. [Observe](FrontierResearch/Algebra/Observe.lean) reduces a failed test to the final type variable. [Step](FrontierResearch/Algebra/Step.lean) uses that test in the step supplied to R. [Bound](FrontierResearch/Algebra/Bound.lean) proves that related codes give related inputs without requiring T or P(T) as an entry in the list.

[Collect](FrontierResearch/Algebra/Collect.lean) extracts the shared list from either pair of programs. [Controls](FrontierResearch/Algebra/Controls.lean) exhibits terms of the required types at ∀B. B and excludes the open computation for this pair. The public declarations are `map_instance_required`, `recursor_instance_required`, `recursor_instance_control` and `open_rule_typed`.

## The receiving quantifier

[Sites](FrontierResearch/Rectangles/Sites.lean) records the application in the actual typing context. [Spine](FrontierResearch/Rectangles/Spine.lean) retains one input pair per direct use of a variable as a domain. [Uniform](FrontierResearch/Rectangles/Uniform.lean) counts predicates with the left and right choices included in their respective inputs. [All](FrontierResearch/Rectangles/All.lean) proves finiteness for every type, even though the choices range over infinitely many pairs. [Typing](FrontierResearch/Rectangles/Typing.lean) and [Bound](FrontierResearch/Rectangles/Bound.lean) prove the two restrictions. See `map_site_required`, `recursor_site_required`, `receiver_controls` and `pair_family_finite`.

## A single instance at the Church type

[Pack](FrontierResearch/Halving/Pack.lean) uses tags 1 and 2 to hold two values. [Successor](FrontierResearch/Halving/Successor.lean) and [Step](FrontierResearch/Halving/Step.lean) prove that the update preserves every related tuple. [Descent](FrontierResearch/Halving/Descent.lean) checks the closed term J, reads both halves and distinguishes zero and one in either order. [Bound](FrontierResearch/Halving/Bound.lean) concludes that each numeral needs its own row whenever J passes. See `halving_controls`, `halving_exact`, `halving_infinite` and `halving_fails`. These statements limit the method.

## Following constructor inputs

[Tree](FrontierResearch/Height/Tree.lean) and [Node](FrontierResearch/Height/Node.lean) implement the accessible trees and a semantic step using the recursive call. [Transfer](FrontierResearch/Height/Transfer.lean) applies the raw equation with an arbitrary closed value for the input. [Chain](FrontierResearch/Height/Chain.lean) and [Bound](FrontierResearch/Height/Bound.lean) rule out a passing upper bound for the constant-input chain. The exports are `constructor_descent`, `constructor_chain` and `constructor_live`. The first and last need only the type of R and the equation. The chain also uses the type of C.

[Iterator](FrontierResearch/Height/Iterator.lean) verifies the same test for a particular iterator with no decoder. [Head](FrontierResearch/Height/Head.lean) checks a pair of typed terms where substituting the constructor exposes the correct head but the equation fails. See `iterator_descent_control` and `head_control`. The definition of `select` serves only as a raw substitution in the refutation.

## The Mendler iterator

[Shape](FrontierResearch/MIterator/Shape.lean) gives the wider grammar and proves the two variance directions. [Inverse](FrontierResearch/MIterator/Inverse.lean) reduces all tests at the default tag to one inverse image per pair of functions. [Default](FrontierResearch/MIterator/Default.lean) includes these two functions in the inputs of the relation. [Count](FrontierResearch/MIterator/Count.lean) handles all tags with independent parameters. [Bound](FrontierResearch/MIterator/Bound.lean) applies the one-way transfer in [maskedWith](FrontierResearch/Fibre/Window.lean). The old interface `Body.masked` follows by using its two-way transfer in the required direction. See `negative_step_bound` and `mendler_iterator_bound`.

[Example](FrontierResearch/MIterator/Example.lean) verifies the actual closed constructor and iterator, their open equation and the absence of any embedding. [Limits](FrontierResearch/MIterator/Limits.lean) tests both signs. The public controls are `mendler_iterator_control`, `inverse_image_limit` and `step_direction_limit`.

## From an open case operation to P

[Case](FrontierResearch/Stream/Case.lean) specifies the two variable equations at just one result type. The type of a position after adding an entry may differ. [Programs](FrontierResearch/Stream/Programs.lean) and [Split](FrontierResearch/Stream/Split.lean) check typing and open βη conversion. See `case_embedding` and `case_test`. Only the latter specializes both position types to the same N. It is conditional.

[Example](FrontierResearch/Stream/Example.lean) supplies genuine operations with unequal position types and inhabited sequences. [Raw](FrontierResearch/Stream/Raw.lean) forces injectivity and separation from zero. [Church](FrontierResearch/Stream/Church.lean) finds two distinct raw values with the same usual Church successor. The exports are `case_control`, `case_successor` and `church_successor_control`.

## Can one keep the same type of positions?

[Relation](FrontierResearch/Positions/Relation.lean) checks unrestricted typing with two tags. [Body](FrontierResearch/Positions/Body.lean) counts the possible observations and shows that lists of arguments detect every failure. [Mask](FrontierResearch/Positions/Mask.lean) makes every step from bottom nonempty. [Reflect](FrontierResearch/Positions/Reflect.lean) uses the open successor law to recover any such observation. [Bound](FrontierResearch/Positions/Bound.lean) forces a repeated row. The conclusions `no_body_case` and `no_church_case` quantify over all three programs. The `case_laws_separately` control keeps the Church type, zero and step fixed while using different case programs for the two laws.

## Several spine binders

[Binary typing](FrontierResearch/Positions/Relation.lean) allows independent left and right tag values at a common index. The two-tag proof uses identical tags. [Shape](FrontierResearch/Markers/Shape.lean) gives the new grammar and the inclusion of all prenex types. [Cut](FrontierResearch/Markers/Cut.lean) keeps all orders of private tags. [Trace](FrontierResearch/Markers/Trace.lean) extracts a failed test. [Count](FrontierResearch/Markers/Count.lean) and [Transfer](FrontierResearch/Markers/Transfer.lean) reduce the contradiction to a finite set of rows. [Live](FrontierResearch/Markers/Live.lean) compares greatest and private tags to preserve nonemptiness. [Reflect](FrontierResearch/Markers/Reflect.lean) and [Bound](FrontierResearch/Markers/Bound.lean) conclude by descent. See `no_spine_case` and `no_prenex_case`.

[Examples](FrontierResearch/Markers/Example.lean) check an unused binder, both orders of two tags, repetition, omission, a closed term with a binder under an arrow and a position type outside the grammar. See `interleaved_case_control` and `marker_control`.

## A callback taking a polymorphic argument

[Setup](FrontierResearch/Continuation/Setup.lean) defines the type ∀A.(M→A)→A, the tests and the operation that stores one response. [Response](FrontierResearch/Continuation/Response.lean) derives nonemptiness. [Graph](FrontierResearch/Continuation/Graph.lean) compares any callback with the identity. [Inner](FrontierResearch/Continuation/Inner.lean) analyzes M = ∀B.S(B) when S has only arrows and B. [Observe](FrontierResearch/Continuation/Observe.lean) uses token and argument tests. [Reflect](FrontierResearch/Continuation/Reflect.lean) recovers comparisons through the case branch and [Bound](FrontierResearch/Continuation/Bound.lean) counts four rows per successor. See `no_continuation_case`.

[Example](FrontierResearch/Continuation/Example.lean) uses Church M. The result `wrapped_church_control` includes a typed closed term and membership checks against both earlier grammars. The result `infinite_continuation_tests` verifies infinite row counts at M and at the whole type for these very tests.

## From one open rule to the Scott tests

[Rule](FrontierResearch/Scott/Rule.lean) checks G(X) = ∀A.A→(X→A)→A and the result choice G(N). The constructor must retain any variable of type G(N). [Case](FrontierResearch/Scott/Case.lean) obtains the two equations at E and [Predecessor](FrontierResearch/Scott/Predecessor.lean) uses N as result, constructs the reverse retraction and proves reflection under binary policies. See `scott_from_mendler`, `scott_mutual`, `scott_predecessor` and `scott_reflects`.

The theorem `no_scott_rule` applies the earlier carrier exclusions, using the same closed N for both positions. [Control](FrontierResearch/Scott/Control.lean) checks an inhabited example with different position types and an operation that fixes both constructors but fails on a variable. See `scott_controls`.

## Counting type arguments under an isomorphism

[Prime](FrontierResearch/Axes/Prime.lean) and [Order](FrontierResearch/Axes/Order.lean) recover argument positions from inclusion between closed values. [Probe](FrontierResearch/Axes/Probe.lean) identifies universal positions at just one tag. [Programs](FrontierResearch/Axes/Programs.lean) applies the count to programs with free type parameters. See `iso_position`, `iso_spine`, `iso_obstruction` and `iso_escape`.

[Example](FrontierResearch/Axes/Example.lean) tests the exchange of two type arguments and a one-sided embedding with fewer result binders. See `iso_controls`.

## A fixed type for arbitrary finite lengths

[Word](FrontierResearch/Packing/Word.lean) defines the source and target types. [Compute](FrontierResearch/Packing/Compute.lean) proves the two equations at numerals. [Encode](FrontierResearch/Packing/Encode.lean) proves that only the finite prefix matters. [Split](FrontierResearch/Packing/Split.lean) uses agreement inside the encoder to obtain an actual open inverse equation. See `pack_words` and `pack_unbounded`.

[Control](FrontierResearch/Packing/Control.lean) counts source and target binders and leaves, checks inhabitation, rules out reverse embeddings at eligible answers and refutes the open successor law at the empty answer. See `pack_controls`, `pack_reverse` and `pack_boundary`.

## Finite layers at one target

[Action](FrontierResearch/Tower/Action.lean) records the exact type substitution, typing and βη hypotheses. [State](FrontierResearch/Tower/State.lean) defines the paired fold. [Layers](FrontierResearch/Tower/Layers.lean) proves recovery and rebuilding at every level. [Rank](FrontierResearch/Tower/Rank.lean) supplies a seed without any inverse equation and excludes natural ranks with both stated properties. See `tower_layers` and `tower_rank`.

[Option](FrontierResearch/Tower/Option.lean) discharges every action hypothesis for G. [Control](FrontierResearch/Tower/Control.lean) checks an inhabited example, domain counts, a constant map that fails the seed inverse law, and loss on arbitrary data. [Branch](FrontierResearch/Tower/Branch.lean) refutes every decoder for the particular G constructor. See `tower_scott`, `tower_example`, `tower_loss` and `tower_no_decoder`.

## The usual Mendler iterator

[Iterator](FrontierResearch/Hidden/Iterator.lean) proves both types and the open iteration equation for any one-variable body. [Raw](FrontierResearch/Hidden/Raw.lean) checks the raw projection, attempted recursive equation and invalid identity judgment. See `hidden_iterator`, `hidden_raw` and `hidden_injects`.

[Test](FrontierResearch/Hidden/Test.lean) separates two children. [Hide](FrontierResearch/Hidden/Hide.lean) relates the corresponding encoded inputs by choosing the relation at the hidden type separately for each pair of steps. [Bound](FrontierResearch/Hidden/Bound.lean) excludes a typed predecessor. [Choice](FrontierResearch/Hidden/Choice.lean) extends this to a decoder with the standard iteration equation under the projection hypothesis. [Example](FrontierResearch/Hidden/Example.lean) and [Control](FrontierResearch/Hidden/Control.lean) check G, P, identity and constant bodies. See `hidden_predecessor`, `hidden_decoder`, `hidden_shapes` and `hidden_controls`.

## The full recursion rule and the two maps

[Live](FrontierResearch/Interaction/Live.lean) checks nonempty output at bottom for arbitrary bodies. [Rule](FrontierResearch/Interaction/Rule.lean) types the full open equation at G and derives the specialized decoder. See `recursion_nonempty` and `recursion_scott`.

[Read](FrontierResearch/Interaction/Read.lean) and [Observe](FrontierResearch/Interaction/Observe.lean) give the two maps. [Closed](FrontierResearch/Interaction/Closed.lean) builds the candidate testing all predecessor depths. [Exclude](FrontierResearch/Interaction/Exclude.lean) rules out all open successor chains and both inverse laws. See `recursion_misses` and `recursion_inverses`.

[Commute](FrontierResearch/Interaction/Commute.lean), [Data](FrontierResearch/Interaction/Data.lean) and [Control](FrontierResearch/Interaction/Control.lean) check conversion on constructors, disagreement on variables, agreement on numerals and examples without the recursion hypothesis. See `recursion_nonunique`, `recursion_data`, `recursion_generated` and `recursion_controls`.

## Testing the exact carrier

[Code](FrontierResearch/Diagonal/Code.lean) interprets compound type arguments by entire type trees. [Sub](FrontierResearch/Diagonal/Sub.lean) and [Sound](FrontierResearch/Diagonal/Sound.lean) validate raw substitution and all four conversion rules. [Receiver](FrontierResearch/Diagonal/Receiver.lean) recovers arbitrary predicates at safe binders. [Sites](FrontierResearch/Diagonal/Sites.lean) tests the actual type application in context.

[Loop](FrontierResearch/Diagonal/Loop.lean) tests the map into N and calls the recursive argument. [Transfer](FrontierResearch/Diagonal/Transfer.lean) and [Carrier](FrontierResearch/Diagonal/Carrier.lean) give exclusions based on the carrier alone. See `diagonal_necessary`, `diagonal_replace`, `diagonal_recursor`, `diagonal_carrier` and `diagonal_impossible`.

[Example](FrontierResearch/Diagonal/Example.lean), [Failure](FrontierResearch/Diagonal/Failure.lean) and [Pattern](FrontierResearch/Diagonal/Pattern.lean) check two inhabited program types with no law, a failed transfer for the iterator and a failed instantiation at a proper pattern. See `diagonal_example`, `diagonal_iterator`, `diagonal_pattern` and `diagonal_application`.

## Several distinct types

[Supply](FrontierResearch/Probes/Supply.lean) constructs fresh rigid types. [Values](FrontierResearch/Probes/Values.lean) builds a test for each. [Constructor](FrontierResearch/Probes/Constructor.lean) proves that c passes the smaller tests and [Transfer](FrontierResearch/Probes/Transfer.lean) recovers the large one under a polarity condition. See `probes_constructor`.

[Recursor](FrontierResearch/Probes/Recursor.lean), [Step](FrontierResearch/Probes/Step.lean) and [Call](FrontierResearch/Probes/Call.lean) give the contradiction in [Bound](FrontierResearch/Probes/Bound.lean). See `probes_recursor`, `probes_exclusion` and `probes_iterators`.

[Example](FrontierResearch/Probes/Example.lean) shows why two tests suffice at the first iterator. [Mixed](FrontierResearch/Probes/Mixed.lean) adds a single quantified argument. [Handler](FrontierResearch/Probes/Handler.lean), [Failure](FrontierResearch/Probes/Failure.lean) and [Control](FrontierResearch/Probes/Control.lean) show why even arbitrarily long finite lists can fail. See `probes_two`, `probes_mixed` and `probes_no_transfer`.

## Several results of one handler

[Palette](FrontierResearch/Joins/Palette.lean) retains the direct inputs of a failed binder test while deleting a code. [Transfer](FrontierResearch/Joins/Transfer.lean) uses it under a polarity condition. [Probe](FrontierResearch/Joins/Probe.lean) checks the answers of a handler. [Pattern](FrontierResearch/Joins/Pattern.lean) preserves the relevant paths under closed substitution. [Constructor](FrontierResearch/Joins/Constructor.lean) and [Recursor](FrontierResearch/Joins/Recursor.lean) check each program. The local observation criterion in [Criterion](FrontierResearch/Joins/Criterion.lean) gives the exclusions in [Bound](FrontierResearch/Joins/Bound.lean). See `joins_criterion`, `joins_constructor`, `joins_recursor`, `joins_exclusion` and `joins_mixed`.

[Relay](FrontierResearch/Joins/Relay.lean) changes B to P(B) in one domain. [Lookup](FrontierResearch/Joins/Lookup.lean) and [Failure](FrontierResearch/Joins/Failure.lean) show why this lets a typed constructor defeat the new method. See `joins_relay` and `joins_no_transfer`.

## Four type tags and iterated families

[Tag](FrontierResearch/Finite/Tag.lean) and [Conversion](FrontierResearch/Finite/Conversion.lean) transform raw terms. [Typing](FrontierResearch/Finite/Typing.lean) checks the new values against their original types. See `finite_transport`, `finite_collision` and `finite_typing`.

[Words](FrontierResearch/Finite/Words.lean), [Family](FrontierResearch/Finite/Family.lean) and [Count](FrontierResearch/Finite/Count.lean) prove `finite_spare` separately for each family. [Pack](FrontierResearch/Finite/Pack.lean) and [Handler](FrontierResearch/Finite/Handler.lean) give all the requested answers in `finite_replies`. [Transfer](FrontierResearch/Finite/Transfer.lean), [Probe](FrontierResearch/Finite/Probe.lean) and [Policy](FrontierResearch/Finite/Policy.lean) prove the semantic premises of the [exclusion](FrontierResearch/Finite/Exclusion.lean). See `finite_exclusion` and `finite_relay` for the unrestricted depth parameter and the inhabited depth-one case.

## First-order functions of the answer

[Relation](FrontierResearch/Rows/Relation.lean) and [Typing](FrontierResearch/Rows/Typing.lean) give `rows_typing` with diagonal type arguments and simultaneous term arguments. [Path](FrontierResearch/Rows/Path.lean) specifies the exact grammar. [Count](FrontierResearch/Rows/Count.lean) proves `rows_count` by comparing one auxiliary coordinate. [Gather](FrontierResearch/Rows/Gather.lean) and [Transfer](FrontierResearch/Rows/Transfer.lean) use `rows_spare` for one deletion after the whole list of inputs is fixed.

[Select](FrontierResearch/Rows/Select.lean) reads an input of greatest depth. [Handler](FrontierResearch/Rows/Handler.lean) gives `rows_replies`. [Criterion](FrontierResearch/Rows/Criterion.lean) needs accessibility only on the main coordinate. It uses [transport](FrontierResearch/Finite/Conversion.lean) on raw terms. The Lean theorem allows an independent constructor input type and step body. Specializing these to F(N) and F(X) gives the stated result. See [Exclusion](FrontierResearch/Rows/Exclusion.lean) for `rows_exclusion` and [Control](FrontierResearch/Rows/Control.lean) for `rows_inhabited` at every list, including the empty list. The counterexamples in [Unary](FrontierResearch/Rows/Unary.lean) and [Boundary](FrontierResearch/Rows/Boundary.lean) give `rows_unary` and `rows_higher`. They concern semantic functions.

## Functions of arbitrary simple order

The [typing proof](FrontierResearch/Growth/Typing.lean) gives `growth_typing` at stage zero for closed programs. Its open version tests all future stages at binders. The [input and test](FrontierResearch/Growth/Peak.lean) and [order lemma](FrontierResearch/Growth/Order.lean) give `growth_strict`. See [Comparison](FrontierResearch/Growth/Comparison.lean) for `growth_comparison` and [List](FrontierResearch/Growth/List.lean) for `growth_common`. These use an arbitrary simple type built from B and arrows.

The [probe](FrontierResearch/Growth/Probe.lean) gives `growth_probe` and `growth_finite` under different assumptions at the reserved tag. [Policy](FrontierResearch/Growth/Policy.lean) establishes the typing conditions without assuming either program already passes in the larger test. The [open computation](FrontierResearch/Growth/Self.lean) forces `growth_unbounded` for the transformed law. [Exclusion](FrontierResearch/Growth/Exclusion.lean) combines this with typing and [transport](FrontierResearch/Finite/Conversion.lean) for `growth_exclusion`. The constructor input type and step body can be independent. [Control](FrontierResearch/Growth/Control.lean) proves `growth_inhabited` for every list at F(X)=X and `growth_quantified` for the semantic enumerator at ∀Z.Z→B.

## Mixed lists of functions and type choices

[Path](FrontierResearch/Arrays/Path.lean) specifies the grammar. [Typing](FrontierResearch/Arrays/Typing.lean) proves `arrays_typing` with the assigned sequence at a variable and the constant sequence for N or O at a compound type. [Uniform](FrontierResearch/Arrays/Uniform.lean) proves `arrays_uniform` and the moving-failure control `arrays_moving`. [Comparison](FrontierResearch/Arrays/Comparison.lean) gives `arrays_comparison` at all simple orders. The [word count](FrontierResearch/Arrays/Bound.lean) and [joint estimate](FrontierResearch/Arrays/List.lean) give `arrays_budget` and `arrays_common`. The offset can depend on the actual argument list.

[Probe](FrontierResearch/Arrays/Probe.lean) proves `arrays_missing`. [Policy](FrontierResearch/Arrays/Policy.lean) permits every sequence within the finite alphabets at the total candidate. [Exclusion](FrontierResearch/Arrays/Exclusion.lean) gives `arrays_identity` and `arrays_exclusion`. It suffices to have accessibility in every sufficiently large copy. As before, the constructor input and step body can be specialized to F(N) and F(X). [Control](FrontierResearch/Arrays/Control.lean) gives `arrays_inhabited` for every list, `arrays_coverage` for both earlier families and `arrays_mixed` for the displayed higher-order and quantified pair.

## Closed subtrees

[Patterns](FrontierResearch/ProperSubtree/Patterns.lean) compares each supplied predicate with that of the inserted subtree in the direction needed at the hole. [Policy](FrontierResearch/ProperSubtree/Policy.lean) permits every actual type instance, including those under binders. [Law](FrontierResearch/ProperSubtree/Law.lean) gives the contradiction at a fresh result tag. See `components_positive`, `components_empty`, `components_identity` and the conditional `components_exact` in the [exports](FrontierResearch.lean).

[Interval](FrontierResearch/ProperSubtree/Interval.lean), [Approx](FrontierResearch/ProperSubtree/Approx.lean) and [Identity](FrontierResearch/ProperSubtree/Identity.lean) prove the fixed point using agreement on closed values. [Selector](FrontierResearch/ProperSubtree/Selector.lean) refutes the same arbitrary-union property for two projections. See [C039](../research/claims/C039.md) and the [controls](FrontierResearch/ProperSubtree/Control.lean).

## Abstract child with a reader

[Next](FrontierResearch/PositiveEncoding/Children.lean) needs only the open successor law. [Case](FrontierResearch/Stream/Case.lean) includes the zero law too. At the fixed word-reader type, `packages_separate` and `packages_live` exclude Next. The [signal test](FrontierResearch/PositiveEncoding/Signal.lean) and [general builder](FrontierResearch/PositiveEncoding/Relay.lean) require both laws. In particular, “C021 successor” in the signal header means a successor in a full Case. The outer handler in `packages_relay_typed` always takes a word reader, even if the internal builder uses another Q. The last calculation of Section 80 and [E001](../experiments/records/E001.md) are separate from the Lean proof. See [C040](../research/claims/C040.md).

## Negative choices inside an ordinary input

[Grammar](FrontierResearch/NegChoices/Grammar.lean) tests negative polarity at a domain of H. The [comparison](FrontierResearch/NegChoices/Comparison.lean) gives `negative_comparison` and `negative_domains` at every stage. [Path.neg](FrontierResearch/Arrays/Path.lean) adds these ordinary arguments to the same list type as before. Thus `arrays_exclusion` and `arrays_inhabited` also give [C038](../research/claims/C038.md). The [controls](FrontierResearch/NegChoices/Control.lean) check the three-entry list and the failure of comparing arbitrary raw functions by application. [Boundary](FrontierResearch/NegChoices/Boundary.lean) gives `negative_boundary` and `negative_concrete`. Its semantic input need not be definable.

## A selector at both signs

[Increasing unions](FrontierResearch/SelectorUnions/Chains.lean) and [recovery](FrontierResearch/SelectorUnions/Recovery.lean) give the exact predicate at the two-input selector. [Law](FrontierResearch/SelectorUnions/Law.lean) verifies `selector_fixed`, `selector_both` and `selector_exclusion`. The [controls](FrontierResearch/SelectorUnions/Control.lean) distinguish increasing from arbitrary unions and exhibit both signs, an open type instance under binders, and four closed inhabitants. [C041](../research/claims/C041.md) requires safe negative binders in the carrier.

## Two selectors together

[Theorem 38](../research/claims/C043.md) uses the new exports from `mixed_recovery` through `mixed_option`. [Bounds](FrontierResearch/MixedSelectors/Bounds.lean) and [Tags](FrontierResearch/MixedSelectors/Tags.lean) solve both coordinates with cuts at partial tags. [Law](FrontierResearch/MixedSelectors/Law.lean) covers every actual type argument and [Boundary](FrontierResearch/MixedSelectors/Boundary.lean) rejects the two old policies combined literally. [Inhabited](FrontierResearch/MixedSelectors/Inhabited.lean) supplies a closed value and both typed programs. The conclusion refutes the open rule under the two structural conditions.

## Changing a call

[Theorem 39](../research/claims/C042.md) is an ordinary proof. The six exports from `changed_typed` through `changed_zero` cover the indicated family, base and child heads of the successor and case operations in an extra term context. In [Point](FrontierResearch/ChildTransform/Point.lean) the answer is the carrier itself. [Head](FrontierResearch/ChildTransform/Head.lean) uses the original answer E. The paper supplies the head analysis of Q, decoding and the relational comparisons connecting these results. There is no Lean theorem of the entire transfer here.

## Finite arities and one fixed reader

[Theorem 40](../research/claims/C045.md) is checked by [FiniteSelectors.noRule](FrontierResearch/FiniteSelectors/Law.lean), exported as `FrontierResearch.selectors_exclusion`. The finite list comes from the type. [Recovery](FrontierResearch/FiniteSelectors/Recovery.lean) proves the fixed point, [Programs](FrontierResearch/FiniteSelectors/Programs.lean) supplies inhabited controls, and [Control](FrontierResearch/FiniteSelectors/Control.lean) tests an actual instance and two incompatible choices at zero. The [verification](../results/selectors.md) covers the root and all imports.

For [Theorem 41](../research/claims/C044.md), [DirectCall](FrontierResearch/ChildTransform/DirectCall.lean) checks the direct program and body and two exclusions. `FrontierResearch.direct_handler` assumes `Facts`, `Transfers` and `Outer`. It extracts two answers of one handler. `direct_control` witnesses the abstract assumptions. [Point](FrontierResearch/ChildTransform/Point.lean) excludes the word cases at answer W with any extra term context. No declaration combines these into the full paper theorem. See the [remaining mathematical steps](../results/direct.md).

[From paired membership to failure of the open law](../notes/paired-law.md) isolates the [semantic hypothesis](FrontierResearch/PairLaw/Policy.lean). The [criterion](FrontierResearch/PairLaw/Criterion.lean) is exported as `paired_law`. It needs the actual constructor pair to pass at Joint.N. [The range lemma](FrontierResearch/PairLaw/Range.lean) supplies a separate choice at the iterator. [Controls](FrontierResearch/PairLaw/Control.lean) include a passing constructor and two genuine responses whose mixed pair fails. These declarations do not prove that every constructor passes.

[The filtered interpretation](../notes/filtered-pairs.md) now proves the remaining premise. See [Admission](FrontierResearch/FilteredPairs/Admission.lean) and the public exports `joint_membership`, `joint_exclusion`, `joint_examples`, `joint_trial`. The first two quantify over all closed constructors on Joint.N. The third checks open recovery and iteration at one constructor. The fourth compares the two interpretations on a single trial.
