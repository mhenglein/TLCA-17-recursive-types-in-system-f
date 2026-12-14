# Can the switched binder pass a separate price test?

14 December 2026 · 17-ARBITRARY · A137 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7715283009) · base 84f684d0c8dd070288a7872c024de467f641baa7

## Plan

Keep H fixed. In [C132](marker-changes.md) the whole token conserves C119 bills, allowing cancellation across separate visits to a type. Try to force an independent bill at the particular negative universal responsible for the stream test. Do not assume either a trace on the changed endpoint or a structural restriction on T.

First apply [C120](trace-relabeling.md) to an original dummy trace, sending every label to 1. This fixes the source. All type-visible demands of the resulting output use only 1. A hidden change should preserve this. At the changed universal all the remaining labels must also fit a set excluding 1, so the remaining bag must be empty. The new output should have just one visible 3. This step would fail if an opaque edit could create a second visible site, or a single label could account for a second member of the residual bag.

For an integer function h on nodes, provide price zero at all labels. Let demands entirely at 3 introduce the exact term price h. Demands with no 3 introduce price zero. Empty demands must still allow arbitrary predicates. Keep track of the uniformity of each nonempty demand so that no mixed bag is silently treated as a singleton. Under these hypotheses derive the exact shift of the free predicate by induction. Use the actual encoder entry and rigidity of the output to force the signed sum at that universal. The dummy source should give zero for every h.

The identity split at the source type can have this property, as can an independent field. Go further by putting a genuine first-map request referring to the child into the changed token. Test whether the same stream condition now forces the signed contribution of this particular key. Then ask whether an arbitrary assignment can still supply all information about the required child. An answer that only handles local bills leaves the need for proper descent open. Check the two actual readers with their own sources. If the local test is imitable without the child, look for a condition on several dependent sites.

A stronger first falsification test is possible without assuming the whole-set boundary. If a second demand remains at the changed negative binder, its new label bag is mixed. In a menu with no mixed offer, this universal accepts every integer. Follow the negative path upwards. For any price shift, the new test implies the corresponding shift of the old free test. At the rigid root this contradicts even one price supplied by the encoder. Thus try this first for all splits and any rigid input with the single fresh label, including the two controls. Keep the other visible labels free of 3 by a relabeling sending only 3 to 1. This leaves the source unchanged when the raw source has no 3.

## A key shared by price and verdict

Use a special key d=leaf 0 and a disjoint injection γ on all nodes obtained by incrementing the head. Change the single-marker gate so its actual first-map request is [d,γ(w)] ↦ κ(w), where w can be the line of T with singleton labels 0 and empty term demands. Other rows i use the same request with i in place of w and no markers. Remove w from the other rows. The changed row supplies this part of the diagonal itself.

For U=J(m,T) choose the exceptional candidate D accepting S if d is missing or U accepts the inverse image under γ. A bad S now contains d. The first map computes precisely the doubled projection on such sets. Test failure with the old marker and passage with the new. At the changed universal use intermediate m from C131 and enlarge D by all subsets of {d} ∪ γ[pack(Y)]. The no-terminal argument still works by projecting the inverse image at one free row. Apply the simultaneous address proof to the resulting fixed argument. Each reached W must contain d and have all the failing row projections. Independently the local bill of the same binder must be h(d)+h(γ(w)) at every h.

This would force a single designated key into the price calculation and every semantic challenge. Check if the address supplying it can still be different, especially when all other rows also request d. The same distinction matters for the proper descent question.

## Result

[C133](../research/claims/C133.md) forces the specified key in **both** the signed charge and the common stream test of one actual binder. It rules out every extra label demand there. It leaves open whether the occurrence with the charge and the occurrence seeing all the streams are the same. TLCA 17 is open.

### Isolating the charge

Call a token clean for its type if no visible universal demands 3. This says nothing about raw labels under a variable. Given a C132 input pair p,p′ replacing its single 1 by 3, assume p has no raw 3 and the replaced demand has no other member. [Map 3 to 1](../formal/FrontierResearch/LocalCharges/Fresh.lean) throughout any initial trace. This fixes p. The new output is clean. [Hidden edits](../formal/FrontierResearch/LocalCharges/Clean.lean) preserve cleanliness, by induction on the type using the commuting projections. Thus at the C132 crossing the old distinguished token x is clean. Its change to y uses a bag [1]+w changing to [3]+w.

Let h give each term node an integer. Use the [C119](charged-tests.md) semantics. As always, with no type labels supplied permit every predicate. Two other offers supply labels at price zero.

* All labels other than 3, with every term at exactly zero.
* Only 3, with each term at exactly its price under h.

A clean subtree has the entire free test [unchanged](../formal/FrontierResearch/LocalCharges/Same.lean), even under an arbitrary assignment. With w empty the new binder introduces price h. Let c be the sum of h at the visits to its variable in its body token, reversing the sign at every arrow domain from the body and counting multiplicity. Deeper variables contribute zero. The local new predicate accepts i+c exactly when the old one accepts i. This follows from the C119 translation with h at that variable and zero elsewhere. With w nonempty [no offer supplies the mixed bag](../formal/FrontierResearch/LocalCharges/Offers.lean), so the new predicate accepts i+c for **any** c whenever the old accepts i.

[Propagate this implication](../formal/FrontierResearch/LocalCharges/ShiftAt.lean) along the fixed path to the root. On crossing a domain the implication reverses, since acceptance is tested against all supplied prices. The shift in the direction of the implication remains +c. At a result position the other demands are clean. At a universal with empty demand keep the same arbitrary candidate. With a nonempty demand along the path the only enabled offer uses the free predicate. Altogether the negative position of the changed universal gives

    if the new token passes at i, the old one passes at i+c.

For a singleton demand the implication is an equivalence. At the source let the corresponding local sum be a. The new input passes at −a. The [actual encoder entry](../formal/FrontierResearch/LocalCharges/Balance.lean) therefore gives y at −a. The old output x has the free price zero alone. Hence −a+c=0. If w were nonempty, c could be both 0 and 1. Thus w is empty and the two local sums agree for every h. This inference uses only the new encoder entry, the paths and the old free prices. The bridge provides exactly those hypotheses.

### Where the key must occur

For any ready row v, require κ(v) rigid and 1 and 3 absent from v and κ(v) as raw labels. Every closed T has a [ready row](../formal/FrontierResearch/LocalCharges/Witness.lean) using the result line at label 0 ending at leaf 0. Use d=leaf 0, γ incrementing a head, and [the two-key row](../formal/FrontierResearch/LocalCharges/Pair.lean) of the plan. For each i, a handler gate requests the single first-map token with input bag [d,γ(i)] and output κ(i). It returns the private leaf a(i) of C132, also returned by the corresponding input token. Only the gate for v has a nonempty label demand. In the free test of that gate the two inputs cost zero and κ(v) has price zero alone. As in C132 the answer at a(v) thus [forces rigidity](../formal/FrontierResearch/LocalCharges/Source.lean) of the input. The local sum at the gate's binder is h(d)+h(γ(v)). Each of its two inputs is reached through two arrow domains. Closedness of T makes the contribution at the child zero.

Use the C132 policy with the exceptional predicate now D(S) = d∉S or U(γ⁻¹S), where U is the base test at T. The [first map](../formal/FrontierResearch/LocalCharges/Diagonal.lean) of all these requests has no returns if d is missing, and otherwise gives precisely the doubled image of γ⁻¹S. Thus it works at D. Conversely any map producing the required returns in the missing-answer test must contain these requests. If its domain admits a set outside D, that set contains d and forces a rejected output. Consequently the old source fails and the new source passes. The remaining rows exclude v. Apply C132's asymmetric signal and descent, fixing the same binder and token used for the charge.

Use [the intermediate base](proper-arguments.md#independent-rows) as in C131. Enlarge D by subsets of F(Y) = {d} ∪ γ[pack(Y)]. The earlier [stream argument](../formal/FrontierResearch/LocalCharges/Family.lean) needs just two facts about F. First, D accepts F(Y) iff some row passes. Second, any set included in two images with disjoint singleton trials at the same row must pass D. Both follow by applying γ⁻¹ and C131's projection. For every stream of failing rows the [single chosen occurrence](../formal/FrontierResearch/LocalCharges/RowKey.lean) observes a W failing D and included in the completed image. Therefore W contains d, and γ⁻¹W projects to failing subsets of all the prescribed rows. As before, inclusion-minimal failures are recovered exactly.

The [quantifier order](../formal/FrontierResearch/LocalCharges/Results.lean) starts with any ready v and any initial trace. Fix the relabeled trace, pair of outputs, binder, path and body token. Vary h freely. For each selector for the remaining rows and each base policy the descent fixes a use and an outer assignment. For each subsequent selector the inner argument, occurrence and injection can be fixed before all streams. In the [two control readers](../formal/FrontierResearch/LocalCharges/Controls.lean) there are genuine singleton edits with matching local charges at their own sources. Both still support recovery and iteration.

Every background row also uses d. The stream proof neither identifies the source of this occurrence of d nor requires γ(v) in W. A way to address this is to change just the **key** in the chosen row and follow its edit all the way to a terminal of the carrier. Can the changed token itself then contribute the decisive member of W?
