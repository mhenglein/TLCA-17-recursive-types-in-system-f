# Can a single marker change be tracked through both programs?

14 December 2026 · 17-ARBITRARY · A136 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7714505655) · base bf477c03540e07983945744381144a8c8b0abfe5

## Route before implementation

Use the [C117](../research/claims/C117.md) exact multiset semantics on the [C120](trace-relabeling.md) forest. C131 reaches a common occurrence for every stream of failing sets. The identity example at that site can carry every change if the answer is supplied through a free variable. To constrain the actual programs, try to follow a change of **one occurrence** of a marker among all occurrences with that name.

Change an old label i to j ≠ i. At each term or type slot keep the sign on passing to the result, reverse it on entering the demand bag. Start with positive sign at the root. A raw token may contain a label under a variable of its declared type. Count these hidden occurrences for now. Give a finite multiset the change of any one member. Count remaining old occurrences to bound repeated changes.

Try the following property for the relation between the output and input resources of an open term. Start with any entry. If one side is changed once, there must be a way to keep an entry by making a change of the same sign on the other side or a second change of opposite sign on the same side. The second change also replaces the old label by the new one. Establish this property in both directions, including for repeated demands and arbitrary intermediate costs equipped with such operations. At application the second change may fall inside the shared multiset. Follow it into the other premise and back as often as necessary. Each crossing removes one old occurrence. At abstraction a new cost coordinate becomes a demand bag.

For a singleton input with just one marker, this should yield an actual encoder output differing by one occurrence. There is a separate test for the decoder, which can change an auxiliary token. Check the stronger demands on a trace of **both** programs. Use C119 and C123 to test when raw positions are forced to be visible in the declared type. Compare the two legitimate reader splits at their own sources. In particular a hidden marker can make a demand impossible, invalidating inference from one-sided passage to equality of prices. Locate the precise implications on C131 streams, including the case of many children under different proper domains. Any claim of descent needs to connect the position to the enclosing assignment.

## Refinement after a hidden change

A review found a genuine split S ≤ (∀A.A→A)→S sending s to λi.i[S]s with decoder evaluation at polymorphic identity. A single change on input p can first travel to a demand at the opaque A. The altered demand asking for p to be returned on p′ is impossible. This can make the changed output admit every price. An individual encoder entry is therefore insufficient.

Keep instead the **entire** decoder bag of any trace, with its single use of p. For an input change of positive raw sign (marker at a negative binder), recolor from i to j. Assume i occurs just once in p. There should be a sequence of bags alternating between a decoder entry for p and an encoder supply at the single p′. Each forward change has positive raw sign. Each return has negative sign. The old-count bound above should force the process to end in a bag doing both encoding and decoding at p′, using the inverse on a variable. The intermediate bags need not be traces.

For rigid p,p′ use the C119 bill charging only j. The initial and final bags have the precise prices of p,p′. Prove a negative edit cannot increase this bill. Some **forward** change therefore increases it. This forces visibility at a negative binder. At the free tariff such a change preserves the price at every trial integer. With encoder evidence on one side and decoder evidence on the other, both bags then have exactly the singleton price. Test how much this argument gives for the simultaneous challenge of C131. It is essential to allow different rows to take different numbers of steps.

## One fixed token before choosing any child tests

The first visible crossing is on the distinguished token. Use a dummy gate which does not request any argument and requires marker 1, returning leaf 0. A token guarded by the outer empty tag asks for this gate and returns leaf 0. Changing 1 to 3 gives a visible edit of positive raw sign at H(T). Both inputs are rigid for every T. Keep the resulting bridge once, independently of the policy. Every other row z uses leaf h(z)+1, no marker and one first-map request on z for κ(z). Leave all these other inputs unchanged. Use the actual encoder on them to supply the background, including all constants.

At doubled labels keep an arbitrary m. If 1 or 3 occurs, require no doubled labels and admit only options outside J, with J itself also allowed if 1 is absent. The whole old input should fail because using all returns activates marker 1 and the first map would require X ⊆ J. The new input passes using 3 and X=J. By the bridge the same pair of verdicts must hold at T with just the change of one demand token in the fixed background.

Descend along the visible position in this one token. At an arrow going left the old argument can be enlarged by the single new demand, so only loss in that enlarged argument could prevent reaching the bad result. Going right keeps the same argument. At a universal on the way keep the label and assignment. At the changed binder the old value passes and the new one fails. Adding label 1 back to the chosen label set must give the required passage for every X outside J, and the failure must use exactly J. Removing the changed body token should restore passage at J. Apply C131 to the intermediate base policy of its disjunction. Generalize the ambient policy of its stream proof, retaining the original public statements. Test whether the observed child demands must come from this same changed token or whether they can come from the unchanged background.

## Result

[C132](../research/claims/C132.md) fixes one actual negative universal of **every** candidate T with H(T) ≤ T, before any choice of base policy or of traces for the unchanged rows. The same body token is essential to the change of verdict there in every test. The marker change is on a rigid output with exact bills. This ties the [C131](proper-arguments.md) stream condition to the programs at a particular occurrence. The condition still permits help from the other tokens and from outer assignments. TLCA 17 is open.

### Following one occurrence

For the [forest](trace-relabeling.md), a term slot consists of a finite bag of requested nodes and a return node. A type slot consists of a finite bag of labels and a return node. The projections commute between the two kinds of slot. One [raw edit](../formal/FrontierResearch/MarkerChanges/Forest.lean) replaces a single label i by j ≠ i, preserving the rest of its slot and of every slot used to reach it. Its sign reverses on passing into a bag, including the final label bag. A positive edit at the root thus visits a negative universal if it is [visible](../formal/FrontierResearch/MarkerChanges/Visible.lean), meaning the slots on its path follow the type down to that binder. A hidden edit can occur inside the node left over at a type variable. A bag edit changes one member.

A table entry of **any** program relates a node on the output to its input bag. For an edit of either endpoint there is a new entry obtained in one of two ways.

* Edit the other endpoint with the same sign.
* Make one further edit of the first endpoint with the opposite sign. Keep the other endpoint.

All edits replace i by j. In a [composition](../formal/FrontierResearch/MarkerChanges/Transfer.lean) follow an edit of the shared endpoint into the other premise. If that premise makes a further edit there, return to the first premise with it. Each crossing [decreases the number of i's](../formal/FrontierResearch/MarkerChanges/Decrease.lean). This argument extends to pairs by summing counts and to bags by summing the counts of their members. Supplying a bag adds the costs of its members. An edit of the sum can be localized to a summand, and a summand edit induces the same edit of the sum. Opening a slot reverses the sign on its bag. These facts give [application, abstraction and both kinds of variable](../formal/FrontierResearch/MarkerChanges/Terms.lean) by induction. This step uses neither typing nor normalization.

Now use a closed typed open split e,d of S into T. Suppose p changes visibly and positively to p′, removing the last i, that p contains no j, and that both have the [C119](charged-tests.md) singleton price zero at the free tariff. Take **any** trace of p. Its bag both decodes p and is supplied by e from just p. The encoder must send the edit out to the bag as there is no i left in p′. The bag now supplied by p′ need not decode p′. Send the edit to the decoder. If it edits its output this must be p′ by the open inverse. Otherwise it makes a negative edit of the bag, restoring the decoder entry for p. Pass this edit back to the encoder and repeat. The [strict decrease](../formal/FrontierResearch/MarkerChanges/Walk.lean) applies throughout.

Charge only j, at one unit. A visible edit adds its signed unit to the bill, a hidden one adds zero. The first visible edit must be forward. Indeed, while all forward edits have been hidden the bill is unchanged. A decoder entry for the new input would require the extra unit. A visible negative return is also impossible. At any visible crossing the free tests on the two bags coincide at **every** integer. Being supplied from p′ forces price zero to occur, and decoding to p forbids any other price. Translating those tests [forces the bills](../formal/FrontierResearch/MarkerChanges/Invariant.lean) on the two sides, for every tariff and every plan. So the forward bag already has the extra unit if its negative return is visible, a contradiction.

At that first crossing the [changed member](../formal/FrontierResearch/MarkerChanges/Single.lean) must be the one paid for from p′. Otherwise, being supplied at zero input in a rigid bag, it has zero bill even at the j tariff. Yet it now has bill one. To identify its ancestor, charge i. At the starting bag, only the distinguished output has nonzero i bill. The hidden edits preserve it. Thus for the original trace output v there are x,y and an auxiliary bag k with

    v reaches x by hidden edits alone
    x changes visibly to y at one negative universal
    d takes [x]+k to p, e supplies k from nothing, e takes [p′] to y.

Both x and y are rigid, with the respective exact bills of p and p′. Each member of k is rigid with zero bill. The theorem does not give a trace for x or y individually.

### The same change for all rows

Take S=H(T) and the two [dummy inputs](../formal/FrontierResearch/MarkerChanges/Switch.lean) specified above. Their gate uses no term input and requires the single label 1 or 3. In the free test that gate at any price has exactly the answer predicate at leaf 0 and that price. Returning that leaf at the root forces price zero. Choose the bridge once.

Use the [unchanged rows](../formal/FrontierResearch/MarkerChanges/Background.lean) described in the plan. With doubled-label policy m and U=J(m,T), a set containing 1 or 3 must omit every even label and choose X outside U or, in the absence of 1, X=U. Here outside means X admits some set which U rejects. The gate at leaf 0 and all diagonal rows together fail with 1 and pass with 3. For failure take as answer all sets missing at least one required leaf. The gates are legal together since producing all the leaves forces 1 and a first map sending every admitted set to a set containing its doubled copy. That would imply X ⊆ U. For passage use label set {3}, X=U and the diagonal first map, with the other two arguments empty.

Keep just the [C129 thin image](trace-subsets.md) of the unchanged rows, using **any** trace selector and all zero-input outputs. Adding x to it fails at T because decoding covers the old source. Adding y passes by containment in the encoder image of the new source. This [one-sided argument](../formal/FrontierResearch/MarkerChanges/Signals.lean) needs no extra trace assumption.

Follow [one fixed visible path](../formal/FrontierResearch/MarkerChanges/Route.lean). At a result step take a failing argument or type instantiation. Its demands must enable the edited slot or the background alone fails. At a domain step take a legal argument enabling the bad result and change the requested member. One can keep just the argument elements needed by the unchanged background or the other demands in that slot, plus the respective member. The new argument must fail, since otherwise it would still enable every bad return. This reverses the verdicts.

The [changed universal](../formal/FrontierResearch/MarkerChanges/Target.lean) passes with 1 and fails with 3. Take a failing label set L and candidate X. Necessarily 3 belongs to L. Enlarging L by 1 keeps all existing returns and enables the old gate for any predicate outside U. Thus the body passes with these predicates and X must be U with 1 absent from L. At U the background alone passes. Adding the fixed residual token makes it fail.

Finally choose the [intermediate policy](proper-arguments.md#independent-rows) in place of m. At the same residual token, apply the stream proof in this new ambient policy. [For any further selector](../formal/FrontierResearch/MarkerChanges/Streams.lean), one proper argument of the body and one negative occurrence of the new variable in that argument work for every stream, with the same projections and injection of row indices as in C131. The outer assignment and argument need not be fixed across policies or selectors.

### Limits and controls

The [Joint and Binary proofs](../formal/FrontierResearch/MarkerChanges/Controls.lean) construct actual rigid edit pairs at their own source types and give the bridge at every trace of the old input. Both retain recovery and iteration. The diagonal verdict uses the specific H body.

There is an informal check on the asymmetry. Put I=∀A.A→A. The split S into I→S by λs i.i[S]s and evaluation at polymorphic identity can send p to an output demanding a map from p to p and returning p. Editing the map's input alone gives an encoder output asking the map to return p on p′. At the opaque A that demand can be impossible, so the output can admit every price. The decoder can edit the map's return as well. The next forward edit changes the external p to p′. One forward edit alone does not justify a price argument.

Also, a raw ancestor of an observation can be a constant. The split S into ∀A.(S→(S→S)→A)→A sends s to the pair of s and identity. A handler ignoring the first field can request any identity observation with input and return w. This does not settle whether the same can happen along a necessary disagreement.

Can a fixed negative binder satisfying all the stream requirements still use arbitrary co-demands and a nonzero signed contribution from its own variable? The C123 threshold prices on the very same crossing give a way to check this.
