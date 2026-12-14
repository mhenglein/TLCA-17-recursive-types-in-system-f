# Can the proper arguments determine the whole carrier?

14 December 2026 · 17-ARBITRARY · A135 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7712332819) · base fc8276ccb7bc6365b733bfb97b225737a429c240

## Route before implementation

Use C130 with the identity matrix and an arbitrary parameter K in the marker menu. At any closed T with an open split H(T) ≤ T, choose any selector f and keep the selected diagonal and the constant outputs. For every base policy m try to determine the entire old carrier test J from the proper domains of T at one tuple of arguments. The question includes sets that fail only as a whole.

Follow a failing result test in the marker menu with K consisting of all X admitting a set rejected by J. Trim its arguments to actual demands, keeping all returns including constant returns. Freeze the resulting tuple of term arguments and label sets. Now forget **all** variable assignments. For arbitrary K ask whether some choices of candidates for the frozen labels make the frozen term arguments pass at the proper domains and the projected result fail at the terminal variable. There is no test of T in this question. Does this constraint have a greatest solution K, exactly all candidates admitting an old failure? Can we allow only the diagonal demands? A proof of the latter would have to address the constants in the projected result.

Next freeze a successful assignment for a greatest solution. Add the single option J. The diagonal must now pass, and the already chosen labels and candidates remain legal. A **single** proper argument must therefore fail. Its verdict after adding an arbitrary option X should detect a collection of tests with greatest member J. Locate a single negative universal inside the disputed argument by descent as in C129. For the body evaluated at the original greatest solution try to show the choices it rejects also have greatest member J. In particular the exact candidate used by the new option should be recoverable by taking a union.

Check the dependence on m, all quantifier orders, assignments and possible oracle information. In particular the search over K itself is a stronger operation than a single System F universal. Test a proposed elimination of this search by using the unrestricted menu throughout the inner body, with controls at the genuine reader splits. Reject an apparent descent if an unrestricted variable can already supply the whole answer.

### Strengthening for the second descent

Restrict the menu search to candidates V. Offer X precisely if it admits some set failing V. Reverse inclusion means the old J should be the **least** feasible V for a single frozen tuple. This uses candidate quantification of the same order as the original semantics. A least solution does not imply a monotone operator.

To make all remaining options available at the disputed binder, do not allow even labels with the markers. Require the menu restriction when **any** of the private markers occurs. The diagonal still uses them all. This change also permits a family of disjoint rows with some slots missing.

In an intermediate base policy use an option for each natural number i. A row i carries an arbitrary whole child set Sᵢ. The option is the subsets of the row's keys. Use one gate per (i,z) with z in Sᵢ, requesting the copied child z. The resulting thinned value should pass exactly when some Sᵢ passes the original test. The new policy is independent of the carrier judgment.

Apply the preceding binder result to this intermediate policy. Freeze an entire failing result test of the body at the rejected candidate U. If every Sᵢ fails, enlarge U by admitting all subsets of the thinned value. This change must break some fixed body argument or admit the fixed terminal result. If any Sᵢ passes, nothing changes. By a product argument over the finite list of arguments one argument must register a failure for **each** possible bad choice of its own row, with companions allowed to vary. Assign a separate row to the terminal case and try to eliminate it using two disjoint bad singletons. Track a negative occurrence of the variable inside the same argument, giving a subset of the thinned value whose projection to every row is still bad. Check for interference from constant outputs and the extent to which U itself supplies the answer.

Try to keep **countably many** free rows for the final argument. Split the current stream into its even and odd substreams at every arrow. Either the argument can fail for every bad even substream with a suitable odd completion, or fix one bad even substream and continue with all odd rows free. Keep one assignment and one argument throughout the resulting simultaneous test.


Can the index of the negative occurrence also be fixed before seeing any rows? For each completed stream record the finite arrow address used to witness loss. Use the even and odd substreams again to thin the choice of row indices to one on which a single address suffices. Keep the original argument, assignment and genuine loss at the root of that argument.


## Result

[C131](../research/claims/C131.md) gives two necessary conditions at **every** closed carrier T of an open split of H(T) into T. The first recovers the whole carrier test by a constraint on the proper domains on T’s result path. The second fixes **one occurrence of one variable in one argument** for all countable sequences of failing child sets. The second still uses a carrier test as an input. Both boundaries have checked examples. TLCA 17 remains open.

Use H(U)=∀A.(∀X.(X→U)→(X→A)→P(X)→A)→A and P(X)=∀B.B→X. The premise is a closed typed encoder e and decoder d with d(e p)=βη p on a variable. This follows from the [full law](carrier-amplification.md) with the given constructor. Fix *any* selector f of traces of these programs. Write Z₀ for all outputs of e at zero input and J for the test of T in an arbitrary base policy m. Tests of [C128](successor-step.md) are downward closed families of sets of tokens containing ∅. Order tests by inclusion of these families.

### A least solution using proper domains

Use the doubled copy κ and the tokens p(i,z) of [C130](child-choices.md). A gate requires odd marker c(i) and one request sending i to κ(z). The gate and the source return the same private leaf a(i). For any collection K of tests, [change the policy](../formal/FrontierResearch/ProperArguments/Menu.lean) to require K(X) whenever **any** marker occurs, and then allow no even labels. In all cases m must admit X with the halved even labels. Every permitted old choice can still be made on the doubled labels alone. Induction on types gives exactly the old test on the copied tokens, for every assignment.

Let D be Z₀ together with f(p(i,i)) for every node i. Then

    D passes T with menu K    iff    some X in K satisfies X ⊆ J.

In the forward direction, if no X works, use as answer the sets missing at least one a(i). The diagonal gates form a legal handler. Achieving every a(i) would require K(X) and a first map taking every X-set S to a set containing κ[S], hence X ⊆ J. But the diagonal input on this handler gives every a(i). Conversely the first map consisting of all i ↦ κ(i) is legal for any X ⊆ J. Use it with all markers and empty other arguments to cover all returns of the source. [C129 thinning](trace-subsets.md) transfers the equivalence to D.

A [frame](../formal/FrontierResearch/ProperArguments/Spine.lean) follows the result path, storing a term argument set at each arrow and a label set at each universal. It stores **no** candidate assignments. Call the frame feasible at K if there exist permitted assignments at the stored labels making all the term arguments pass at their respective domains and the final return set fail at the terminal variable. Returns are computed from D by set application. This constraint uses type interpretation only at proper domains. We can require each term argument to be a subset of the actual demands at its stage. Intersecting with these demands leaves the return set unchanged.

For any test V write O(V)={X | X ⊈ V}. The diagonal fails at O(J). Follow one failure and freeze its frame. Every feasible K for this frame is contained in O(J), by the equivalence above. Thus O(J) is the [greatest feasible menu](../formal/FrontierResearch/ProperArguments/Greatest.lean). In particular

    J is the least V such that the frozen frame is feasible at O(V).

Indeed O(V) ⊆ O(J) iff J ⊆ V, using the test of all subsets of S to detect any S in J outside V. The constraint at V refers to m, V, the frame and D. It never queries J. The frame can depend on m, both its arguments and D may encode substantial information, and the candidate assignments can vary with V. Allowing all focused frames gives exactly the upper cone of J. For a single frozen frame only the minimum is asserted. There is no claim of a monotone operator or of a term computing this minimum.

Now keep an assignment witnessing feasibility at O(J). Add J to that menu. All previous assignment choices on the frame remain legal and the terminal verdict with them is unchanged. The diagonal passes, so one fixed argument loses passage. J is the greatest X producing such a loss on adding X, since every X outside J was already available. [Following the change](../formal/FrontierResearch/ProperArguments/Locate.lean) leads inside the argument to a negative universal at markers without even labels. At one fixed value and outer assignment its body with the old menu accepts all X in O(J) and rejects J. Call this a site. In particular the union of all tests rejected there is J. This last calculation **uses** O(J).

### Independent rows

[Give an intermediate policy](../formal/FrontierResearch/ProperArguments/Rows.lean) the options Xᵢ consisting of subsets of the nodes of head i. Use distinct keys k(i,z)=(i,h(z),0), with h the injective numbering. Given a sequence Y of arbitrary sets, take

    pack(Y) = Z₀ ∪ {f(p(k(i,z),z)) | z ∈ Yᵢ}.

Let U be the test of T in this intermediate policy. Then U accepts pack(Y) iff at least one Yᵢ passes J. If row i passes, Xᵢ validates the first map of all requests. Its output on each allowed argument is contained in the copy of Yᵢ. The empty row works as well. If all fail, use the test missing some return from the displayed keys in the input. Achieving all returns activates a marker since every failing row is nonempty. The first map on the entire room for the chosen option Xᵢ would cover the copy of Yᵢ. As before this proves legality of the refuting handler.

For W ⊆ pack(Y) project at row i by taking the z with f(p(k(i,z),z)) ∈ W. A selected trace cannot be a constant, by C117, and is injective on the source. Thus the projection lies in Yᵢ. Repacking **all** projections covers W, restoring any missing constants. If W fails U, every projected row therefore fails J.

### One argument and one fixed occurrence

Take the site conclusion above with this intermediate policy as base. The test at the site is now U, and the menu is O(U) over that base. For a stream B write U+B for U enlarged by all subsets of pack(B). It equals U if any row passes. If all fail it belongs to O(U). Thus the fixed body fails at U and passes at every such enlargement for all-failing streams.

[Follow one failing test](../formal/FrontierResearch/ProperArguments/Stream.lean) of that body at U. Keep infinitely many rows free. At a universal follow the chosen label and candidate, unchanged on enlargement. At an arrow trim the chosen argument to demands. Consider the even and odd positions of the free rows.

* If every all-failing even sequence has an all-failing odd completion making this argument fail at the enlarged assignment, keep this argument and the even positions.
* Otherwise fix a counterexample for the even sequence. The argument stays legal for every all-failing odd sequence. Follow the result with these odd positions free.

A terminal other than the new variable cannot change verdict. At that variable a fixed failing set would have to be contained in pack(B) for all remaining choices. Its projection at one free row would fail J yet lie inside two disjoint singleton leaves. Both singleton leaves fail at every carrier, and the empty set passes. This excludes the terminal case.

There is consequently a fixed proper argument y of this body, with fixed type and assignment except for the one variable, and an injection ρ of rows. For **every** stream Y,

    some Yᵢ passes J    iff    y passes at U+B for every B with Bρ(i) = Yᵢ for all i.

The forward direction holds because U+B equals U. The reverse uses the selected failure. The injection also follows by prescribing two different bad singleton rows.

For every losing completion, [follow the change](../formal/FrontierResearch/ProperArguments/Address.lean) to one negative occurrence of the new variable inside the type of y. At an arrow take an argument legal on the failing side whose result fails there. Go left if its domain verdict differs, otherwise go right. At a universal use one permitted choice. Every step changes verdict. There are only finitely many arrow addresses. Apply the even and odd argument again, now to the first address versus the remaining list. Either every failing even sequence has some completion using the first address, or one fixed failing even sequence leaves every odd sequence a choice among the remaining addresses. Thinning ρ finitely many times fixes the address once and for all.

At that occurrence one set W passes U+B and fails U. Hence W ⊆ pack(B). [One W simultaneously](../formal/FrontierResearch/ProperArguments/Results.lean) projects to a failing subset of each Yᵢ, exactly Yᵢ for inclusion-minimal failures. The completion B, W and the witnesses inside the argument can depend on Y. The address, argument, assignment and ρ do not.

### Two failed shortcuts

[Supplying the answer](../formal/FrontierResearch/ProperArguments/Boundary.lean) is enough to reproduce the site and the fixed occurrence. Let I be the raw identity set of tokens [z]z. Give A the test U, and R the test rejecting exactly the supersets of I. At (X→A)→R the set I passes iff X ⊈ U. Indeed, a legal argument containing I exists iff I itself passes at X→A, exactly X ⊆ U. The argument I and its single occurrence of X reproduce the stream conclusion with W=pack(B). This does not supply the enclosing frame.

[Opening the menu everywhere](../formal/FrontierResearch/ProperArguments/Restriction.lean) also fails, even for a focused frame at a closed type. Put O=∀Z.Z, N(X)=(X→O)→O, A=∀Z.N(Z), D=∀X.A→N(X). Let U₀ forbid leaf 0. At N(X) one token demanding all the maps [s]ℓ for s in a finite list E and returning leaf ℓ passes iff X admits some singleton from E. Each map otherwise has no output on an admitted input, while ℓ fails at O.

At A require a marker and use E={leaf 0,leaf 1}. At D require a marker, demand that A token and use E={leaf 0}. The frame at A→D→O supplies the two singletons and rejects a leaf at O. The first argument passes iff each menu option admits at least one of the two singletons. Subject to that, the second passes iff each option admits the singleton leaf 0. Thus the greatest feasible menu is O(U₀). Adding U₀ breaks the second argument alone. Its body is a site. With all options available, the least candidate defeats the first argument and that same body now passes for **every** X. This counterexample concerns the abstract frame and site conditions alone.

The [two actual readers](../formal/FrontierResearch/ProperArguments/Results.lean) still transfer the whole set tests in these menus at their own source types and retain recovery and iteration. The row disjunction uses the first map at H. It is not asserted for those other bodies.

Can the fixed enclosing frame **force** a free variable to supply U without a second proper domain independently testing U? Changing its assignment as well as the menu is essential to this question.
