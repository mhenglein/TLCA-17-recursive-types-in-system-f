# Can a deep producer export the whole context?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7725007007) · local a9a2d5cd393ba0b088c56d131ac4e8647394947e, main 12a416e.

## Route

By [the two times of use](global-phases.md), a carrier for the Z or H law needs a binder with an even distance of at least two and an odd distance of at least three. At a deep positive domain use a label need no longer store just the telescope of the immediate argument. Try a delayed exchange between the two sides of one private choice, including unrelated variables at the producing end, then at the consuming end. Can the choice instead be implemented by a function on the consumer's context? If both contexts may be large, look at the first unrelated declaration and ask how it became available. Check the earlier open controls and pivot on the exploration limit.

## Reversing the exchange

Take the list equation suggested by [the calculation at f](global-phases.md#stop-before-implementing-the-records). Write it independently first.

    c(P,h) : S
    aᵢ(z)  : Hᵢ(W)                   z:S
    c(W,a(z)) =βη z.

Here S is closed. The Pⱼ are distinct type variables and hᵢ:Hᵢ(P). The Wⱼ are closed. Allow b:O. No z is in c. Suppose every Hᵢ is positive in all P except possibly for **one direct input** of type Pⱼ on its result spine. Universals and term inputs can precede and follow that input. Call such a field a consumer of j. Write Gᵢ(P) for its type with that input deleted. Use Fₗ for the other, fully positive fields. All G and F are covariant by the ordinary structural maps.

For a consumer i let Bᵢ(w):Gᵢ(W) be obtained from aᵢ by fixing the exceptional input to w:Wⱼ and abstracting the preceding arguments. Transport the other fields by uⱼ:Wⱼ→Pⱼ. At the consumer use a new symbol kᵢ:Hᵢ(P) with the rule

    kᵢ · δ (uⱼ w)    →    (Gᵢ(u) Bᵢ(w)) · δ.                 (1)

Here δ is just the prefix before the direct input. Both terms have the type remaining after that input. This is the dual of storing a producing telescope. The proposed finite representation at j now stores what each consumer would return on a given input.

### Why there must be a qualification

An unrestricted claim that some Fₗ must carry z is false. Take a single P, W=O and

    H(P)=P→S,       c(P,h)=h (b[P]),       a(z)=λw:O.z.

There is no Fₗ at all. In (1) the argument b[P] cannot deliver u. On setting k=a, however, it is discarded. Peeling a stuck k as though it were a map becoming identity is invalid.

Here is a stronger counterexample from independent review. Let I=∀X.X→X and take

    S=O→I,       H₁(P)=P→P,       H₂(P)=P→S,        W=S,
    a₁=λw:S.z,   a₂=id,           c=λx:O.h₂ (h₁ (x[P])) x.

This gives z by η, with no b. The outer consumer uses its input and the inner one ignores its input. There is no fully positive field. With T=∀A.(∀P.H₁(P)→H₂(P)→A)→A take E p[A] k=p[A] (λz.k[S] a₁ a₂) and the list Y, ΛP.λh₁ h₂.f c. This gives the full open split for the smaller source Z(S).

### Termination of the proposed rule

For completeness β and (1) terminate on these terms. For each j use the simultaneous existential

    Rⱼ = ∃X₁…Xₘ. (Xⱼ, (Xₗ→Gᵢ(X)) for each consumer i of l).

Here a package at types X with those entries is encoded at ∀A.(∀X₁…Xₘ.Xⱼ→…→A)→A by applying the handler to the entries. For a fixed vector d of all the functions write packⱼ(X,d) for the map taking the first entry to the package. Use packⱼ(W,B) for uⱼ. On a package at j, a consumer projection opens its entries x,d, returning

    Gᵢ(pack(X,d)) (dᵢ x)   : Gᵢ(R).

Use this projection on the exceptional input, applying the result to δ, and abstract the prefix and that input to implement kᵢ. At the indicated package this simulates (1) by a nonempty sequence of ordinary β steps. The same pack expressions are used literally in the action inside the projection. The Bᵢ are the ordinary supplied terms, with no k,u. Strong normalization applies. This is a termination argument for temporary rules. There is no inverse on arbitrary existential packages.

## A sufficient condition for the consumer calculation

Suppose each consumer is **strict at its direct input** in the following specific sense. On any arguments when that input β-normalizes to a neutral, the application through this input also β-normalizes to a neutral with the same head and all the type operands of the first neutral retained. Further eliminations can only extend it. Treat other free variables as neutral. It suffices to have an explicit wrapper that eliminates this input first. No strictness is required of Gᵢ, Fₗ or of the other arguments.

Then S retracts into a single Fₗ(Qₙ), for some n. Use

    Q₀,ⱼ = O
    Qₙ₊₁,ⱼ = product over consumers i of j of Gᵢ(Qₙ).

Use Church products with the usual projections on constructed tuples, and O for an empty product. Use b for a map into O. This conclusion also applies if some of the original consumers uniformly ignore the direct input. Replace such an aᵢ by Bᵢ(b[Wⱼ]) at Gᵢ(W) and reconstruct the original function in c by ignoring the exceptional input. Count this Gᵢ as a positive field. The requirement on ignoring can be just preservation of the particular equation at that replacement.

### No stuck consumer on the way to z

Normalize c(P,h) using (1) and β, giving k to the consumers and Fₗ(u) aₗ to the positive fields. At P=W, k=a and u=id, the calculation gives z up to βη. On this substitution (1) respects conversion by the identity law for Gᵢ.

Traverse the normal form at the P-free goal S, extending the P-free environment at introductions. Ordinary heads survive specialization and cannot use type operands mentioning P. Such an application after substitution would have a closed operand or a compound containing a closed type. It cannot disappear by η shortening, and z has no type application. At a u head the result or remaining type involves P. At a k head underapplied before its exceptional input the remaining type likewise involves P. At a k reaching its exceptional input, the argument there is neutral at an atomic P. A u head is excluded by (1). If it is another k, follow its exceptional input in turn. This ends at an ordinary neutral with an operand involving P, since the heads in scope have P-free declarations. On specializing, each k in this chain becomes its strict aᵢ. The neutral and the offending type operand survive through the entire chain. This is again impossible. Thus this normal form contains no P, u or k and is already convertible to z.

### Finite implementation

Write eᵣ:W→Qᵣ and lᵣ:Qᵣ→Qᵣ₊₁ componentwise. Use a default into O for e₀. For l₀ use constants from b. At successors define the i components by

    (eᵣ₊₁ w)ᵢ = Gᵢ(eᵣ) Bᵢ(w)
    (lᵣ₊₁ q)ᵢ = Gᵢ(lᵣ) (πᵢ q).

For a component j without consumers use b throughout. At common level N≥1 use u initially as e_N and

    kᵢ · δ q = (Gᵢ(l_{N−1}) (πᵢ q)) · δ.

With uᵣᴺ = l_{N−1} ∘ … ∘ lᵣ ∘ eᵣ for 0≤r≤N, this gives for r>0

    kᵢ · δ (uᵣᴺ w) =βη (Gᵢ(uᵣ₋₁ᴺ) Bᵢ(w)) · δ.

Use the projections of constructed products down to the one in eᵣ and composition of structural maps. No law for projecting an arbitrary product and rebuilding it is needed. Take N larger than the number of uses of (1). At each such step the new map occurrences have one lower budget and all copied old ones retain theirs. This gives the original answer. Only the terms at the positive fields can now contain z. Separate their copies by name before normalization and abstract the one giving z. This proves the claim. Independent review also supplied this replay and the need to handle ignored inputs separately.

## One restriction on each sign

Apply this at the [two-time cut](global-phases.md#stop-before-implementing-the-records). Use the following pair of conditions on closed T. Check only variables mixed **in the arguments**.

1. On a positive spine, every positive use measured from the term domains must be at the terminal of such a domain.
2. On a negative spine, every negative use measured from the term domains must be a direct input of such a domain. In each domain at most one such input in total, counting all the mixed binders of this spine.

Thus in the second condition the even distances other than zero must all be two. This numerical test alone is insufficient. A direct input must be the variable itself. For example ∀Y.X does not qualify at X. The first condition has no limit on the number of uses, the second permits arbitrary positive occurrences.

**Exclusion.** Assume a fixed Z(S) ≤ S. Then no closed T with these two conditions can receive a split of Z(S). The new issue is obtaining strict or ignored inputs in the particular open equation. A function which is sometimes strict and sometimes ignores its argument cannot be replaced uniformly by either of the two operations above. Here are details of a specialization on the finite calculation.

### Removing the first copies

Make the cut at f in the symbolic proof. After erasing the unused families, forget the first term argument and the first introduction at each doubled public arrow. Do this also at paired references in the stored tuples. Retain the second half at each occurrence, recursively. This is an operation on the marked derivations, never on arbitrary types with equal sibling domains. It leaves the public types at their original multiplicities.

Indeed in the remaining calculation only second references are looked up. The paired closures in every assignment at the cut, including assignments imported by earlier cases, still have these references available. Even if a stored variable is an argument of a constructor syntactically, it is a reference, not an ordinary head lookup. The transformed prefix supplies the remaining member exactly where the transformed introduction binds it. Substitution of tuple entries likewise drops the first entries on both sides. Delete inaccessible labels and fill unvisited code by defaults. In particular a time 0 family at a positive mixed binder needs just the telescopes of immediate arguments by condition 1. Use both members through the original generation and omission of caller variables, before this erasure.

### Separating repeated uses in the residual calculation

Continue to work symbolically. As pointed out in review, use fresh rigid atoms in place of O for erased family symbols throughout the sharing and forcing argument. Give them defaults from b and specialize these atoms to O only afterwards. These atoms have no eliminations. Consider the finite head traversal to the long answer z. The term assignments at the cut are closures. Keep a separate input for each lexical variable at J, even if two have the same assigned closure. At a lookup follow the delayed assignment, with its original declarations. A case uses a tuple of references.

We can specialize public arguments further as follows. Make m copies in succession of each public term slot **whose written domain is not a variable**, recursively everywhere in the public declarations. Use the same m throughout, larger than the number of head visits in the finite traversal. Leave slots with variable domain single. Make m independent entries also for each nonvariable public term assignment at J. Multiple input variables in the list equation are permitted. All copies have the same expanded type. Do not copy the external S arrows or private type operands.

The purpose is that one input of J with an exceptional direct argument will always see the **same assigned closure at that argument**, if visited. The following construction explains the treatment of the single, variable-domain slots, which cannot simply be copied when proving condition 2.

* Retain delayed substitutions, copying a list of references instead of a single reference in a tuple for an enlarged binder. At an application to a public nonvariable slot leave m holes for the supplied closure in its lexical environment. The associated introduction binds m references. Each ordinary head use of any reference to this binding, including through an opened record, can choose a separate entry of the list. Allocate a fresh entry on the first such visit in each piece of specialized code, counting across all aliases of that list including reopened tuple references. Generate the supplied code for that entry at that visit. At J do the same with its enlarged list of inputs. Code reached in this way always has the original prefix, with the same actual operands and the corresponding assignments. Fresh type applications generated earlier can keep their family names.
* A single variable-domain slot has atomic **actual symbolic** type. All nonvariable operands are already represented by formal symbols. Keep Y a variable during this traversal. Thus when its closure is entered there is no ordinary argument to that value. A pending case may be waiting. Follow the closure to its atomic answer once, independently of that case. If reached again with the same assignment, the entire prefix of steps to this answer can use exactly the previous code. It reaches the same constructor with the same stored references or the same ordinary neutral with its arguments. The former is then opened in the waiting case's own code. Different waiting cases need not use the same branch code or the same entries of a stored list. An ordinary external neutral survives, and its arguments in the long answer can be traversed with the same choices. In fact an external head occurrence in the η expansion of a variable is used only once with its given fresh binders.
* At a case in any new piece of code supply the selected branch with its own copies of the lists from the received label. At every ordinary head and each introduction use the corresponding expanded public prefix. If labels are copied, name the copies separately. Their parameters have not changed. Each stored original variable is still represented by one variable or a list of variables of its expanded declaration. Use defaults at unused holes and branches. There is no need to expand levels or execute Church projections in constructing this trace.

More explicitly, until the end of a piece with fixed assignments the next ordinary head and prefix are determined. A case scrutinee is evaluated without the waiting continuation. Its answer and the assignments in the selected branch are therefore determined as well. Apart from continuations at atomic answers, transfer to supplied code is either through one of the fresh entries or through a single atomic assignment as just described. This is induction over the delayed computation. On repetition of an atomic calculation re-use the local choices *only up to its answer*, including the same allocated entries for lookups in that calculation. Reuse is for a particular supplied closure in a particular environment, not for the syntax of an abstraction on different arguments. Ordinary nonvariable argument holes are allocated on demand at their particular supplying prefix. There is no cyclic demand to evaluate one atomic closure inside its own still pending head evaluation, since it would repeat the same calculation indefinitely. These rules require at most the indicated m. The enlarged calculation projects to the old one by forgetting unused copies and replacing each reference by its original. Expanding a label or header does not change the application of a formal symbol at which a case matches. This construction concerns the single calculation only.

In particular at a selected entry for a consumer in the context of J we know the entire supplied prefix. Even if its result is eventually used with different pending cases, the argument at the exceptional slot is supplied at that prefix. Repeated visits of the entry have the same closure there. This is why making many copies of each higher order slot while leaving the direct atomic inputs single is useful.

### Where the exceptional inputs occur

Apply the separation at f with the enlarged declarations. Retain the original marks at least through abstraction of the D parameters. A case can identify type parameters only at equal marked assignments. Coincidence of two implemented Church types does not license an identification. Keep the D code of J as c. Use its term assignments as the aᵢ. Supply fixed f from b in this equation, and specialize Y=O. Keep the received type variables of D abstract in c until the list equation. These are from negative T spines. Those at slots with no retained family can be given O throughout. Call the others P. They are mixed in the arguments by the cut proof. Their actual W are E record types. They will be used only in terms, with no bound on their fields.

All time 0 D family occurrences in a declaration are choices at positive mixed binders of their own original positions. They have just the immediate producer telescopes of condition 1. Their type parameters in stored fields can only be older assignments. In particular a literal earlier D choice in such a field also has just its immediate producer telescopes. The same assertions hold for a label copied during specialization, using its enlarged term declarations. Multiple copies can be counted as repeated handlers. An earlier received P used at a free occurrence keeps its originating negative binder. A fresh choice made on a prefix before f got its own family, even when bare. Thus no received P has been used as a new choice at another binder. The defaulting at the cut is important here.

The enlarged ordinary field types at J consequently have the indicated signs. To see this, start at the written positive proper domain V.

* A free negative use of P in V is negative in T. Its binder is on a negative spine, so the distance is even and must be two. The binder is therefore on the immediate parent spine of V and the use is a direct input. There is at most one in the entire V, even with different P. The exceptional input was atomic so was not duplicated.
* A mixed positive binder free in V can occur only positively there by condition 1. At its literal record type the handlers have their original negative signs, with their terminal changed to the new answer. Any older P entering a stored term type is at least three arrow inputs below its binder, through the creating positive spine and the immediate producer. It cannot occur negatively by condition 2. Later P cannot be captured. Continue down levels for earlier literal substitutions. This proves positivity of all additional uses.

In this reasoning the D declarations contain the implemented D families with the received P as parameters, before assigning their E types. The argument bounds the signs even if many other lexical parameters were listed and then ignored. The right-hand assignments at f really are ordinary terms at the specialization, by delayed substitution in the residual calculation. There is no need to quantify over implementations in c. No term variable of the exterior S has been introduced there.

### Forcing a used input and dropping an ignored one

Each exceptional input corresponds on E to an atomic variable of a retained E family of time 0. Its declaration was obtained at the supplying public prefix for that P. Look at its single assigned closure in an entry of the expanded list. If there is no head lookup of this input on the trace, we can replace the input by a default. More precisely use Bᵢ(b[Wⱼ]) as a positive field, inserting a function in c ignoring the exceptional input. This leaves all the head steps leading to the answer unchanged. A variable copied into a record but never inspected in any of its copies counts as unused.

Otherwise the atomic calculation of this input reaches a constructor. A neutral cannot answer a pending case at the formal family. Before using this consumer's result one can first evaluate that argument to the same constructor, discard the result and continue with the original application. This is also valid at other visits of this entry where the caller might not have caused the input to be forced. It has the same assigned closure. We explain finiteness of all such additional evaluations, since doing this at once may require extra evaluations within one another.

Regard the computation of a supplied atomic closure up to its answer as a separate part, with a main part for the rest. Distinguish the atomic bindings even for identical supplied expressions. In the original finite traversal order these parts as follows.

* Start with the main part alone. Initial atomic assignments available in it can be ordered by the earlier bindings at the cut, before the main part.
* On supplying a new atomic closure in a part insert its new part **immediately before** the current one in this list. Every previously available atomic reference was already earlier in the list. This includes references in the environments of higher order closures. Thus the new closure itself has only earlier dependencies.
* Looking up an atomic closure starts with its stored environment alone, stopping at the answer before using the waiting case. It can return references created in that computation, all earlier than its own position. In the waiting part these references are still earlier. Higher order application uses the old captured environment and the newly supplied arguments, so preserves this invariant as well.

Use the saved computation on repeated evaluations of a given atomic assignment. The ordering concerns the finite traversal with this sharing. An additional force just invokes the saved part for the exceptional argument, strictly earlier than the part asking for the test. That part exists with a constructor answer since the input was used somewhere. It may have been invoked originally only by a later lookup through a stored reference. The full argument list here is supplied at the head occurrence in the current code. In particular no exceptional argument comes from the pending case beyond the atomic answer. Induction in this finite order realizes all the extra requests using the same choices of expanded entries. The resulting finite traversal can be executed with ordinary copying and no actual cache.

One can implement the additional test as a case with each branch returning the old application, using no tuple entries of that case. Do not introduce a new guard on the repeated copy of the old application in this instruction. The guard is put once at entry to the consumer, after the prefix and the direct input. Equivalently implement it directly on the actual Wⱼ after choosing the replay level larger than the case count of the extended traversal. It is a Church elimination at the **whole remaining result type**, with handlers returning that application. Its use of the input precedes every further elimination. At a neutral input this keeps the neutral and all its type applications. Thus this ordinary term is strict in exactly the sense above, even on inputs unrelated to the trace.

The extra test is at an input whose type in the list declaration is literally Pⱼ. Structural maps on other literal occurrences in that declaration have no support there. When the original calculation inspected a copy through a tuple, the finite replay already guaranteed an actual constructor even through the intervening level changes. For the earlier inspection use the extended symbolic calculation and a new common replay level, with empty initial decorations. There is no requirement that an earlier budget work for the longer traversal. The original term can still use its own copy of the input after the test.

This produces the required equation with the consumers either strict or reduced to positive fields. In particular it addresses the case where the same original piece of code had different uses. It does not claim a strictness transformation of arbitrary terms satisfying only a list equation.

## Are the resulting types smaller?

Here is the step rule needed for this argument. Read it on the original closed public type. Permit finite sibling copies of nonvariable term domains, recursively. Take any positive proper domain V and remove its one exceptional direct input if present. Use the following closed fillings at free occurrences, independently and only at their own slots.

* Nonmixed slots have O. At each spine form the allowed sets for all its mixed slots by finite stages starting at O as in [the previous descent](global-nesting.md#a-relation-on-closed-types).
* At a positive spine use sums of producing telescopes, as before, with repetitions allowed. At a negative spine, for a mixed variable X, use products of the positive domains having a direct X input, removing that input in each. Permit any finite list of these reduced domains. At either sign, occurrences bound at this spine can use any earlier stage. A variable from a strictly enclosing spine can use any of the types already allowed there.

Both constructions use only the original slots. For D's earlier families the sums describe their actual immediate signatures, with omitted caller variables. The mixed parameters from negative enclosing spines in these sums are filled with the corresponding product choices. Conversely each component in a product for a received P is a reduced field Gᵢ of the very public opening that received P, with earlier insertions. Multiple lexical copies of an input from a case may be assigned distinct variables. The origin statement here is about the declarations of the direct exceptional occurrences, which are inherited from their openings. The other exterior occurrences on that spine in the product are assigned products at the preceding stage by the list lemma. Earlier positive literals are at their recorded levels and their remaining inherited assignments come from strictly higher spines. They cannot refer to a variable bound on this later spine. This verifies the stage rules by induction from outer spines inward, using the level induction at a positive spine and the consumer product induction at a negative one. Thus the extracted positive field, possibly a reduced consumer, really is an allowed step.

The two conditions persist. The root of an extracted domain is positive. Every inserted type other than O occurs positively, including insertions in the types being built at each stage. For a positive mixed binder only an immediate producer terminal would have the wrong sign, and this is replaced by a fresh R in the sum. For a negative mixed binder the only negative position in a selected field is removed. In a sum at a positive spine, the original immediate domains keep their negative sign and their internal bindings. The terminal replaced in each domain was free there. In a product at a negative spine each reduced domain keeps its positive sign, under two arrows. Its deleted input was free there. Both fresh Church answers are nonmixed. In particular the negative spine of a product handler binds no local variable. Joining a closed insertion at a terminal cannot introduce a use of another binder. Nonvariable copying cannot duplicate an exceptional direct input, whose domain is a variable. This proves preservation, including multiple insertions on a single path.

To verify termination one may overestimate these steps, dropping signs and permitting arbitrary finite sibling expansion. Allow a choice of any proper domain with or without deleting an input which is just a variable bound outside that domain. Keep O as the sole choice for nonmixed variables. Use the depth induction of [the generalized termination proof](global-nesting.md#a-simpler-termination-proof-from-review). Here are the extra details.

1. If a schema is filled at free occurrences by good closed types, a deletion made in the schema can apply only to a remaining exterior variable, never to an inserted closed type. It leaves depth at most that of the selected domain and strictly less than the original schema depth. On a concatenated spine, an input coming from the closed part cannot be a variable bound above the **whole** spine. A step strictly inside a closed insertion is still a step from that insertion.
2. As before, a new sum handler with R set to O is a smaller original domain with good insertions. If a step selects that handler with an extra deletion, perform the deletion before applying the smaller-depth induction. Within a handler the last result R is absent from every input, so assigning O to it cannot spoil the comparison of inner steps.
3. In a new product each reduced component is a smaller domain with good insertions. The handler of the Church product at R=O is a list of arrows from these closed good types to O. It is good. Indeed any step selects one of those types or a domain inside it. The trailing O adds no term arguments or mixed choices. A deletion on selection of a whole closed component cannot remove an input bound outside it. For the whole product the only additional possibility is selecting the handler itself with its answer set to O, again good. Expanding these types is harmless because expansion is transitive, so good types remain good on expansion.

Thus the same simultaneous induction on stages, with induction down the spines for earlier choices, still proves termination. In using the overestimate keep the **directions of the formation rules** attached to their original binder positions. Equivalently allow either kind of record at either sign subject to the same terminal or direct input requirement. No induction is made on the number of copies.

Starting with Z(S) ≤ S, a step of the indicated kind available for every Z(S) ≤ T with the two conditions is impossible. The original split composed with S ≤ V[W] (using the reduced V when necessary) would enable another step. This gives the proposed exclusion.

## Checks and open step

Use K(A)=∀P.Z(P)→(P→Bool→I)→A in T=∀A.K(A)→A. Write true and false for the two projections and i for identity at I. On z:I the supplied fields at P=I are

    a = pure i         r x c = c[I] x z.

Use the decoder argument

    f ((a[I] (λx.r x true))[I] (r (b[P]) false)).

The open encoder sends p[A] the function λz.k[I] a r. Thus the same field r is used both ways. In the first use guard it by x[Bool→I] (r x), and in the second ignore the input by using r (b[I]). This still works. Forcing both or ignoring both fails. Product replacement for the strict use works, and only the reduced consumer in the second use needs to carry z. This type passes the two conditions above and has a positive use deeper than a terminal in the negative spine.

A second example has K(A)=∀P.Z(P)→(P→P)→(P→Bool)→A. Choose P=Z(Bool), send pure (pure z), identity and λw.w[Bool] id. The observer sends f the result a[Bool] (λw.h₂(h₁ w)). Products have the two entries Qᵣ and Bool. Budget one fails and budgets two through four succeed. This also passes the new conditions and goes beyond the [immediate test](global-phases.md).

On a9a2d5c plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/deep.py` (SHA-256 `01503b17d71e7e40388b40f14d04661446b13c235a07a9438c7e6bc82bfa12bc`) passed 19 checks with 381 cached contractions. These include the earlier ignored-input counterexample without defaults, the two new examples with the stated failures and Joint and Binary for their actual reader equations. The 20,000 limit did not intervene. Neither reader type meets this test. A first distance checker counted ∀Y.X as a direct input at X. Requiring the actual leaf corrected the disagreement. The two syntax checks now agree on 173,442 closed expressions through twelve nodes, with 165,999 meeting these conditions. None of the extra cases over the immediate test occur that small.

Two independent reviews identified the non-strict obstruction and checked the subsequent repair, including the ordering of extra forces, the retained marks and the products. The tests check specific terms and syntax. They do not implement or verify the general expansion of a symbolic trace. The conclusions use ordinary arguments conditional on the earlier specialization and replay.

The original problem is **open**. A positive mixed binder with a deep producer remains possible. A negative mixed binder can receive more than one direct input in a domain or use a function returning the hidden type. Can a two-input operation be represented with the same closed filling discipline, or does the comparison of two independently supplied hidden values force a different approach?
