# Which private choices can interrupt descent?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7724137542) · local 97830a7ac2c7272ae83d395d6198748508b9f61f, main 95fcb45.

## Route

Start from the [repeated return test](global-fresh-result.md#applying-it-again). At a closed target T of a fixed Z(S), ask what allows an instantiated proper domain V to get bigger. In the [two-sided construction](global-dual.md) a nontrivial record must be constructed at one occurrence of a chosen type and opened at another. Trace which binder supplied both occurrences. Check freshening on repeated choices, type parameters copied by a case, passing a bare variable as an argument of a second call, overapplication and the reader controls. Test the result against a successful split using a record crossing. Seek an induction which remains valid when the choice really is used in both directions. If the same obstruction persists through the exploration limit, pivot to how type variables get into a record.

## One origin for both signs

Use the generated syntax of [the two-sided procedure](global-dual.md#proof-by-following-the-open-equation), applied to [the separate equation](global-residual.md#the-separate-equation). In particular the external answer is the η expansion of f z. Give each compound choice at a public application its own lexical family name. Repeated executions of this piece of code use that same name. A literal occurrence of q in this discussion is in the **lexical** type, before supplying any actual values to bare variables.

For a binder ∀X read the signs in its body, with a positive root. If a case actually opens a record of the family introduced here, X occurs with both signs in that body.

To see this, in the owner's code give the public head declaration positive sign and the goal of a supplied argument negative sign. At the type application, the literal occurrences of q inherit precisely the signs at X. Following an arrow into a term argument changes positive to negative, introducing a term binder in a supplied argument changes negative to positive. The result side and universals preserve signs. These are the only sources of ordinary declarations. Taking a variable out of a stored tuple keeps the declaration with type variables renamed or identified with parameters. Supplying a bare variable at another call cannot create a literal q, even if the variable currently stands for that family. Another occurrence of the same private compound as a type operand gets its own name. The outside spines use only bare variables. So a case inspecting a literal q head result requires the positive sign, and a constructor at a literal q goal requires the negative sign. This includes a possible case for the initial tail. Independent review checked this argument.

One can remove **simultaneously** every family with no matching step in the open calculation. Give it O, replace its constructors by b and its cases by defaults at the translated result types. Translate the retained declarations, records and branch bodies. Each surviving β or matching step still commutes with substitution. Steps in discarded subterms can be omitted. No discarded case on the way to the long answer could have been entered and left without a matching step. Thus the same answer is obtained. The argument also applies to unused families at mixed binders.

This alone does little for descent. A spine ∀A.A→A already has both signs. There is a stronger distinction between an occurrence at the **terminal result** of that spine and one inside its term domains.

## Tracking one execution

Use a head calculation with delayed substitutions as in [the generation proof](global-specialization.md#following-just-the-needed-calculation). At entry to a head occurrence keep its whole public prefix together, including type applications and unevaluated term arguments. The arguments are closures with their original declarations and environments. Prepare a branch only at a constructor-case step. In following the long answer take fresh parameters at introductions.

The following refinement of the typing of this **calculation** is useful. At each execution of a public head prefix give each new family choice in it a fresh mark. Two runs of one piece of code get different marks. Think of the resulting actual types as built with uninterpreted symbols qᵢ, one for each mark i of q. Marks are bookkeeping and have no term operation.

* In a supplied argument goal, mark each new literal application by its choice on the head prefix. Other literal applications already present in the declaration of the head keep the marks of that declaration in its current environment. Distinguish positions even when the unmarked types are equal. A variable receiving a type takes the whole marked type it was given. It is still a bare variable in its lexical code.
* At a binder in such an argument, retain the marked domain in its declaration for this visit. At a variable lookup the marked declaration agrees with the type of its assigned closure. Copy a stored declaration together with **its own** marking. In particular a record can contain variables which have different markings on otherwise identical types.
* At a literal constructor goal use the mark supplied by that goal. At a case use the mark of the literal result of the public head prefix. For a matching step identify only the parameter variables as in the original generation. The tuple brings all other assignments, including the markings of the declarations it stored.

These instructions give equality of marks at a matching step. Here are details to avoid assuming any equality between two visits to the same code. Inductively type the pending list at the current marked type. Ordinary introductions propagate the marked domains and substitute the whole actual marked type for a received type variable. At an ordinary head lookup, the declaration and the stack of its public arguments agree by construction. The important remaining boundary is where a public prefix joins the old stack.

1. At a bare answer this join was typed by equality of the **same lexical variable** on both sides. Its assignment is one marked type. No comparison of two independently marked literal applications is needed. The same rule applies at external heads in the long answer, which have no literal applications.
2. At a literal answer the prefix starts a pending case. The expected scrutinee type is precisely the marked result just computed for that prefix. At a constructor the result comes from its marked goal. Thus the case and constructor match at equal marked types by the pending-list invariant. Equality includes the actual marked values at every type parameter. On resuming the case, the added declarations retain their original marking. A literal in a stored field need not have the same mark as one in the caller's declarations. There is no such requirement at this step. One can regard the markings of those **fields** as extra existential data of the tuple. Typing the branch at its old bare answer uses only the common assignments at the identified parameters, the fixed variables and the individual marked declarations. This restores the invariant.

This accounts for every way the generated code uses a literal application. In particular the assertion would require a different proof for a language admitting arbitrary direct matches between two literal family types. There is no such rule here. The proof does not mark a single free type variable differently at different occurrences of a lexical bare match. If an actual value is sent through a bare type slot, its marks are passed intact.

It follows that at a matching step the constructor's literal goal and the case's literal scrutinee have the **same execution of the original type choice**. This is a property before implementing the records.

## Moving a case to the constructor

Consider one remaining family q whose originating binder X has both signs, but only **negative** occurrences in the body apart from its terminal result X. Equivalently the occurrences in the leading term domains of this spine are all positive, measured at those domains. The sign proof now gives a **single case site**. The only possible positive occurrence is the final result of the very application introducing q. This includes a leading choice when the initial tail requires a case.

At that site the lexical answer is a bare variable A. Choose the parameters of each family in generation to include *all* current local type variables, leaving only fixed variables implicit. Replace q everywhere by A, meaning the appropriate parameter projection or fixed variable. In the head prefix now use A at X. Remove the case surrounding the prefix. At each constructor site s for q put the corresponding body of the removed case, as follows.

* The stored variables of s are present at the constructor. The original caller variables are available there too. In tracking a literal q from the application into an argument we have the whole caller context. Introducing more variables preserves it. If the literal is subsequently read in a declaration received through a case, its whole original context was captured in the tuple, with the type parameters and fixed global variables available separately. Carry the list of references to the original context through these copies. This proves availability by induction on the origin of the literal. The references are variables, not calls to recompute the original values.
* Identify the parameter variables of the branch with those of the literal application here. Give the caller variables the references just described, and the other tuple variables their original references at s. This is well typed at the projected A. All the type parameters remain distinct lexically. Two term references in the branch may now denote the same variable. Supplying repeated variables as stored fields does not change their declarations or the implementation.

For precision one can do this substitution on the original finite tree of generated code, keeping a separate label for each constructor site. There is one branch for each encountered label at this case site. Only visited constructor sites are needed. At a label inside another such branch follow the same instruction. There is no cyclic expansion. If a site t occurs inside the branch for s, the first visit to s precedes the first visit to t. Every traversal of the branch begins with the corresponding matching step. This orders the finitely many replacements. Each branch moves just once. Unused holes can have defaults.

In the old calculation the prefix under this case had to deliver a constructor. The constructor goal has the same mark as the case. Thus its retained caller references are those of the waiting call itself, including their old term assignments. On the new calculation reaching this site the inlined body therefore has precisely the references that were going to be supplied by the matching step. Follow the old calculation, omitting the push and the discharge of this case. Equivalently keep them as ghost instructions until their encounter and check each ordinary step with the type projection and the stated variable substitutions. Other case steps simply copy the translated assignments. This proves the long answer is unchanged, including when a second execution of this application intervenes before a return.

One can move all such cases in the same original tree using the same first-visit order for their labels. References in moved branches are composed as ordinary variable substitutions. The proof uses the marks from the original calculation throughout. It needs no general equation for an arbitrary element at the chosen type.

Consequently a compound family retained on this calculation must originate at a quantifier having occurrences of **both signs inside the term domains of its own spine**, taken together. Count a variable only to the right of its binder. A positive use in a domain together with the bare terminal result does not suffice.

## First unbounded exclusion

Call a binder **mixed in the arguments** if it passes that last test. Suppose Z(S) ≤ S. For every closed T with Z(S) ≤ T **there must be a binder mixed in the arguments somewhere in T**. In particular take T=S. This is a necessary condition also for the full Z law, and for H by [the open maps](global-cps.md#one-argument-with-two-separate-lower-bounds). Here and below b:O is allowed.

Indeed, otherwise after the change of programs above there are no families left. Before reaching f all actual type choices are made from Y and O. Following a bare variable or copying it through a binder preserves this assertion. Removed choices given O can be kept as empty symbols, interpreted at O. By the [first extraction at f](global-residual.md#extracting-the-domain), after Y=O we have S ≤ V[O] for a positive proper domain V of T. The extraction applies directly to the changed code. All new references are to variables of the same side, with only public declarations, and the globals of the two sides are still separate.

Compose with the fixed original split to obtain Z(S) ≤ V[O]. No binder in V[O] is mixed in the arguments. Capture avoidance preserves the local occurrences, and O has no argument. The number of arrows strictly decreases since V was a proper domain. The endpoint without arrows does not even have the required domain. This is a contradiction. It does not exclude nonrecursive splits with no original self split.

Two independent readbacks checked the markings and moving branches, emphasizing the reference maps into the whole caller context. More explicitly a literal occurrence carries a substitution from the variables in its introducing context to references in the current context. Extend by weakening on introductions, copy the references on storage and compose with the fresh renaming on reopening. Its application to the current assignments gives the original assignments at the marked choice. This invariant is maintained in the **symbolic** calculation. It need not hold after implementing level changes.

## Omitting what the caller already knows

In the same symbolic calculation one can shorten the tuples of the retained families. At a constructor site s for q the references of the introducing call are already known by its literal origin. At any case site on q, the references to **that** site's introducing call are known in the same way. The marks give equality of the two introducing calls whenever the sites interact. Thus one can omit from the tuple the term variables of the original caller and recover them using the references at the case site. Keep the type parameters unchanged.

Here it matters that a variable is a reference to an original declaration, not merely another variable of the same type. Work in the original tree with full contexts. When a matching branch is entered, assign its original tuple variables by the retained fields and by these references. Thereafter the code can use all the original variables with this substitution. A nested case has its original list of references in this very context. Compose with the substitution already made. At each original constructor site supply only the retained entries using the same convention. This is an ordinary finite substitution on the tree, including in the branches moved above. It can be done simultaneously using the original references. At every visited step the recovered assignments are the original ones by the equality of the marks. Keep any unvisited branch a default. Omitted term entries do not occur in types. This proves the translated calculation with the shorter signatures **before** the finite replay. Use [level changes](global-specialization.md#implementing-the-cases) just for these shorter signatures. No equality of adjusted unknown functions is being used to justify an omission.

### A class with mixed arguments

Impose both of the following conditions on T, calling a spine mixed if one of its binders is mixed in the arguments.

1. For each binder mixed in the arguments every **positive** occurrence in the term domains of that spine is at the terminal of such a domain. Other occurrences there must be negative. Signs are from the respective domains.
2. No mixed spine has a mixed spine inside one of its term domains. This allows several mixed binders on one spine, and mixed spines in incomparable positions.

Under Z(S) ≤ S, **no such T can have Z(S) ≤ T**.

For a retained q, every literal constructor goal comes immediately after the introductions of one argument of the very public application choosing q. Indeed its originating occurrence is the terminal specified by condition 1. There is no other route to a negative literal from this choice. The full context at that constructor consists of the caller context and the introductions of the argument. After omission its tuple stores exactly that argument telescope, apart from possible unused cases. In particular no outside S fields are needed there. The argument is a public domain D and its terminal was the chosen X.

Consider a closed actual instance of the resulting family at a finite level, with Y=O. Assume that the actual type parameters and fixed type assignments have no mixed spines. Its type also has none. To verify this induct on the level, simultaneously for all these families.

* At zero use O. At a positive level the outer Church answer R occurs in its domains only as the terminal of handlers. A handler has the telescope of D with terminal changed to R. Local binders on that telescope have precisely their old occurrences in its term domains. Changing the terminal cannot add a mixed binder. There was no mixed spine anywhere in D by condition 2.
* Earlier slots in these fields are filled by parameters, fixed variables or applications of families at the preceding level to such variables. They are independent of the local binders of D. In fact the slots come from the declaration of the head and the type applications on its spine, all in the caller context, before entering this argument. No argument of a family in this signature needs a type variable newly received **in** the tuple. After the caller assignments these insertions are closed and have no mixed spines by induction. Closed grafting at an atom can concatenate result spines. The earlier binders acquire no occurrences in the appended closed type. The later ones have none in the earlier domains. Thus no new mixed binder is created.

For the fixed assignments first evaluate the leading choices on D's side, using just Y. These are the global type parameters on E's side. The preceding proof for D does not use those E globals. Thereafter use the assertion for either side in time order. Every actual type available before f after Y=O has no mixed binder. This includes choices passed through bare variables and the level-N types of parameters, which need not decrease in level at a transport.

Again extract S ≤ V[W] at f and compose. All mixed binders in the next target are inherited from V. The conditions persist since the fillings are closed with no mixed spine. Every inherited mixed binder has strictly smaller depth, measured by the number of arrow domains enclosing its quantifier in the type. No new occurrences bound by it have been created. Thus the maximum of these depths strictly decreases until either the extraction is impossible or the first exclusion applies. This proves the assertion.

Independent review checked the shorter signatures, including the references for simultaneous choices in one head prefix. In this class any retained literal in an immediate stored domain originating higher up the spine comes from that same prefix. A higher mixed spine would violate condition 2. The whole creating context is available for those sibling choices.

## A repeated call with an intervening record

Let s be Bool. With Z(s) as before, write

    C(L) = ∀P.(P→L)→P→L
    U(s,X) = ∀L.C(L)→(X→L)→s→L
    V(s) = ∀X.U(s,X)→X
    K(s,A) = (V(s)→(s→A)→A)→(s→A)→A
    T = ∀A.(K(s,A)→A)→A.

Use pure a = ΛQ.λo.o a. Take

    v(z)[X] u = u[X] (ΛP.λg.g) id z
    E p[A] k = p[A] (λz.k (λw g.w (v(z)) (λr.w (v(r)) g))).

Supply Y and the function λa.a calc f. First use

    calc v k = (v[Z(s)] u)[Y] k
    u[L] c g a = c[Z(s)] (λr.r[L] (λz.g (pure z))) (pure a).

The private choice at X has just its terminal positive in the body. The other choice at P opens a record before the outer case gets its value. Move the latter to the g argument by using

    calc v k = v[Y] u
    u[L] c g a = c[Z(s)] (λr.r[L] (λz.g (k z))) (pure a).

Both give the required p[Y] f. On that equation alone replacing k by f also succeeds. To force the difference give the first call the continuation λz.calc (v(m z)) f at a free m:s→s. On input v(a) the first two give f(m a), the last gives f a. Thus omitting a reference merely because the two visits happen to give the same final answer can be unsafe.

## Checks and remaining question

On local 97830a7 plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/mixed.py` (SHA-256 `5df098835e76d9cc7baffc3675a73cb2cd1d4feab1ebf4558586ea6272414a84`) passed 14 checks with 430 cached contractions, below the limit of 20,000. These include the preceding changes of caller, the actual reader equations for Joint and Binary and a [mixed callback](global-interfaces.md#why-discarding-every-private-return-fails) with each reader as source. The first probe incorrectly expected just P to be mixed in the arguments inside V(s). The L of U also has both signs in C(L). Correcting this expectation leaves the conclusion about X unchanged.

Two calculations of the mixed binders and the two conditions agreed on all 173,442 closed types through twelve nodes, counting variables, arrows and universals once each. There were 129,489 types without a mixed binder in the arguments and 166,284 satisfying both conditions. At the latter types 142,913 positive proper domain positions were checked for strict loss with O in the open slots. This tests the syntax, without implementing the proof of record omission.

Combining the [return and menu requirements](global-fresh-result.md#checks-and-limits) for a self split with existence of a mixed binder leaves three through twelve nodes after also requiring a non-atomic positive proper domain either open or meeting both positive return conditions. The closed-domain test uses the original split for another descent. The three types are

    ∀A.((∀B.A)→I→A)→A
    ∀A.(I→(∀B.A)→A)→A
    Z(∀B.((∀C.B)→B)→B)

where I=∀B.B→B. All three satisfy conditions 1 and 2. Hence the combined necessary conditions exclude all the enumerated carriers for Z and H. The unbounded exclusions above are ordinary proofs, conditional on the symbolic specialization and replay. The checks are finite and no kernel verification is claimed.

The original problem is **open**. Two mixed spines can be nested and a positive occurrence in a domain can be deeper than its terminal. In the first case a single record may copy another mixed spine, in the second a constructor need not be in an immediate argument at all. Can arbitrary finite copying of mixed spines through closed assignments sustain descent?
