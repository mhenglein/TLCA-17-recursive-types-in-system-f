# How does a new result type enter the calculation?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7723900969) · local aaa7f2a7e2ba0abf7f1641ad3e786502104dbc92, main f523ee1.

## Route

The [positive domain](global-residual.md) can begin by taking an argument. A fresh type can even come in that argument. Instead of following the arriving data, follow the **goal** of the calculation. Ask which head can deliver a fresh result. Account for overapplication at compound types, earlier calls, mutable choices of actual indices, and reopening a case. Check the reader examples and whether this test can be iterated at a deeper goal. Look for a proof on arbitrary carriers. Pivot on the exploration limit if the test still permits reuse of an earlier call.

## A necessary return position

On any result spine read through arrows and universals to the final atom. Call the result local if the atom is bound by a universal **on that spine**. An atom bound above the domain is not local there.

**Claim.** Let S and T be finite closed types. A split Z(S) ≤ T requires a positive proper arrow domain of T with local result. This refers to the written T before filling any type slots. There is no restriction on private type operands or their number. Thus for Z(T) and H(T) the same test is necessary for the full law. Allow b:O.

Use the [separate equation](global-residual.md#the-separate-equation) and the symbolic presentation there, before implementing its two sets of records. After exposing f J open J with the fresh list of S. Its goal is the last type variable L of the result, meaning the fresh variable assigned to the binder of the result atom. It need not be the last universal on the spine. The required head is z on E, with its whole fresh list up to conversion.

On D the term variables available at J before this opening have types independent of L. Besides the permanent variables these are public variables received at positive proper T domains, with the lexical substitutions of the record presentation. They can include copies through cases. Keep their lexical types, never replacing them by accidentally coincident actual types. The new outside variables from the S list can involve L, but are neutral external inputs. The use of such a variable as the head, even under a pending case or further eliminations, would leave that same neutral head in the answer. It cannot yield z. The same holds for f, b and other auxiliary heads. The distinction between a public variable and an outside variable follows their introductions and is kept on copying the environment.

Suppose no positive proper T domain has a local result. Look at the D code at goal L. Apart from the impossible heads, it can do the following.

* Call a public variable with its eliminations. Its written result is a variable bound above that domain. Thus in the lexical code its result is an already assigned type variable or an already specified formal family applied to parameters. It is independent of L. Choosing an argument mentioning L at a universal of this domain does not modify that result. In particular this cannot give L directly.
* Open a case at that same goal L. Its scrutinee is a public call of the preceding kind with formal result qⱼ(α). In particular the **parameters** α contain no L. The selected branch keeps the caller variables and adds the other variables of the stored tuple. The declarations of these additional variables can involve only the fixed context, α and newly bound type variables of the tuple. These latter variables are distinct from L. A type actually equal to L at runtime does not justify a lexical identification here. Thus the new public variables again have types independent of L.

In the second case follow just the selected branch, without imposing this invariant on the computation inside the scrutinee. The latter can run on both sides and use L. It has to reach a constructor before continuing. No ordinary neutral including z inside that computation can dispose of the pending case. At a case step the projected bindings are variables, so an outside variable stored this way remains an outside variable. It is not a new polymorphic oracle available for changing the head.

The finite calculation cannot keep selecting proper branches forever. This proves the claim. The reasoning uses a property of the generated syntax, namely that at an ordinary atomic goal the only case needed is on a public head with a possible private suffix. That property is why one cannot argue just by inspecting the type of an arbitrary head before checking overapplication.

## The sign of the local result

Take the first local-result call in the preceding argument, continuing at the selected branch of each earlier case and leaving its scrutinee out of this choice. Let V be the public domain of this head and A its result binder. An occurrence in a term domain below is measured from that **term domain's root**, not from V. Apply the same convention to S and its result binder L.

1. If L occurs in a leading term domain of S, then A occurs in a leading term domain of V.
2. If L occurs positively in a leading term domain of S, A occurs positively in a leading term domain of V.

Here is a proof of both refinements suggested in independent review. Use the ordinary finite implementation, keeping all adjustments to the actual arguments at this visit. The result binder A is local. The variation of this single application of the head at V changes only the indicated type slot and the term arguments specified below. Earlier instantiations of free variables in V do not introduce any occurrences bound by A. Keep every other type operand, including later ones, unchanged. Maps around the head can be pushed through the ordinary eliminations. No level map acts at the final result variable A itself, since the variable at that point came from a type binder and its replacement has empty support.

### If the call produces a record for a case

Suppose there is no positive occurrence in the indicated V domains. At full level N the application must expose the Church constructor used by the case. Use the graph model with all predicates containing bottom allowed at every tag, and all free term variables at bottom. The implemented head and each argument pass by ordinary typing at their actual types. Every constructed record of positive level is nonbottom, even if all fields are bottom. Apply it to a tag and handlers returning a fixed nonbottom constant. This is a raw graph observation. The level bound guarantees a genuine constructor all the way to the case.

At the type application for A alone choose bottom-only at the same actual tag. By nonpositive variance in A, every actual term argument still passes, with the other predicates unchanged. The output must therefore be bottom. It is the same raw graph as before, a contradiction. This proves the positive requirement for a case-producing call even without the hypotheses on S.

### If the call gives the final result directly

Here the implemented application is of type L and is convertible to z applied to the fresh Σ. Introduce a fresh type L′ and g:L′→L. Again suppose A has no positive occurrence in any leading term domain of V. Give A the type argument L′ instead of L. Transport each term argument to its new type by the nonpositive action along g. This is the structural action at the original A occurrences. At an arrow reverse direction in the input, under a universal keep the new binder, and at a subtree without A use identity. Equivalently, form the maps before inserting any of the other actual operands. Specializing L′=L and g=id gives the old terms by βη. The changed application t has type L′.

The β-normal head of t cannot be g, whose applied result is the distinct rigid L. Every other ordinary head survives this specialization. Thus the head must be z. Compare its type operands with the required list. They are unchanged except that the result slot is now L′. Indeed a compound would survive, and the fresh variables of Σ are distinct. The term arguments at z have the domains of S with L′ in that slot. At g=id and L′=L they give the corresponding original variables up to βη. Replace z and the other extra variables inside these arguments by defaults if needed, preserving that equality.

Give L′ and L the same tag with predicates P′⊆P, and g the raw identity. It passes. If the list of input variables passes at P, typing of these terms implies that the identical graph list passes at P′. This uses the open specialization equation with equal codes. By [strict dependence](global-projection.md#what-the-inverse-has-to-preserve-before-type-substitution), a positive occurrence in any one leading S domain contradicts this implication. Other inputs can be bottom. The special labels for that test can be chosen wider than the finite expressions being used here. This proves the second refinement.

If A is absent altogether, the change of type needs no map. The same implication would hold between arbitrary predicates at the two equal tags, without any inclusion requirement. Strict dependence in either sign is impossible. This gives the first refinement.

### Applying the test to the recursive carrier

For a Z(T) split, the [isolated tail calculation](global-cps.md#moving-a-tail-back-into-the-original-slots) already requires a positive occurrence of the leading result in one of its term domains. Hence **some positive proper domain of T has its own local result binder used positively in a term domain of that same spine**. This test does not require all quantifiers to have an occurrence of both signs.

### Applying it again

Suppose Z(S) ≤ S for a closed S. Fix this original split. For **any** current target T with Z(S) ≤ T, the [independent closure argument](global-residual.md#a-field-with-a-public-introduction) gives S ≤ V[W] through an instance of a non-atomic positive proper domain of T. Compose the original split with that retraction, and specialize Y=O. This gives

    Z(S) ≤ V[W].

In particular one can repeat the test at that target. No retraction from the current T into V[W] is asserted. The sign hypothesis on S holds forever since S stays fixed.

There is a small clarification about the leading result condition in [the tail test](global-cps.md#moving-a-tail-back-into-the-original-slots). For a compound operand use the positive endpoint proved there. If the original operand at the result is already Y and there is no positive occurrence in the leading term domains, specialize to the separate equation f z, then change just that operand to a new P. Transport the domains along g:P→Y by the nonpositive action. In the resulting term at P the normal head cannot be g, whose result is Y. Every other ordinary head survives P=Y and g=id. It would have to be f, again impossible at P. Thus the leading positive requirement applies also to a bare operand and to each new closed target.

For the following simple test one descent suffices. If the only occurrences of the result A in the leading domains of T are positive, take the [bare choice Y](global-cps.md#moving-a-tail-back-into-the-original-slots) there **before** passing from the open split to f z. The two-sided generation retains a bare leading operand. If V is closed, or its only free variable is such an A, then the next target is just V with any free A replaced by O. An inserted O can give a local result but has no occurrence of that result in a domain. There is no capture in either direction. So V itself must have a positive proper domain with positively used local result. Keep all other possibilities for V, including any other free variable, as inconclusive. Repeating requires only composing with the same original split. Independent review checked this use of a fixed S and suggested also testing the root at the new target and fixing more variables.

## Checks and limits

On local aaa7f2a plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/fresh_result.py` (SHA-256 `6bf87facd33747fcf0edcf1732523bfe08dca0aeb06be26832576f59e8cb8fb1`) passed 6 open checks with 224 cached contractions, below the 20,000 limit. Joint and Binary still give reader recovery and iteration. Their carriers both have positive use at the root and **no** positive proper local result. This excludes a Z split into these carriers, including with a different closed source. It does not exclude the reader equations. The record example of [a fresh type in a term](global-residual.md#a-term-that-carries-the-first-fresh-type) meets the positive result condition.

Two syntax calculations, one using binders on spines and one tracking lexical binder depths, agreed on all 41,272 closed types through eleven nodes, counting one per variable occurrence, arrow or universal. The identity at Z(S) was a positive control for the proper position. For a proposed self split the counts are as follows, classifying by the strongest positive proper result found.

| Positive leading use required | No local | Local unused | Used only negatively in domains | Positive use in domains |
|---|---:|---:|---:|---:|
| All | 14,138 | 1,216 | 1 | 65 |
| Also passing the [menu comparison](global-menu-game.md) | 13,829 | 1,216 | 0 | 64 |

The simple one-descent test above leaves zero of the 64. This enumeration checks necessary conditions on types. It uses no bound on program size. The mathematical deductions are ordinary proofs conditional on the earlier arguments. Independent readback checked the first local call, the separation of tuple binders from L, the sign argument and descent. These results have no kernel verification.

The unrestricted problem is **open**. A free slot of V can still be filled by a type larger than T. Can such a slot provide the new return if its binder is used in only one direction?
