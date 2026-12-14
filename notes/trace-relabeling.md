# Can a trace inspect its labels?

14 December 2026 · 17-ARBITRARY · A124 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7705138882) · base 1917bcaa29976b409ba3ed5644154f07739771e4

## Route before implementation

[C119](charged-tests.md) ends with an assignment of Church tokens simulating a chain. Its stages use different term tokens as addresses of an unrestricted predicate. Can the actual encoder and decoder make such a choice based on the identities of those tokens?

### Transport a whole computation

Define a map of the webs in [C117](exact-resources.md) to send each term token to a term token but each type label to a **bag** of type labels. On both slots, taking the mapped result must commute with taking results. Term demands use the image bag, type demands the concatenation of the image bags. A single label may be copied, erased, or identified with another.

For any cost homomorphism require pointwise transport of the term environment and a whole supply of the image of each offered type label at the transported cost. A variable type operand meets this condition by assumption. A compound type operand meets it vacuously, since its tag is empty in the model. At a binder extend the cost homomorphism by the appropriate action on bags. Check that the fresh variable in the new environment offers the required supply and that every term table entry transports. Then **the same trace** of the actual programs should work on the mapped pair for every map. If a pair of maps agree on the target token of a trace, they must agree on its source token by the open law. No uniqueness of a selector should be assumed.

Build one concrete countable web with commuting term and type slots admitting arbitrary replacements of primitive names and type labels as above. Store a primitive name, an index for the type demands and an index for the term demands. Use an enumeration in which nontrivial decompositions strictly reduce the index of the result and the corresponding indices of all demands. This should allow replacement by recursion. In particular find a web with genuinely noninjective maps on the term names, acting independently of type labels.

### Test a collision

In the Church assignment of C119 simulate one step. Give distinct type labels to the initial guarded observation and the outer answer of the new pair so that even after identifying all the primitive term names, the first answer can be true while the next is false. Choose an allowed relation for the handler guard too. If the two addresses coincide after identification, the initial demand alone should force the final answer for any admissible choice at the outer unrestricted universal. Seek the exact two opposite answers after mapping, with an ordinary check of the simulation before mapping. Try to generalize this to arbitrary sequences and to arbitrary arrangements of the intermediate observations. An address using genuine term structure might survive the identification. Test that possibility and both recovery examples.

The target is an obstruction for arbitrary representations. Eliminating just the addressing convention of the earlier simulation would leave genuine choices of other tokens and other types open.

## Result

[C120](../research/claims/C120.md) proves the transport of traces and the collision. A demand with one extra term slot survives the same comparison under **every** map. This distinction concerns the actual program tables. No uniqueness of an output token for a given input is needed.

### One witness before all maps

A [map](../formal/FrontierResearch/TraceRelabeling/Link.lean) from w to v consists of f on term tokens and g from type labels to bags of type labels. It commutes with rolling up both slots. Apply f pointwise to a term bag. Replace each label in a type bag by its g image and add the resulting bags. There is no injectivity requirement.

Take a homomorphism on costs. Require a supplied term token to give its image at the transported price, and a supplied type label to give a whole supply of its image at the transported price. [Induction on terms](../formal/FrontierResearch/TraceRelabeling/Uniform.lean) gives this same property for the result. At application the argument costs add. At type application the argument is either a variable, handled by assumption, or a compound type with empty tag. At abstraction extend the homomorphism by the map on the corresponding bags. A singleton charge then becomes exactly the charge needed for the image of the fresh variable. This proof allows copying or deleting a type label because a term cannot use a type operand as a term result.

For empty environments and costs in the input bag monoid this transports each table entry. In a trace it transports both the occurrence demanding [p] and the auxiliary demands at cost zero. Hence if (p,q) is a trace of e,d in w then (f(p),f(q)) is a trace of the **same programs** in v. If two maps into v agree on q, the two singleton demands supplying the mapped q must agree by C117, hence so do the images of p. The [full H corollary](../formal/FrontierResearch/TraceRelabeling/Result.lean) chooses the source injection before all maps and all charged menus in their targets. The Joint and Binary recovery examples also have this property.

### The concrete maps

The [forest](../formal/FrontierResearch/TraceRelabeling/Forest.lean) stores three naturals per token, a primitive name and separate indices for the type and term slots. These slots leave the other index and the name alone. To obtain the [indices](../formal/FrontierResearch/TraceRelabeling/Ranked.lean), use the construction of C117, making the code of a moved pair strictly exceed both its tail and an upper bound for the sizes of all entries in its demand bag. The size of a term demand is its term index. Unmoved pairs have empty demand with their own index as tail. Thus every decomposition is either stationary and empty, or reduces the indices in question. Zero is stationary.

[Rebuild](../formal/FrontierResearch/TraceRelabeling/Fold.lean) recursively along each decreasing index, leaving stationary indices fixed. This gives a map for **every** function on primitive names and **every** replacement of type labels by bags. In particular one can collapse the names of all the leaves (tokens with both indices zero) to one and leave the type labels unchanged.

### A collision in a Church test

Write J = ∀Y.(H(Y)→Y)→Y, with Y the bound variable. At J let Z be the initial token with label bag i, no term demand and result z. Write N(p) at H(T) for a step with outer label bag k, a single handler with label bag u and result x, and outer result y. At the handler demand only the first map, requiring no input and returning p at T. These are [the slots of C118](../formal/FrontierResearch/TraceRelabeling/Step.lean) with the label bags now independent.

Compare the following two tokens for distinct addresses a,b.

* The input at H(J) is N(Z).
* The output at J uses the empty Y bag, returns b, and asks twice for an argument of type H(Y)→Y. One request takes Z at H(Y) and returns a. The other takes N(a) at H(Y) and returns b.

[Before mapping](../formal/FrontierResearch/TraceRelabeling/Two.lean) they have equal cost sets for every C119 menu over every cost monoid. The cost set C of Z is independent of Y. Let F(D) be the cost set of N with D as child price set. As in C119, two reversals at arrows give d+F(C) ⊆ F(D) whenever d+C ⊆ D. If the two requests can be supplied at prices j and l, then j+C ⊆ Y(a) and l+F(Y(a)) ⊆ Y(b). Thus j+l+F(C) ⊆ Y(b). Conversely choose Y(a) = C and Y(b) = F(C), supplying both demands at zero. The two grades also agree for every compatible grading by direct subtraction.

Now take singleton labels k,u,i, with u and i different from k. The latter two may agree. Let a and b be leaves with different names. Collapse all names, keeping the labels. In the target web admit all predicates with the empty tag and just the constantly false predicate with the singleton set {k}. The mapped input fails. Its handler at u passes vacuously, while the answer at k fails. The mapped output passes. The first request alone forces the answer since its Z at i passes vacuously and the two addresses now agree. This contradicts C117 membership transport on the mapped trace. [The contrast](../formal/FrontierResearch/TraceRelabeling/Test.lean) establishes the two different answers without assuming the existence of any split.

The [collision lemma](../formal/FrontierResearch/TraceRelabeling/Collision.lean) allows any extra demands in the result bag. For a split H(S) ≤ ∀Y.((∀X.D)→Y)→Y it suffices that the output with empty outer demand has a request returning the final address after mapping, with single premise guarded by a hidden label. There is no restriction on the source child or on the body D. The labels must meet the stated conditions after mapping. This applies at any step with such a previous request.

### What survives the identification

Change a to the token demanding z once and returning z, where z is a leaf. Keep b a leaf. Every map preserves the singleton demand at the new a, and b is fixed by adding an empty term slot. Applying the target demand projection separates the images. The calculation before mapping now applies after **every** map to any web, including arbitrary replacements of the three label bags. In particular the image bags may be empty.

This only gives agreement of grades and charged tests. It supplies neither a table entry nor an encoder. Can the actual programs use this extra term structure while retaining the initial observation? The original question remains open.
