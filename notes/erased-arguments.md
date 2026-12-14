# What can a handler hide from one earlier observation?

14 December 2026 · 17-ARBITRARY · A117 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7700720094) · base 4dcc1415d9ba293cf9d68f2f9d4f26fa3a0292a1

## Route before implementation

[C112](../research/claims/C112.md) needs jumps of unbounded length through an arrow argument. Try to avoid the jumps by passing only an erased view of the immediate predecessor to each component of an application. Start with the simpler body

    G(U) = ∀A.(U→A)→A.

Here the earlier handler must pass T→A and the candidate to inspect is just identity. This is a positive body under the same convention as H. The exact full law would give an open split by the step sending f:X→T, r:X→G(T), p:G(X) to ΛA.λk:T→A.p[A](λx.k(f x)). Substituting identity contracts this to p by both η laws. A putative obstruction still has to work for arbitrary finite closed T.

The intended argument uses a shadow at each coordinate, applied just to the shadow of its argument at that coordinate. The actual value at the coordinate acts on the actual argument there and its previous shadow. Thus an application cannot depend on an arbitrarily early component. This would make the size induction work if shadows at one coordinate were independent of all earlier choices. Try to require that an identity shadow forces the actual function to preserve its argument. If the earlier handler has this shadow, it has to carry every actual T into A, including the particular probe needed for the next step.

### Falsify the identity test first

Suppose we can lift identity with bottom below. Call this value f. Consider

    w = λx.λy.x(f y).

Its shadow is identity by the same η law that the interpretation is required to validate. The actual value ignores the previous shadow attached to y, since f replaces it by bottom. This objection does not require arbitrary incoherent raw functions. It uses a single permitted lift and a pure lambda term. In particular it applies to a free extension of the untyped calculus by constants if that extension permits this lift and both β and η. Test the objection also for simultaneous inspection of both identities, using selectors that act as first at the upper level and second at the lower.

### What would it take to get around this?

An operation which changes only the older parts of supplied arguments may actually send **every** passing member of T on one side to a passing member on the other. Test this at the two plans of C112 that agree on every current private predicate and differ in its assignments strictly below. Try to prove a transfer for all types using η expansion at arrows and universals, erasing lower arguments. At an arrow use the opposite transfer on its domain. At a variable the actual input must be returned exactly. At a universal keep the top of the candidate, choosing a compatible tree below for the opposite choice. If so, replace the test of the earlier identity by a test invariant under this particular change to its action. Does it still separate the two plans? Check how far agreement extends, including a test of G and the original H, and against both recovery and iteration examples.

This is a test of the proposed proof step. A transfer that uses a different operation at each type will need a precise account of its uniformity and whether that operation is permitted. It is not an impossibility result for every different semantics. The question remains open.

## Stronger test at the actual decoder

It should be possible to work inside C112 and keep the original H, without constructing a new model. Fix interval width m, top height n and a finite type T with n > m d(T). Give each level j one Boolean sᵣ at each domain depth r. It is first when j + mr ≥ n and second otherwise. Use one extra variable o:∀Z.Z with bottom value throughout. Define a single open **System F** transformation Eᵣ at type U. Its code does not depend on m,n.

    Eᵣ(X) f       = f
    Eᵣ(∀A.B) f    = ΛA.Eᵣ(B) (f[A])
    Eᵣ(B→C) f     = sᵣ[B→C]
      (λx:B.Eᵣ(C) (f (sᵣ₊₁[B] (Eᵣ₊₁(B) x) (o[B]))))
      f

On **any** interval of levels of span at most m, reinterpret these parameters there, renumbering from zero. If sᵣ selects first then every preceding level in this interval selects first at r+1. Thus by induction Eᵣ is identity there on every valid input. This tests all short intervals separately. An arbitrary full graph cannot just be restricted to an interval by deleting some inputs.

At every height j with j + mr ≥ n and n > m(r+d(U)), show that Eᵣ sends a passing top graph to a passing top graph in the opposite plan with exchanged assignments. A domain argument at level k survives only when k + m(r+1) ≥ n. In this case apply the induction to the opposite child and the complemented address. Otherwise the graph at k is bottom. At a universal the actual type argument is unchanged. The proof must also cover arbitrary substitutions at zero.

Finally, insert E₀ between the two **actual programs** of the hypothetical split. At n≥1 take the C112 probe that passes on the true side. The new middle result should pass on the false side and agree with the old one at all lower coordinates. Apply d at the *same* private tag and the *same* handler with the prescribed component at n−1. The open law would have returned exactly this component. Prove that after insertion it does not. Check the stronger claim that changing **only** this one coordinate of the encoder output already has that consequence. Test the same operation on the genuine packages and on an identity split where the source and target carry sufficient internal structure. Test the possibility of a pure auxiliary argument from the decoder carrying information across many earlier levels.

This route tests the failure of a specific operation on actual encoder outputs. It does not assume that agreement of local interpretations implies global agreement. A proof that the composite fails to notice this operation would give a contradiction, and itself needs either proof or falsification.

### Follow all the observations

Strengthen the planned terminal inequality. At height zero apply a graph to the private tag at every universal and bottom at every arrow on the result path through T. Start with the usual C112 graph yielding the chosen nonempty code there. Recursively fix zᵢ₊₁ as the **actual row** of the proposed encoder applied to the C112 probe. For any replacement x of its top, use d on that row with only that coordinate changed. Apply the result to the private tag and the fixed handler of C112. Regard its response as a lower handler and run it with the first map constantly the top of zᵢ and all other arguments bottom. Take this output as the replacement at i. Continue down to zero. This is a single fixed sequence of observations depending on e,d,T and height. It does not depend on the window width or the value being tested.

At each positive level modify the two private choices of C112. The selected lower predicate accepts just inputs whose remaining observation ends at bottom. The top predicate accepts just responses whose run on the displayed arguments does so. Allow bottom explicitly in both, then prove that this exception is redundant. The previous induction should put every passing graph on the false side into the lower predicate, including bottom. On the true side, the prescribed constant first map now passes, so each passing handler yields a permitted response on this particular experiment. On the false side the original handler itself passes since every first map applied to bottom lands in the lower predicate. Check all induction premises, especially the lower part of the input actually supplied to d.

The exchange proof needs only that swapping every address exchanges the two private choices and that the two child plans are fixed. The new menus may depend on the actual decoder but do not enter its raw action. If this works, the exact experiment returns the original code on untouched data and bottom after insertion. It uses all intermediate applications, even when a tested graph differs from the required handler.

## Result

The stronger test works. [C113](../research/claims/C113.md) is a necessary condition on **all closed carriers**, using the original H. It compares two final results of exactly the same observation, after changing just the top coordinate seen by the actual decoder. It does not prove that the split is impossible.

### An operation and its local tests

Take H(T) = ∀A.(∀X.(X→T)→(X→A)→P(X)→A)→A. The full H law in [C100](../research/claims/C100.md) implies H(T) ≤ T on a free variable with its specified decoder. Use closed typed programs e:H(T)→T and d:T→H(T) throughout. All graphs and plans are those of [C112](swapped-models.md). A row has one graph per natural number. At i it receives arguments in the order i,i−1,…,0. In the statements below, earlier means smaller.

For a finite type T write d(T) for the maximum number of arrow domains entered on a path. The symbol d without a type argument denotes the decoder. Fix a height N ≥ 1. For each width m ≥ 0 use the [open System F term](../formal/FrontierResearch/ErasedArguments/Term.lean) E₀(T) above. The context has one variable of type ∀Z.Z and d(T)+1 of Boolean type. The code is independent of N,m,e,d. At any coordinate the Booleans are actual System F selectors. Their assignments can differ between coordinates. The first variable is supplied by the semantic bottom row. There is no assumption that the parameters as a whole come from closed System F terms.

Consider a separate interpretation of the very same code on an interval starting at height o. The Boolean at local index i and depth r uses the test N ≤ o+i+mr. For every valid row in this interpretation the result agrees with its input on coordinates 0,…,m. At an arrow, a first selection at i implies a first selection one domain deeper at every j ≤ i when i ≤ m. No input coordinate used there is erased. The [induction](../formal/FrontierResearch/ErasedArguments/Intervals.lean) uses the two η rules of the row interpretation. This gives all intervals of span at most m, with arbitrary starting point o. It does not identify a graph in a smaller interpretation with a graph of different arity in the larger one.

In the full interpretation o=0. The output agrees with its input strictly below N, since every first arrow on the result path there selects its second branch. We observe no coordinates above N. The new operation preserves membership within any single plan by typing. It also [transfers](../formal/FrontierResearch/ErasedArguments/Change.lean) top membership between opposite plans when N > m d(T). This second assertion uses the direction on arrow domains and the exchange of every bit in a projected assignment. It applies to any pair of plans at each height with the stated child and private-choice equalities. The complete induction uses N > m(r+d(U)) at subtype U, at levels i with i+mr ≥ N. These levels are positive, so the two private choices can be interchanged. When entering a domain at j with j+m(r+1) < N the term supplies bottom. At every other j the induction applies on the exchanged side. Neither a positive variance restriction on the domains nor a restriction on instantiation is needed.

### The experiment, independently of any plans

Use the following [fixed data](../formal/FrontierResearch/ErasedArguments/Experiment.lean).

* z₀ is the C112 starting graph at T. It ignores term arguments and responds to private tags along the result path, giving the nonempty code 1.
* kᵢ[X] j r p returns the top of j on the bottom row at height i. Put just this graph at coordinate i of a row, with bottom everywhere else.
* At height i+1 let hᵢ₊₁ be bottom except at the top. There it returns its supplied handler's component i at the private tag and bottom at zero. Write yᵢ₊₁ for the entire row e hᵢ₊₁ and zᵢ₊₁ for its top. These are the actual C112 values.
* To test a replacement x at i+1, apply d to yᵢ₊₁ with just the top replaced by x. Apply the result at the private tag to the row carrying kᵢ. Read the top response q as a graph at i. Run q with the zero tag, a first map at i constantly zᵢ with all earlier components bottom, and two bottom rows. Test the resulting graph at i as the new replacement. At zero, apply the replacement at the private tag at every universal and to bottom at every arrow on the result path of T. Call this final graph Fᵢ₊₁(x), and the terminal test F₀.

There is no choice of new arguments in response to an altered intermediate value. Each next replacement is the preceding output. Only the initial y at height N undergoes E₀. The experiment uses the same terms and arguments for every m.

The split gives Fᵢ(zᵢ) = code 1 at every height. Indeed d(e hᵢ₊₁) = hᵢ₊₁ by open conversion, including at raw inputs. The returned graph is exactly kᵢ. Running it gives zᵢ, so the induction reaches z₀.

### Why the altered result is bottom

This half uses **only typing**. Construct the two plans recursively with the original true and false leaves. At height i+1, the private choice on side b imposes these tests.

1. At child b, require Fᵢ(x) = bottom. At the other child allow everything. All deeper projections are total.
2. At the current root, take the proposed response q. Run it on the fixed tuple in the experiment, obtaining x. Require Fᵢ(x) = bottom.

The [predicates](../formal/FrontierResearch/ErasedArguments/Menus.lean) also accept bottom explicitly. Each depends only on previously specified raw operations. The answer of the experiment was defined without them. Complementing every bit of every address interchanges the choices. Each side has the same two child plans.

First prove that on the false side every closed passing top graph x at T gives Fᵢ(x) = bottom. At zero this follows at the result variable. In particular Fᵢ(bottom) = bottom. For the successor case every earlier coordinate of the unchanged y passes the required lower test, since e received bottom on that prefix. Hence the decoder may take the row with the indicated replacement. Its fixed handler is admitted. Indeed every first map j sends bottom into T, which suffices at the false child by induction. At the true child there is no condition. The current handler component is bottom. The response must pass the new top predicate. A bottom response also gives bottom after the remaining test by the induction hypothesis. This proves the claim.

Next, on the true side zᵢ passes at T. Use z₀ at the leaf. At i+1 show the probe passes at H(T). A handler supplied at the private choice passes at the true child. Use the prescribed constant first map with zᵢ there, justified by induction. Its result passes the child predicate, giving exactly the required top test of the response. The explicit bottom exception is harmless by the false-side result. At zero the probe gives bottom. Apply e by typing.

Now let N > m d(T). Apply the transfer theorem to y at N from true to false. Its altered top must give bottom by the first induction. The [comparison with the actual decoded row](../formal/FrontierResearch/ErasedArguments/Intervene.lean) uses agreement below N and dependence of each result on its prefix. Thus it works with E₀(T) applied to the entire y. In the original full-law setting take e = C and the specific decoder built from R in C100.

### Test with recovery and iteration

[Joint](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean) and [Binary](../formal/FrontierResearch/SharedIteration/Example.lean) both have genuine open recovery on the same constructor as their iterator. Give each constructor an input that reads coordinate zero **directly**. At height N its answer at argument z is constantly z₀ through two more applications. For the quantified reader ignore the tag. Give the actual decoder first the private tag row at zero as argument and then the bottom row. Evaluate at the zero result tag and bottom last argument, also using the zero reader tag in Joint.

Unchanged, the answers are code 1 and bottom by open recovery. After the insertion they agree whenever N > 5m. The [field calculation](../formal/FrontierResearch/ErasedArguments/Fields.lean) follows the argument into the reader, at domain depth five, where its coordinate zero has been suppressed. [The actual decoder](../formal/FrontierResearch/ErasedArguments/Decoder.lean) can no longer use that difference. The [control](../formal/FrontierResearch/ErasedArguments/Controls.lean) does not specify the common value. It does not test the iterator or reproduce a sequence of adjacent observations. Thus even a true retraction can lose a remote observation under exactly this insertion.

### Remaining question

Can a fixed pair of typed programs satisfying the open law lose the **entire prescribed sequence** for every m and all heights above m d(T)? The external probe at each positive height only requests the immediately preceding component. But a decoder argument generated much earlier may still be used in a later request. A proof that these particular arguments cannot mediate an arbitrary distance would settle the obstruction for H. The existence of an unbounded jump in some other observation, or an identity on each separate interval, does not give that proof.
