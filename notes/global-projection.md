# What must survive an observation of the constructor?

15 December 2026 · 17-ARBITRARY · [Route A](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7718619232) · local base 971dcb20624b66ecaa7755f6a8353c5b766ddbc8. Current main at the start was d9cbf2af793bb80f54c89cad70e6e9f5d9c9ac38.

## Proposed route

Use the [open problem](../research/problem.md) and [C100](../research/claims/C100.md). Allow any finite closed T and any term-closed typed constructor C and recursor R. For one fixed positive D the law requires

    R[Y] g (C p) =βη g[T] id (R[Y] g) p

at independent Y,g,p. Specializing the step to D of the first map gives an open decoder. The [projection calculation](global-quantifiers.md#testing-the-step-with-its-actual-first-map) identifies exactly how that specialization can fail even at a finite type supporting the semantic computation with a projected input.

Start with H(X)=∀A.(∀U.(U→X)→(U→A)→P(U)→A)→A, P(U)=∀Z.Z→U. Try to force a projection on any typed encoder using a **fresh observation of the child** that is unavailable at the time an outer handler is supplied. On a free p the decoder has to supply the actual handler to p. The first map accepted by that handler returns an arbitrary T. One can request it at a new type and fresh term arguments inside the handler, beyond the scope of the arguments previously supplied to the encoder. Test whether the part of T through which these new arguments pass must get strictly smaller. If it does, repeat with the same split at the child. A proof needs to account for copying the old handler, quantification under its inputs, type operands mentioning T and both η rules. A bare numerical measure of type size is refuted by [C028](../research/claims/C028.md).

The first falsifiers are the actual Joint and Binary terms, a raw observer inspecting a whole argument, the finite-layer construction at a single iterator, and the use of a different handler at the child. Check whether any putative loss holds on open inputs. Avoid presuming that a carrier has the shape of an iterator. Stop or pivot after five to eight failed tests. The independently claimed one-map problem and the archived counting of trace charges are outside this attempt.

## First countertest

A graph invisible at every legal type argument can travel inside a legal higher-order call. Put I=∀A.A→A and take a fresh variable b:∀A.A. In context z:T form

    p_z[A] s = s[I] (λu:I.z) (λu:I.b[A]) (ΛB.λv:B.id_I).

Here id_I denotes the polymorphic identity **of type I**. This term has type H(T). At result T the typed handler taking X,j,r,p to j(p[I] id_I) returns z itself. Under the unrestricted graph policy, choose bottom for b and let T be the Church type for H. Choose either bottom or the [two-key graph](global-quantifiers.md#passage-and-the-exact-loss-at-the-next-step) for z. Both pass T. Even a handler applying this z to the union of the two codes passes at a total answer predicate and separates them. Its use of an illegal code is a raw observation. The handler returning z already works in the syntax.

The two actual iteration fields of [Joint](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean) and [Binary](../formal/FrontierResearch/SharedIteration/Example.lean) also expose whole inputs to one handler, as checked in the projection calculation. Each actual typed decoder recovers its arbitrary reader. Thus equality at legal algebra observations alone cannot justify replacing a polymorphic argument by its projection inside a legal call.

## A finite test for the actual encoder on every carrier

**Ordinary theorem.** Suppose T is closed and finite. Let E be any closed typed encoder H(T)→T. In a β-normal η-long form of E p, with p free, look at each occurrence

    p[A] (ΛX.λj:X→T.λr:X→A.λq:P(X). M).

The result of this subexpression may itself be eliminated. In M follow each use of **this j** from j v along the entire result path of T. These applications are present in long form. Record the type and term arguments in order. T has at least one type argument, since the final result is a variable bound on this path. Call such an argument early if all its free variables are from outside the displayed handler or are among X,j,r,q. A compound type argument is also a barrier, regardless of variables.

If E admits an open inverse, at some occurrence with A a variable there must be **one use of j whose entire result path avoids both barriers**. At every type slot of this one use a variable bound inside the handler, distinct from X, is required. At each term slot there must be a dependence on a later local variable. These are syntactic conditions on the original encoder. No limitation is placed on the decoder's operands or on its number of uses of the encoding.

In fact there is a stronger condition below on varying all slots together. This concerns late observations at a single request. Different requests cannot divide up the slots.

### Two passing inputs with identical images when the condition fails

Use the [structural model](../formal/FrontierResearch/Diagonal/Code.lean) with unrestricted candidates throughout. Compare closed graphs on **all** raw arguments. This includes graphs that cannot be supplied by typed programs. Equality on these arguments follows from an open equation and the two graph η laws. Abstraction, finite intersections and finite unions of positive token tests give graph operations, as in the [preceding construction](global-quantifiers.md#a-safe-inverse-on-a-whole-finite-church-type).

Choose n≥2 greater than the number of uses of its own j in any one handler. Take n distinct labels Lᵢ, each a closed selector ∀Z.Z→⋯→Z wider than every type operand in the long form and different from O=∀Z.Z. An argument hits i when it contains the private key of Lᵢ. On arbitrary raw assignments a compound operand cannot hit any i. In the definition of the structural tag, a free variable under a proper context reads only a closed subtree. Lᵢ has no such proper subtree. A matching compound would therefore have to equal Lᵢ literally. The private-key entailment lemma rules out gaining that key by closure from another code.

Define z₊ and zᵢ as graphs abstracting all arguments on the result path of T, irrespective of whether the positions denote type or term arguments. In each case return hi if the condition holds and bottom otherwise.

* z₊ fires when some argument hits two distinct indices.
* zᵢ fires in the same situation, and also when **every** argument hits i.

Write jᵢ and j₊ for the constant maps returning these graphs. For an arbitrary handler s let test(s,j) mean that s[O] j bottom bottom contains ground. Choose two additional private keys for an outer guard, again wider than every operand. At p's type argument require both of these keys. Subject to that guard define

    p₁[A] s = hi if test(s,jᵢ) for every i, bottom otherwise
    p₀[A] s = hi if test(s,j₊),             bottom otherwise.

Outside the guard both return bottom. Both inputs pass H(T) since no legal type code supplies the two keys. They differ. At the union of the two guard codes use the raw handler taking j to the union, over i, of the results of j bottom applied at **every** T slot to code(Lᵢ). Ignore all other arguments. Each jᵢ fires at tuple i, while j₊ never fires there. The labels at term slots are raw inputs too.

Suppose the stated syntactic condition fails. Compare p₁ and p₀ at every request by induction from innermost requests, on arbitrary fixed graph environments. Proper nested requests have already been replaced pointwise, so compare the two outer tests with the **same** handler, using p₀ at inner occurrences. If A is compound, the outer guard fails. Otherwise at every j v select one barrier slot. A compound has no hits. Evaluate the barriers on the j₊ side. An early argument there has a fixed value because X,j,r,q are fixed to code(O), j₊, bottom, bottom. For that slot at most one i allows zᵢ to differ from z₊. With no hits the extra condition is impossible, and with multiple hits both graphs fire. The same conclusion holds if the slot is evaluated beneath other binders. Its value does not use them.

Choose i missed by all these exceptions, including the case of no uses. The handler on jᵢ now returns exactly what it returns on j₊. For clarity, at each fully applied j it suffices to compare the two evaluations **on the same arguments first**. All the other arguments agree by induction on strictly smaller subterms, even in the presence of nested calls to j. Under an abstraction take the same arbitrary argument on both sides. The fixed X,r,q and all variables other than the challenged j agree. This proves the comparison including nested requests. In the reverse direction j₊⊆jᵢ for every i, so a positive test on j₊ implies every test on jᵢ. The two outer results coincide. By congruence E p₀=E p₁, contradicting any inverse on these two values.

The guard can be omitted if the conclusion does not require A to be a variable. The extra guard ensures passage of both inputs without requiring an assumption on the shape of T. The argument concerns the structural interpretation of the **long form**, equal to the original encoder by conversion.

### Varying the slots together

Here is a semantic strengthening. In each slot use a separate list of n distinct private keys, with all lists disjoint. Use wide rigid labels as above. Count hits at each slot against the **union** of all the lists, and require a double hit within a slot for z₊, and the ith key of every respective list for the extra condition of zᵢ. The separating handler uses the corresponding list in each slot. Keep the same p₀,p₁ construction.

For every finite n and those lists, one request at a variable answer must work with **one fixed outer assignment**. In the handler with proper nested p calls using p₀, for each i some use of j must admit a tuple hitting just i in every respective slot. Take j=j₊ throughout and vary arguments bound later as needed. To see this, if no such tuple occurs anywhere for one i, the comparison by induction on subterms again gives equality with j₊, using the j₊ evaluation for the common tuple. If that happens at every request and assignment, replace from innermost requests as before. Hence some request has no such missing i. In particular at one use of j arbitrarily many indices must be possible together by taking n large. This does not require a common assignment for different experiments.

Each compound type slot misses every index. The variable X has the fixed code O. Repetition of the **same** variable at two type slots precludes the necessary test. Hitting both keys would trigger z₊. The same applies to two term slots whose values always agree on this side.

## An open inverse to the entire argument list

The syntactic calculation gives a stronger requirement for a **typed** decoder. Write a dot for a mixed list of type and term eliminations. Let Σ denote fresh introductions down the result path of T, so z·Σ ends in an atom for z:T. Use β normalization followed by η shortening to compare neutral spines as in the [normal-form justification](diagonal-argument.md#normal-forms).

**Claim.** For some occurrence p[A] K as above and one occurrence

    j t · τ

in its M there is a well-typed simultaneous substitution on the variables in scope with these properties.

1. A is sent to a fresh answer variable Y. The older context outside K is specialized using only the original p, Y and a fresh handler s for p at Y. None of these specializations can depend on the fresh inputs v:X or Σ.
2. X,j,r,q are retained as variables at their specialized types. Variables introduced **inside** M on the path to this j may be specialized using the displayed context, v and Σ.
3. Under this **one** substitution, t becomes v and τ becomes Σ, componentwise by literal type equality and term βη conversion. In particular the type slots of τ are distinct variables introduced inside M. The term slots have to support independent open variables simultaneously, even with j,r,q held fixed.

Here a simultaneous substitution respects scope. A type expression is inserted for each type variable and a term at its substituted type for each term variable. The substitution acts on the given expression, without iterating on the values inserted.

### Following the surviving application

Weak-head reduce d(E p)[Y] s, inserting the long normal encoder at the start. The head has to become p with first operand Y and a single handler. This follows at the atomic result Y from the open equation. The free p comes only from the inserted encoder. Use leftmost head steps, without reducing under a lambda or inside an argument. Its call and argument are consequently the residual of an original p[A] K with a substitution σ on its surrounding binders. In particular K is still the original abstraction with that substitution. A compound A could not specialize to Y. Before reaching this head the only free parameters were p,Y,s. Kσ is convertible to s by comparison of the neutral spines.

Apply Kσ to independent X,j,r,q. Weak-head reduce its body. At atomic Y the result is headed by s with type operand X and arguments J,R,Q convertible respectively to j,r,q. Apply that unreduced J to fresh v:X and then to Σ. The normal result has head j with first argument v and remaining arguments Σ up to η. None of these external applications can supply a new free j, and no assignment in σ contained it.

Trace that head j back through **β steps only**. Its original occurrence is in M. In the original long form it is already applied to a term t and all the slots τ of T. A β step cannot split this application at the free head j. It can discard the entire occurrence, copy it with its scope, substitute into its arguments, or reduce in those arguments. The result type after τ is a locally bound type variable, which might itself be instantiated. Any further eliminations at the surviving j would still be there at the end, where its number of slots is exact. Thus none occur on this surviving spine. The arguments descend together from t and τ.

For precision track the surviving occurrence with its ordered surrounding context. Initially each local variable stands for itself. Under copies rename the local variables apart. When a surrounding binder is contracted apply that substitution to the current images of all the original variables. Reductions strictly in the tracked arguments are retained as conversions, stable under subsequent substitutions. A copy made by substituting the **whole tracked application** into a body may gain enclosing binders, which act by weakening until contracted. At the end no enclosing binder remains over the head j. Subject reduction gives the indicated types. This gives the simultaneous substitution, even when several copies of an earlier term were made. Distinct fresh type operands cannot originate in one variable, a compound, X, or an older operand. A surviving application cannot have been inside an argument of a neutral p,j,r or q in M. Such an enclosing neutral application would have survived with it.

### Which retraction is obtained

Fix the older substitution and the variables X,j,r,q. Let Δ list the binders strictly inside M over the chosen occurrence. In this context, Δ supplies the list t,τ and conversely the list v,Σ supplies all of Δ by the substitution. Passing from v,Σ through Δ and back recovers v,Σ exactly. No converse is asserted.

Let B be the final variable of j t·τ after the older substitution. Abstract B over Δ, using a universal for each type variable and a function for each term input. This gives a type V in the earlier context. With an additional variable v:X, T is a retract of V. For z:T send z to the abstraction over Δ returning z·τ. For w:V abstract Σ and apply w to the images of Δ given above. The resulting body has the required final type since B specializes to the final variable of Σ. The composite reduces to z·Σ under the abstractions and then to z by both η laws. Earlier term parameters are allowed in this auxiliary retraction.

**Why the direction matters.** The global obstacle would be removed by proving that the relevant interface V can always be made strictly smaller in a well-founded order, while preserving the same obligation on repeated uses. Transporting an open split across a single retraction in the wrong direction would insert exactly the reverse projection of the preceding investigation. In particular one cannot just replace T by V in H. Nor is Δ a priori a single subtree of T. It can include binders from instantiated types as well as from arguments to higher-order terms.

## What the inverse has to preserve before type substitution

The late type variables used as slots of τ are called selected. Regard X as selected as well. Hold the older substitution fixed as above. The input list consists of v:X and the term variables of Σ. Identify the fresh type variables of Σ with the corresponding selected variables. The other type variables of Δ may have quite complicated images under the right inverse ρ, including types mentioning the selected variables. Read the term types in Δ **before** making those replacements.

**Domain test.** Use the structural interpretation, with the same type codes in each comparison. Give the selected variables predicates P. For the older free terms and j,r,q use bottom. For the nonselected type variables use the codes of their images under ρ. At each such code let R range over permitted predicates. Write A(P,x) for simultaneous passage of the input list x and B(P,R,y) for simultaneous passage of the Δ term arguments y. Interpret the term part of ρ as a function G of x. Use a policy unrestricted except at fresh labels too wide and rigid for all the compound operands in the two substitutions, as in [C100](carrier-amplification.md). The selected codes can all be O. Then on closed graph inputs

    A(P,x)   iff   ∃R. B(P,R,G(x)).

In the forward direction one witness works for **every** x. Use the interpretations of the corresponding type images. Typing of ρ gives passage. In reverse use the actual t and τ under the indicated predicates R. Typing gives A on their output. The open right inverse gives x itself on all closed graph assignments, even if some of the x inputs do not pass. Tags of nonselected variables are kept fixed, so choosing R does not change the graphs of the terms. This is why an occurrence created in Δ only by the type substitution cannot substitute for an occurrence at a selected position. Only the specified assignments are needed. No claim is made about arbitrary restricted menus at compound operands.

### Every required sign survives

For each selected variable, each sign of its occurrence in any input type must occur in some Δ term type, measuring signs from the respective domain roots. In particular some Δ term type contains X positively. This refines the free-variable question in [Régnier and Urzyczyn, §5](https://arxiv.org/pdf/cs/0212005#page=13) for this specific tuple substitution.

Here are details of strict dependence. At one fresh rigid label permit only the predicate rejecting exactly equal marked pairs. Give that same predicate to every free variable at O. For the selected variable compare this predicate with the smaller one deleting hi. The marked pairs are distinct from hi. For a specified occurrence of the variable build a closed witness passing only at the larger assignment if positive, only at the smaller if negative.

* At the variable use hi. In an arrow result ignore the argument. At a universal guard at the designated fresh label, returning bottom elsewhere.
* For an occurrence in an arrow domain with witness w, supply the function sending z to pair(z,w) at the end of the result path. Ignore intervening term inputs and guard all intervening type inputs at that label. At every active final candidate the pair passes just when z differs from w, even for the smaller predicate. Thus the function passes exactly when w fails the domain. For the converse one can supply w itself, then the designated label and bottom term arguments.

This proves strict dependence even for repeated variables of both signs. Hold all other inputs at bottom. For a positive occurrence, if every Δ term type lacked positive occurrences then B would be antitone in that predicate for each fixed R. The existential test would be antitone too. The witness contradicts this. For a negative occurrence reverse the inclusion. The case of X in v:X alone already forces a positive occurrence. In particular the first introduction of X into those late domains needs a type operand mentioning X on the way from an earlier type independent of X. The forbidden neutral ancestors above cannot do it.

### A restriction on where the sign can occur

For one change of one selected predicate connect Δ term positions sharing a nonselected type variable whose ρ-image mentions the changing variable. For a sign required by input xᵢ, some component meeting an output term of ρ depending on xᵢ must contain the required sign. Here dependence can conservatively mean a free occurrence. Otherwise start with the passing witness for that input and bottom at the rest. At the failing assignment retain the old canonical R throughout the components depending on that input. By the missing sign all those Δ terms still pass. Use the new canonical R in the other components. There the terms have the same values as on the all-bottom input, which passes at the new assignment. Shared nonselected variables either give exactly the specified connections or have unchanged interpretations. Thus the mixed R is consistent and contradicts the domain test. When there is no such connection one term must supply both the sign and the dependence.

### All signs of one input must coexist

In fact one connected component must carry **all** the signed free variables of a given input type U. Use the following graph on Δ term positions. Join two positions when a nonselected variable occurs positively in one and negatively in the other, and its image under ρ mentions a variable free in U. Count a position as meeting the input when its supplying term in ρ uses the input variable. Some component both meets that input and contains every sign required by U. In the case of no free variables the meeting condition follows just by varying the raw input in the open identity.

Here is the extra argument for nonempty sign sets. At each variable in U use three nested predicates at O, low, middle and high. Make a single closed graph x failing U with all predicates at middle but passing after **any one** of the following changes. Raise a variable occurring positively to high, or lower one occurring negatively to low. Even a variable with both signs can be handled. Hold the other input graphs at bottom.

To construct x, ask for the disjunction of the indicated favorable changes. The predicates can encode finite Boolean formulas because a fresh, nonempty [record](../formal/FrontierResearch/ExactStep/Record.lean) at each atomic site can have a private header and carry a tuple of arbitrary closed graph parameters. Only the external predicates inspect those parameters. Use one additional fresh wide rigid label whose sole predicate also implements such tables, for bound variables. Tag guards at universals use the private key and give bottom elsewhere. Atoms bound by these universals have no literals. At a positive free site the table can require high. At an originally negative site, after reversing signs in arrow domains the local literal is the **complement** of the demand for low, so the table can require middle or high. Both are monotone in the assigned predicate. Constant decisions are also possible at every site. Disjointness and injectivity of the records let one take all these tables together and include bottom throughout.

In detail, compile a disjunction or conjunction of local literals, with the option to instead demand constant truth or falsity as a function of the parameters. Empty gates have their usual values. An arrow S→V supplies a graph mapping z to the graph compiled in V, with z appended as a parameter. Write w for the graph compiled in S with the old parameters. Negate domain literals on descent.

* For disjunction let w test the conjunction of the negated domain literals. Demand in V that z differs from w **or** the result disjunction holds. This passes on every passing z exactly when the desired disjunction holds.
* For conjunction let w test the disjunction of the negated domain literals. Demand in V that z differs from w **and** either z differs from bottom or the result conjunction holds. If w passes, z=w refutes the test. If w fails, bottom is an allowed input and yields precisely the result test.
* For a constant demand ignore z and pass the demand to V. There is always the passing argument bottom.

These instructions change only the tables at the leaves. The graphs themselves just abstract, guard, and build records of parameters, so w is determined independently of the tables. In particular equality with w is never tested by a graph. This proves the required simultaneous separation.

Now suppose every component meeting the input misses some required sign. For each such component take the canonical R from its own favorable change for a missing sign. Its Δ terms still pass at middle with that R by variance. In all other components use the middle witness with the input replaced by bottom. The terms in those components have unchanged values. The choices are consistent for every nonselected variable with varying interpretation and both signs, since all positions containing it lie in one component. A variable with unchanging interpretation uses its common value. For remaining variables, present in just one polarity, choose the total predicate at positive occurrences and the bottom-only predicate at negative occurrences. These are permitted since the codes of the type images avoid the fresh restricted label. This assembles one R witnessing passage of the Δ list at middle, contradicting failure of U there.

This test allows different components to serve different inputs. The proof gives no strict decrease of type complexity.

## Crossing an earlier answer type

There is a separate obstruction at a **term** slot which passes the test for fresh variables. Consider an input h′:W(β)→β to be recovered, where β is one of the fresh type slots. Suppose after the right inverse its proposed recovery has the form

    λw:W(β). g (a w)          with g:S→β, a:W(β)→S.

Require g independent of w. It may depend on h′. Suppose in a single policy with fixed codes two assignments to the predicate at β admit the same closed graph for h′ and all the other parameters. Call the assignments low and high. Suppose S at high is contained in S at low on closed graphs. If some w passes W at high with h′ w outside low, recovery is impossible. Indeed the high test puts a w in S at high. Thus g at low has to send it into low. The raw values are identical at fixed codes. This contradicts the open identity. A sufficient condition for the inclusion when low is contained in high is that β occurs only negatively in S, including no occurrence at all.

The test applies also if the body of the argument to g is written inline. In particular an intermediate type fixed before β can be introduced cannot carry the changing predicate information across this boundary. The hypothesis about the output of h′ is essential, as is independence of g from w. Even with W(β)=β, a g allowed to close over w could simply return h′ w.

### Reader controls and two misleading candidates

Use either actual reader package with F(X)=P(X) for Joint or F(X)=Bool→X for Binary. Write

    K(B) = ∀X.(X→B)→F(X)→B
    L(B) = F(B)→(K(B)→B)→B
    Q(A) = ∀B.(B→A)→(A→B)→L(B)→A
    N    = ∀A.(Q(A)→A)→A
    up(f,g,w)[C] m n l = f (w[C] (g ∘ m) (n ∘ f) l).

Here f:B→A, g:A→B, w:Q(B). Test this **different** constructor E:H(N)→N. At A and u:Q(A)→A send p to p[A] with the following handler at X,j,r,q. Put q′=q for Joint and q′=q[Bool] for Binary. F on maps is pointwise postcomposition.

    u (ΛB.λf:B→A.λg:A→B.λl:L(B).
       f (l (F(g ∘ r) q′)
            (λk:K(B). k[X] (λx:X. (j x)[B] (λw:Q(B). g (u (up(f,g,w))))) q′)))

The fresh type B, fresh x and dependence on the later f,g pass the syntactic barrier test. Yet no typed inverse exists. There is only one use of j and its term slot must recover h′:Q(β)→β. Necessarily A specializes to the earlier Y and B to β. In the preceding test S=Y, and g after substitution is independent of w.

Take the unrestricted policy, using O as the code throughout for free variables. Use bottom for the other free term parameters, low the bottom-only predicate, and high the total predicate. Use for h′ the closed graph

    w ↦ w[O] id id bottom.

It passes both tests by taking the current predicate of β at O in the test of w. At high a constant w returning hi passes Q(β), and h′ w=hi. This proves failure by the preceding argument. The proof is specific to the indicated uses of the earlier type. It imposes no restriction on the inverse.

For comparison, the **actual** reader constructors and their decoders use an earlier answer of the form (β→β→β)→β when recovering a child at β. This answer can vary with β. The reader arguments are bound before choosing β. The decoder instantiates N at this answer before invoking the reader. In the H example p must already have been reached at Y to obtain the fresh j. The actual iteration fields use the original reader input directly. Neither control provides the full law.

## Controls and review

The script [spines.py](../experiments/global-projection/spines.py) uses [the existing explicit System F checker](../experiments/positive_encoding/check.py). Run `python3 -B experiments/global-projection/spines.py` from the project root. At local base 971dcb2 with these new files, Python 3.13.13, no random choices, 20,000 cached contraction limit, all 13 checks passed in 483 contractions. A resource limit would be inconclusive. The script checks types, conversion of the long expansions and the indicated open equations. The two flags concern the slots together and dependence of the argument of j on a late variable, respectively. They are syntactic. The exclusions and the general claims above are ordinary arguments.

* For the Church encoder of H the child is observed at the early algebra. The first flag is false.
* In [C028](../research/claims/C028.md) take the target ∀A.(O→A)→(H(A)→A)→A. The map on H postcomposes the first map with the given function. At stage zero use the leaf, then use the algebra after mapping the previous stage. To decode stage n, fold to a Church tuple with coordinates O through Hⁿ(O). Initialize at an O leaf by retaining it and eliminating it at all the other types. On a branch take the image by H of projection i for coordinate i+1 and eliminate the first such image at O using the handler returning j(q[I] id_I) for coordinate zero. By induction coordinate n gives the open input back. Stages 1, 2 and 3 pass both flags and the open equation with **different** decoders.
* Both actual reader programs pass the recovery and iteration equations on independent open arguments. For the two changed constructors the script checks only typing, expansion and both flags. It found and rejected an incorrect annotation in the first transcription of up. The second composition takes an argument of type B.

Independent readback checked the origin of the head by weak-head steps, the graphical comparison at fixed arguments, the signed component construction, the formulas against both reader programs and the earlier-answer test. These checks are informal. The original problem is **open**. Recovering a whole child argument through a later polymorphic interface remains possible as far as this proof shows. Can an interface meeting the simultaneous open inverse test be made available **after** entering the handler at a variable answer, without already needing the same interface inside it?

## Isolating a single use of the encoder

**Question.** A later binder of type ∀B in the first test may come from a type operand in the encoder itself. Can the decoder just pass a fresh observation to that binder? First isolate the call that supplied the head. Then distinguish all the type constructors of the actual cut from the ones introduced by either program. A positive result on provenance should be tested on a genuinely opaque use of j, including one which already admits the simultaneous substitution. The remaining question is whether the same argument can be repeated on a proper part of the cut.

### One free input on each side

**Ordinary factorization.** Write S(T,Y)=∀X.(X→T)→(X→Y)→P(X)→Y. For any open split at H(T), there is an elimination list Ω for T ending at the fresh atom Y, using only Y, an auxiliary p₀:H(T), a handler s₀:S(T,Y) and one occurrence of a second handler s:S(T,Y), such that for another independent variable p:H(T),

    (E p) · Ω   =βη   p[Y] s.

Here s occurs in just one term argument of Ω, **once in long form**. All other arguments are independent of s and all arguments are independent of p. This is a statement about the actual E. One can also retain just one occurrence of p inside its long form by replacing the others with p₀. The latter change is unnecessary for the displayed equation. The list starts with all slots of T. Further eliminations of the type substituted for its last variable may follow.

Start with d z [Y] s at atomic Y, using an abbreviation z for E p. In weak-head evaluation expand a copy of z only when it is at the head. Ordinary head steps with this abbreviation expand to valid head steps of the original typed expression. There are only finitely many of those by strong normalization. Consecutive unfoldings with no contraction in between cannot persist, since E p is inserted in long form and contains no abbreviation. The final head p has a unique originating expansion event. Just before that event the expression is z applied to an elimination list. Keep that head as E p and replace all **other** copies, including previous expansions, by the reading with p₀. In already reduced code this just renames the free p. All residual head steps are preserved. Merging p₀ into p gives the old expression.

Merging two free variables of the same type cannot create a β redex or an η redex in a normal form. Rename binders away first. Consequently the normal form before merging must already have handler s, and by the choice of event its head is the distinguished p. Normalize and expand the resulting arguments at their types. Give every occurrence of s in the list a separate free name. The same observation about merging shows that exactly one of those names occurs in the short normal form, as the whole handler argument. Keep it and rename all the others to s₀. Separating occurrences of p inside the expansion works by the same argument. These renamings do not identify type variables.

### One term argument contains a contextual retract

Let a:U be the single term argument containing s. For fixed earlier parameters Y,p₀,s₀ the type

    S′(T,Y) = ∀X.(X→T)→P(X)→Y

is a retract of U. Send h:S′(T,Y) to a with s instantiated by the handler ignoring the second map and applying h to the remaining arguments. To decode u:U at X,j,q, insert u in place of a and use the entire list on E applied to

    ΛA.λk:S(T,A). k[X] j (λx:X.b[A]) q.

Here b:O is available from p₀ by applying it at O with the handler returning r(q[I] id_I). The displayed equation gives h[X] j q. This works for the actual U, with whatever type operands the decoder used. Moreover T→Y retracts into S′(T,Y) by sending f to the handler returning f(j(q[I] id_I)) and testing at I with a constant map to the given T input and the constant reader of id_I.

The extra parameters matter. This gives no closed element of O. Also U can contain whole type operands from the decoder, even if it is an instance of a proper domain of T.

For a control avoiding the empty parameter, suppose instead the chosen body is

    G(T) = ∀A.A→S′(T,A)→A.

The same argument on d z [Y] y s isolates one term argument containing s. Use the closed zero ΛA.λb:A.λk:S′(T,A).b for p₀ and a constant at y:Y for s₀. The test input is ΛA.λb:A.λk:S′(T,A). k[X] j q. Hence for this **other** strictly positive body the retract of S′(T,Y) into the one argument needs just Y and y:Y. In particular at any closed inhabited Y the retract is closed.

The empty auxiliary can also be abstracted for **H**, giving S′(T,Y) ≤ O→U with only Y free. In the encoder use b:O to supply p₀ and s₀ by elimination. In the decoder at X,j,q obtain a b from d(j(q[I] id_I)) by the preceding elimination of H(T) into O. Use that b both to open the encoded O→U and to supply every other auxiliary. The identity holds by substitution. This abstracted form does not provide a closed term of U or a closed element of O.

### The first entry of a fresh type into this call

**Ordinary provenance argument.** For every type slot of the surviving j use, the fresh variable at that slot has to enter this particular encoder call through a positive universal of T **off its result path**. X has to enter the decoder's part of the expression through a negative universal of T. This makes no assumption about the shape of either program's type operands. The conclusion concerns the actual surviving use, even if its immediately enclosing binder was introduced by instantiating a private type.

Use two sides, E for the isolated long encoder E p and D for all the long arguments of Ω. In particular previous copies of the encoder now belong to D. The only shared type between the two derivations is the cut T. Mark every arrow and universal in that T with its own position. In the two long typings, mark every constructor in each type operand by the side of the application. Mark all outside assumptions and the result by their own side. Type substitution copies marks. Use the usual equations of explicit typing with marks required to agree, with **no** implicit retyping at equal underlying compound types.

To see that this is possible, derive a long term at a given marked goal by introducing as directed by that goal. At an atom take the marked type of the neutral head, following its spine and checking each term argument at the resulting marked domain. For a type application supply the operand with private marks. If that operand provides further eliminations, continue with exactly those private marks. The final comparison is between atoms, where no mark is needed. Apply this procedure to E p at the marked T, and to a fresh w:T at the head of w·Ω ending in Y. Binder annotations of terms copy the required domain marks. A type used in an operand is syntax in its own right, even if literally equal to an annotation. The procedure gives the original terms on forgetting marks.

At a position of T of positive sign, any introduction with that mark is in E and any elimination in D. At a negative position interchange E and D. Indeed a term argument reverses the direction of traversal and all other steps preserve it. Instantiation can duplicate marks of the private operand but cannot produce more T marks. Private marks give operations of their own side alone. All introductions on the result path of T are the leading introductions of E p. All matching eliminations there are in the initial list Ω. This last assertion uses the isolated head and the fact that w has just that one occurrence.

Contract the head steps with marks retained. Ordinary substitution preserves the marked typings because the eliminated binder and its supplied term or type have matching marked interfaces. No β step creates any abstraction or elimination node. It copies or deletes existing nodes, with their original sides. In particular to transmit a bare fresh variable by substituting it at a type abstraction, the operand on that redex must already be that bare variable. A compound cannot become a bare variable under substitution.

Now follow the [surviving application](#following-the-surviving-application). The first fresh X is supplied when opening K at the p head, to an introduction on the E side. It appears at the head s on the D side. All original occurrences of s are there and already have a complete spine to the atom Y. At least one type contraction must therefore carry X from E to D. Private matching cannot do this. A negative T position is required. More explicitly, along the ancestry of the bare operand of s, whenever a type substitution installed the variable, trace back to the supplying operand. This is a finite chain of prior contractions. The only fresh source is the test opening K. Term substitution alone carries expressions with their original sides.

Next open J with v and the fresh list Σ. Every new type input goes to an introduction on the D side, in the long J originally supplied to s. These introductions remained under a neutral s until this test. The same variable is required on the E side at the surviving j. There are no other sources of it. Tracing back again requires a D to E contraction at a positive T position. All result-path introductions of T were already contracted before reaching p, since the cut was at its entire result path and the head steps do not reduce under abstractions. Thus this positive position is off that path.

One can keep the full chain of bare-variable transmissions, including the intervening private ones. A single shared binder mark may have arbitrarily many dynamic copies. The proof does not give injectivity of the entry positions or put them all in one proper subtree. In particular a result about the **existence** of these signs alone would be much weaker than the existing structural tests in [C100](../research/claims/C100.md) and [C103](../research/claims/C103.md).

### A complete but opaque list

Here is a falsifier of sufficiency of the simultaneous right inverse. Take

    K(A) = ∀X.∀Z.(Z→A)→P(Z)→(X→A)→P(X)→A
    T    = ∀A.K(A)→A
    E p [A] k = p[A] (ΛX.λj r q.
        k[X][X→T] (λu:X→T.r(q[I] id_I)) (ΛB.λb:B.j) r q).

In long form the use of j in the constant reader has the fresh x:X and exactly the fresh slots Σ introduced in its own η expansion. The substitution simply supplies v and Σ unchanged, with B and b set to I and id_I. Even the entire open argument list is therefore available. The root universal of the copy of T introducing the child's fresh type slot in this expansion comes from the private **operand** X→T. Give the universal of this operand its own unique mark, copied to both uses of Z. There is no elimination with that mark in E. The only other use is in the annotation of the ignored u. No operation of D can contract this introduction. Thus the expansion cannot be the surviving application. In particular having another positive off-spine universal in P(Z) does not suffice.

A separate semantic check works without tracking any occurrence. In the unrestricted policy take the raw input p_z of the first countertest with b=bottom and z=hi. It fails H(T). Test at O with the predicate of T and use the handler returning j(q[I] id_I). The output hi fails T on the bottom-only answer and bottom argument. Yet E p_z passes T. At the call to k choose total at the tag I→T. The anonymous map out of that predicate returns bottom. The stored reader of j passes, and the forwarded r and q pass at the interpretation of I. This contradicts the reflection required by any typed decoder. This test uses an open equation evaluated on a graph, with no claim that hi is definable.

### Controls on isolation

In the script take U=H(O) and W=∀A.(U→A)→A, with encoder p ↦ ΛA.λk.k p. At independent z:W, Y and s:S(O,Y), both

    z[Y] (λq:U.q[Y] s)
    z[U] id [Y] s

recover p[Y] s on the encoded input. In the first list the selected term is the second slot. In the second it is the **fourth** slot. The last two eliminations come from the operand U. A further decoder calls z first to construct a pair of these expressions, then projects the first. The selected expansion is the second one reached at the head. Another test supplies two different handlers in one long argument and recovers just the second by the Boolean selector from the encoder. These are tests of the factorization at a nonrecursive source.

The updated `python3 -B experiments/global-projection/spines.py` checks the opaque example, the four isolation controls and the preceding 13 tests. Python 3.13.13 passed 19 checks with 536 cached contractions. The nonexistence proof about the opaque example is separate. The script checks one can recover the boxed map if its type is disclosed. Independent readers checked isolation and the auxiliary parameter, and independently derived the bare-variable argument after finding that a blanket restriction on the universals of compound operands fails. For instance u[I] id_I [B] with u:∀Z.Z→Z needs to open the inserted universal at B.

The problem remains **open**. One application and one occurrence now suffice on the decoder side of the open identity. The gap is how to control the other operations interacting with that occurrence. The next test is whether they can relay later dependent observations using the same shared positions over and over.
