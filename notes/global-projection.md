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
