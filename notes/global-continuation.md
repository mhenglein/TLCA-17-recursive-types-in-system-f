# Which step occurrences reproduce the recursor?

15 December 2026 · 17-ARBITRARY · [scope on #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7719726472) · local base 72254982a5082ed0f099abb068a7078c520e104e. Main checked at 3db4f6d.

## Plan

[Isolating one application](global-projection.md#isolating-a-single-use-of-the-encoder) addresses the decoder. The opaque example also shows how a whole open list of apparent arguments can fail to communicate anything. The gap in the positive direction is still the [projection](global-quantifiers.md#testing-the-step-with-its-actual-first-map) on arbitrary inputs. Pivot to the actual recursive continuation. Keep the same finite representation and the full law, with no conditions on how the constructor observes the payload.

Try to follow a **single occurrence** of the step back from every finite sequence of recursive calls. If a recurrent occurrence uses a fixed type, feed the constructor output straight back into that occurrence. More generally try to specialize the problem to one recurring type expression and force a reconstruction of the input to the recursive function at that expression. A universal proof must also handle a single variable as the expression. Test against actual recovery and iteration, η expansion of partial spines, site duplication, instantiation inside further types and substitution merging several free variables.

## Specializing the whole law to one pattern

**Ordinary result.** Let D be any fixed System F body with no other free variables and T any closed finite type. For the running examples P(X)=∀Z.Z→X and H(X)=∀A.(∀U.(U→X)→(U→A)→P(U)→A)→A. Write I=∀Z.Z→Z and id_I for the polymorphic identity of type I. Assume closed typed C:D(T)→T and

    G(Y) = ∀X.(X→T)→(X→Y)→D(X)→Y
    R    : ∀Y.G(Y)→T→Y
    R[Y] g (C p) =βη g[T] id (R[Y] g) p.

Use [the open equation](../research/problem.md), at independent Y,g,p. Write F(g) for the β-normal η-long form of R[Y] g. For each occurrence i of g in F record the actual first type operand Vᵢ. It can have local free type variables.

There is one such pattern U, viewed modulo renaming its free variables ξ, and a tuple of closed types B with U(B)=T. All its free variables are local to F. In particular Y is absent. Put

    Gᵤ(Y) = ∀ξ.(U(ξ)→T)→(U(ξ)→Y)→D(U(ξ))→Y.

The tuple quantifies the distinct variables once each in a fixed order. Repeated occurrences use the same argument. With arbitrary independent g₀:G(Y) there is a typed expression L(h):T→Y using h:Gᵤ(Y) and g₀ satisfying

    L(h) (C p) =βη h[B] id L(h) p.                         (1)

Here L(h) is obtained directly from F by changing just step heads and type arguments. The **same** C works. At D=P or H the auxiliary g₀ may be supplied by a closed polymorphic term. For P(X)=∀Z.Z→X return the recursive map on p[I] id_I. For H(X) first get X by running the payload at X with the handler returning the first map on q[I] id_I, then apply the recursive map.

In fact U must have at least one free variable. Thus if U is compound, each B entry is a proper closed subtree of T. If U is a variable, Gᵤ is the original step type. The result concerns the type argument of a **recurrent use of the free step**. [C031](../research/claims/C031.md) also asks about other type applications in both terms.

### Proof by keeping the independent step heads

Give each g occurrence its own name gᵢ:G(Y) in F, writing F* for the resulting expression. Form the long normal form of F* (C p). Identifying all the names gives the long normal form of F(g) (C p). Identification preserves β normality, atomic heads and the shape of long arguments. Hence for a particular index a and function φ on the finite set of sites the result must be the long form of

    gₐ[T] id (F* with each gᵢ renamed to g_{φ(i)}) p.       (2)

This also proves there is at least one site. The long form of the identity and of p needs no g. Copying of a single gᵢ is allowed. The distinction of names works even if the original R passed a partial application of g, since F was expanded first. The [normal form principles](diagonal-argument.md#normal-forms) used here keep both type and term conversion.

The type T is an instance of Vₐ. Each Vᵢ is an instance of V_{φ(i)}. For this assertion trace through β reduction before any shortening. All original marked occurrences are fully applied through the final result Y. It stays an atom. That application cannot be split, extended at Y or turned into a redex at gᵢ. A surviving first type operand undergoes just capture-avoiding substitutions and renaming. Even when the enclosing occurrence is copied the statement holds separately for each residual. Expanding arguments to long form after β normalization introduces no new free head from the list and preserves each such spine. Thus the instances asserted are actual type instances, with Y fixed. For the copy in (2) compare in corresponding bound contexts, renaming variables apart.

The sequence a,φ(a),φ²(a),… eventually runs around one cycle. The types along the cycle are the same up to renaming free variables. Indeed instantiation never decreases the number of arrow and universal nodes. Equality around the cycle forces each image of an occurring variable to be a variable. Identifying two free variables would then strictly decrease the number of distinct variables, also impossible around a cycle. Take U from this cycle. Composing the substitutions back to the head makes T an instance, so U contains no Y. An instantiation of a free variable cannot be captured by binders of U. Thus each argument of the instance T is itself closed.

Let M consist of every site whose sequence of images reaches this cycle. Membership is unchanged on applying φ. Each Vᵢ for i in M is an instance U(Bᵢ). The tuple is uniquely determined by reading the subexpressions at the occurrences of the variables of U. Use the same ordering of variables throughout. If the cycle permutes free variables this convention still gives the right tuple in every local context.

At those sites replace gᵢ[Vᵢ] by h[Bᵢ]. Elsewhere replace gᵢ by g₀. This gives L. The replacement is well typed. It commutes with the normalization in (2). To spell this out, treat a free marked head with its first type argument as an inert constant of the remaining arrow type. All substitutions act on the type operand, and reading off the tuple for U after a substitution is the same as substituting in the tuple. The replacement of this constant by a new neutral head at that same type neither blocks nor generates a β redex, and β steps within arguments are preserved. At the end expand the remaining arguments to their long forms. The new inert constants have precisely the old remaining types, so expansion also commutes. In the recursive copy the marked site at position i is in M exactly when i is. Its actual type operand there is Vᵢ. At the outer head the tuple is B. This is (1).

### A first contradiction and a nontrivial restriction on the tuple

With no holes U=T. Take a fresh f:Y→Y and h j r q = f(r(C q)). Equation (1) gives m =βη f m at the open term m=L(h)(C p). Its finite normal form would have to start with arbitrarily many f, impossible. More generally it is impossible to give a well-typed filler

    b : ∀ξ.(U(ξ)→T)→D(U(ξ))→U(ξ)

with b[B] id p =βη C p. Extra parameters are allowed. Use h[ξ] j r q = f(r(b[ξ] j q)). It suffices even to hit successive constructor outputs on a sequence of inputs, with the same b throughout. No uniform assertion that such fillers exist is justified. At U=X, even a variable-free p of type P(T) need not be available.

There is a further restriction. A hole of the recurrent pattern must be filled by a type **outside** the following grammar.

    Sₙ = ∀A.A→⋯→A with n inputs, n ≥ 0
    B  ::= Sₙ | B→B.

This says nothing against the single hole U=X filled by a complicated T. It also places no restriction on detached closed components elsewhere in T. No safety assumption on negative binders of T is used.

Here is the more general argument. Use [structural tags](arbitrary-carrier.md#interpretation-and-assumptions) and a policy admitting all type substitutions, with an unrestricted answer label c. Suppose at the tags of the B entries only their **actual interpretations** are permitted, up to equality of predicates. Then every admitted interpretation of U at this tuple is J(T), by substitution. For the grammar take the finite list of the trees of the B entries and all their closed children. [SelectorArrows.original and repair](../formal/FrontierResearch/SelectorArrows/Law.lean) give exactly the interpretation and admission assumptions. The list is nested since a selector has no closed proper subtree and the children of each arrow are included. At any outside label all predicates are allowed. This uses the unguarded policy of [C051](../research/claims/C051.md). The guarded carrier theorem there has additional hypotheses that are unnecessary here.

Put w=C bottom, which passes J(T) by typing. Give h the graph returning bottom unless each type argument shows the private key for its B entry. On a hit return a nonempty injective record of j,r,q as in the [single answer test](arbitrary-carrier.md#the-single-answer). Use at c the answer predicate rejecting exactly the records e with q=bottom and r w=e. These graphs are defined without reference to the interpretation of T. In particular w is a raw value independent of the policy. Guards, recording and abstraction are supported by finite positive evidence for each token. The possibly negative comparison is made only in the predicate.

At a legal hit the domain of r is exactly J(T). For a passing r the value r w therefore passes the answer predicate. This prevents rejection of the record h returns. So h passes its step type. But (1) at bottom returns a record rejected by that same predicate, with r=L(h). This contradicts typing. One can take g₀=bottom. In fact the argument works under the weaker condition that every allowed interpretation of U at the tuple contains w.

The key test in this paragraph does not require j. The restriction holds also for iteration, deleting j and the identity argument throughout. There is no contradiction with Joint and Binary since they pass the **whole** reader carrier at a variable step site. The controls below test this boundary.

## Retaining the entire scope of each site

There is more information than the type pattern. In particular a candidate filler might use other local arguments from around an occurrence of g. We can represent their change by actual System F terms, even when arguments inserted by normalization themselves use the marked steps.

Let Δᵢ list, in order, the local type and term binders over occurrence i in F. Include the carrier input binder. Work with Y free throughout. Write ∏Δ.V for iterated universals and arrows abstracting those binders. A use of the tuple in a term means successive type and term applications. Set

    Aᵢ = ∏Δᵢ. (Vᵢ→T)→(Vᵢ→Y)→D(Vᵢ)→Y.

Take a vector of fresh variables kᵢ:Aᵢ. Write F⁺(k) for F with g[Vᵢ] replaced by kᵢ·Δᵢ at each occurrence. This just uses **all** the names then in scope. Every kᵢ has the same last three arguments as the former head. The new expression has type T→Y. It specializes back to F by ignoring unused arguments and applying the original g at Vᵢ.

**Scope equation.** There are well-typed tuples ρ and ρᵢ of terms and types such that, for independent k,p,

    F⁺(k) (C p) =βη kₐ·ρ id (F⁺(Ψ(k,p))) p                 (3)
    Ψᵢ(k,p)     = abstract Δᵢ. k_{φ(i)}·ρᵢ.

The tuple ρ supplies Δₐ and is in context Y,k,p. The tuple ρᵢ supplies Δ_{φ(i)} and may additionally use Δᵢ. The image of Vₐ is T, and that of V_{φ(i)} in ρᵢ is Vᵢ. Neither the tuples nor Ψ are asserted independent of the entire k or of p. In particular Ψ need not be a permutation.

To prove this, normalize F⁺(k) (C p) and take the long form. Erase at each saturated head kᵢ its context arguments, restoring gᵢ instantiated at Vᵢ under their type substitution. The remaining three arguments are retained, with the same erasure performed inside them. Erasure at the long form gives the long form (2). One way to see this is to substitute the context abstractions returning gᵢ[Vᵢ], contract just these heads and their context arguments, and compare the resulting long form. This conversion can also be made in the original term before normalization. A long expansion at a compound term argument of Δ does not affect its erasure.

Consequently the new normal form has the visible step heads at precisely the positions of (2). Further k heads inside the extra context arguments are possible. Take those arguments **entire**, with their hidden occurrences, for ρ at the root and for ρᵢ at each corresponding site i of the recursive copy. The surrounding introductions at that site give just the binders Δᵢ up to renaming. The final three argument types identify the instance, also read directly from the erased type operand. Substituting Ψ in F⁺ reconstructs that recursive copy, including all the hidden occurrences. In the identity and the final p no visible step head is possible and therefore no hidden one either. This proves (3).


### A strictly decreasing number for actual attempts to continue

Fix arbitrary extra context and a fresh f:Y→Y. For every site allow a term bᵢ in context Δᵢ,j:Vᵢ→T,r:Vᵢ→Y,q:D(Vᵢ), returning Vᵢ. These can depend on the extra context and even on f. If necessary add fresh variables at the abstracted types as initial choices. Set

    kᵢ = abstract Δᵢ,j,r,q. f (r bᵢ).

In Ψᵢ(k,p), the last three arguments pass through unchanged. Thus this tuple of steps has the same form, with new fillers obtained from b_{φ(i)} by ρᵢ at the current k,p. Write b′ for that tuple, k′ for its steps. The outer head in (3) uses bₐ with ρ, id, F⁺(k′) and p as inputs. Call this result t:T.

Suppose at the current p one has t =βη C p′ for **some** p′. Then (3) gives

    F⁺(k) (C p) =βη f (F⁺(k′) (C p′)).

So the number of consecutive leading applications of this free f in the long normal form decreases by exactly one on moving from (b,p) to (b′,p′). It follows that **no infinite sequence** of successful reconstructions exists, even with changing open payloads, with choices using the whole local scope and the live recursive argument. This argument concerns pure typed terms. It gives neither a uniform finite bound independent of b,p nor a statement about raw graph fillers. Arbitrary terms can use fresh parameters with weakening into a common context as long as f stays free and the starting data are fixed.

This suggests a direct test for a proposed contradiction. Try to produce input and filler families closed under the update and always returning constructor outputs. One does not have to reconstruct the constructor at all type instances, choose one filler outside all local scopes, or preserve the same syntactic filler after each round. It is the existence of one infinite run that would contradict the full law. Dropping the first map also drops j from every available scope of the step itself, so a uniform argument ignoring it must be checked against actual iterators.


## A test on the actual environments at arbitrarily late calls

In (3) the first entry of ρ and of **every** ρᵢ is convertible to C p. Indeed the outer carrier input n:T was passed to every site before substitution. Throughout the normalization of F⁺(k) (C p) every surviving site carries the same C p there, up to conversion. Expanding to a long form preserves this. The gap in the reconstruction test is particularly sharp. A constructor output is already available, but at T. The argument that must be supplied to the recursive function is at Vᵢ. The first map goes in the opposite direction.

For a probe keeping the whole environment, return to the [structural interpretation](arbitrary-carrier.md#interpretation-and-assumptions), with all type substitutions admitted and an unrestricted answer label c for Y. Fix a closed graph p passing D(T) and put w=C p. Take kᵢ to be an injective nonempty record of the site i, the entire mixed tuple Δᵢ (including the actual type codes), and j,r,q. The record has no tests on these fields. It is constructed by iterated [pairing](exact-step.md#proof) with distinct headers. Independently of any answer predicate let

    k⁰ = k          kⁿ⁺¹ = Ψ(kⁿ,p)
    rₙ = F⁺(kⁿ)     eₙ = rₙ w.

All expressions are interpreted as raw operations at the fixed codes. By (3), eₙ is a record with site i=φⁿ(a), an actual tuple δⁿ, and final entries id, rₙ₊₁, p. Indeed each Ψ merely changes the site and the context arguments. At the outer head ρ supplies Δₐ, then one follows the accumulated context transformations until reaching an original k. This defines δⁿ with no choices of candidate. Its first entry is always w. The type image of Vᵢ there is T.

**Necessary condition.** For every l there is an n≥l at whose recorded site the following simultaneous test succeeds. Give Y the predicate excluding the records eₘ for m≥l, at c. Assign permitted candidates at the recorded type codes of δⁿ. All term entries of δⁿ must pass their respective Δᵢ types. For the interpretation Q of Vᵢ with this assignment, on closed graphs,

* Q is contained in the interpretation of T.
* p passes D with parameter Q.
* w is outside Q.

In particular one fixed site on the cycle works for arbitrarily large lower bounds l, though assignments can vary. This refines the [exact step test](exact-step.md) by requiring a witness on the recorded local environment. Merely finding a proper subpredicate at T does not meet this test.

The answer predicate contains bottom. If every kᵢ passed at this answer, all kᵐ would pass by typing Ψ, since p passes and D(T) is closed. Then eₗ would pass by typing F⁺, impossible. A failed test at a kᵢ must yield one excluded record. Injectivity recovers the site, the tuple and the three actual arguments, all passing at the tests preceding the failure. The identity gives containment and the last argument gives passage of p. The recursive map takes Q into the answer predicate. Since rₙ₊₁ w=eₙ₊₁ is excluded, w cannot be in Q. No eventual stationarity of the values or of the answer predicates was assumed.

### What follows just from the recorded tuple

Containment and passage of p even hold at **any** permitted assignment to the recorded variables and Y making that tuple pass, at the same raw codes. Here keep the policy fixed. The assertion does not include omission for these other assignments.

In the original F⁺ take the first and last term arguments j and q at site i, after the recorded binders. Interpret them with Δᵢ supplied by δⁿ and all their own k occurrences set to bottom. They still give id and p. To see why, first work syntactically with free k and p and unroll (3) a fixed n times in the step arguments. At the head one arrives at kᵢ with the tuple in question and arguments convertible to id, rₙ₊₁ and p. This is a syntactic statement at free k, before interpreting the recording functions. No Ψ changes the three final arguments. In the long body F⁺ the selected original kᵢ already had its complete spine. A head computation exposes these arguments with the same substitution on its binders as in the recorded tuple. One may use unreduced context arguments here. More explicitly let bᵢ(Δᵢ,k) be either of those two original arguments. Comparison at the corresponding visible heads in the proof of (3) gives

    b_{φ(i)}(ρᵢ(k,p,Δᵢ), k) =βη bᵢ(Δᵢ, Ψ(k,p)).

Each context variable was itself recorded as an argument to that same head. Applying this identity successively reduces b_{φⁿ(a)}(δⁿ,k) to bₐ(ρ(kⁿ,p),kⁿ). The latter is the outer id or p. The formulas for that tuple are well defined up to conversion.

Separate the occurrences of free k inside the original j,q expressions from those in the terms inserted for their binders. In each of the two equations merging the names has a short normal form containing **no** k. By the same free-variable argument used for [isolating one call](global-projection.md#one-free-input-on-each-side), the equations persist with independent names. Thus bottom may be used just in the original j,q expressions, while leaving the recorded tuple unchanged. Typing those expressions now applies at any indicated assignment because bottom passes every step type. The identity and payload give the first two conclusions. The recursive argument does contain surviving k, so this reasoning does not apply to it.


### Arbitrary prefixes and branching

The sequence can start after **any prescribed finite history** of passing payloads. For a history σ write k_σ for the result of the updates starting with k, so k_{σp}=Ψ(k_σ,p). Fix a prefix π of passing payloads. Let S be any set of closed graphs containing some p₀ for which C p₀ passes T. Use the predicate excluding all

    F⁺(k_{πσ}) (C p)     for σ a finite list from S and p in S.

The prefix itself is the case σ empty. This set consists of nonempty records. If all initial steps passed, k_π would pass, contradicting the excluded value for p₀ at the empty continuation. Thus one actual record must witness failure at the original site with its entire context. This site's interpretation Q of Vᵢ lies inside the carrier and its p passes D(Q). The recorded recursive argument is F⁺(k_{πσp}). On C z for **every** z in S its result is again excluded. Hence Q misses every one of those constructor outputs. No typing of the extra history σ is required. One can also allow an arbitrary nonempty set of next payloads at each node, requiring passage at just one constructor output at the root, with omission of all constructor outputs allowed at the next node.

The proof of the two equations for the original site expressions uses independent p at each update. It still works for these histories. The recorded carrier-input coordinate stays at the **first** constructor output from the entire history, including π. The current p can be independent of that earlier input. This distinction is essential when using local variables in an attempt to recover the next output.

## Computations and boundaries

The script [continuation.py](../experiments/global-projection/continuation.py) checks the analogue of (3) for **iteration**, where each visible step has just the recursive and payload arguments. It builds the local types from the expanded iterator, records all local binders, extracts the actual updates at the visible heads and compares the recursive argument by simultaneous substitution. It checks that the carrier input is present at the root and at every update. The inner occurrences in extra arguments are skipped when counting visible heads. Matching uses independent open p,k,Y. The controls include both original reader programs from [the projection checks](global-projection.md#controls-and-review).

Here are the three additional controls, with K(A)=∀X.(X→A)→P(X)→A. Each has an ordinary iterator with no first map.

* At T=∀A.K(A)→K(A)→A take C p [A] b c = b[T] (λt:T.t[A] c b) p. The iterator supplies g twice. The head comes from site 0 and φ exchanges sites 0 and 1.
* At T=∀A.K(A)→((I→A)→P(I)→A)→A use C p [A] b c = b[T] (λt:T.t[A] b (b[I])) p. Supply g and g[I]. Both recursive sites come from site 0, and one changes from a variable to the compound I. This falsifies any general permutation assumption.
* Put V(Z)=I→Z and M=∀A.(∀Z.(V(Z)→A)→P(V(Z))→A)→A. At T=V(M) take C p i [A] b = b[M] (λt:T.(t i)[A] b) p. The iterator evaluates at id_I and supplies ΛZ.g[V(Z)]. There is one repeated **proper** pattern U=V with B=M. This rules out an argument which would exclude all compound patterns in the absence of a first map. M lies outside the selector grammar.

For these three controls take a filler selecting q[I] id_I, independent of the extra context. Beginning at an open p, replace each input by the constant reader of its constructor output. On applying the resulting iterator to the constructor the number of leading f's goes from one to six over the tested inputs. Each successive expression converts to f applied to the preceding expression. Arbitrarily long finite runs of this form cause no contradiction.

At base 7225498 plus these files under Python 3.13.13, `python3 -B experiments/global-projection/continuation.py` passed 14 checks with 4,351 cached contractions. The reused checker has a limit of 20,000, after which the result would be unknown. No randomness. Independent mathematical readback checked the occurrence argument, the template specialization, the context update, the erasure of extra arguments and the branching extension. These are ordinary results, without a formal replay.

**Open.** A solution must supply an identity first map, the payload and a live recursive function while still passing the test at a proper subpredicate. The restriction on recurrent patterns leaves the single variable and more general components outside the selector grammar. The decisive question is whether the environments at a recurrent site can always meet the omission test after every prefix while supporting the same identity at all fresh observations of T.

## The local arguments recognize two whole predicates

Here is an independent use of the same equations. The recorded environments give **exact definitions**, at the original local types before substituting for their variables. This time use a passing initial vector of steps. No rejection predicate is needed.

Let D be positive. Fix a policy admitting all substitutions, an allowed choice for Y and an initial passing vector k at the corresponding raw label. Fix a finite prefix of passing payloads, possibly empty. Give the next call an arbitrary closed graph p, with no assumption of passage. Use the tuple construction above at the site i reached after this prefix, whether or not the steps record their arguments. More explicitly start with the root tuple ρ at the updated steps and current p. For each prior update in reverse order use ρᵢ at the then current site, changing that site to its image under φ. This gives the tuple δ(p) in the original scope Δᵢ. It is a term operation of p with the other parameters fixed. Its type entries are independent of p.

For an assignment P of permitted candidates to those local type entries let B(P,p) be simultaneous passage of the **term** entries at their original Δᵢ types. Write V(P) for the interpretation of Vᵢ in this assignment. The following equivalences hold on closed graphs.

    p passes D(T)     iff   ∃P. B(P,p)
    z passes T        iff   ∃P. B(P,bottom) and z passes V(P).

More precisely, whenever B(P,p) holds, V(P) is contained in J(T) and p passes D with parameter V(P). If p passes D(T), the family of such V(P) has a greatest member, **J(T) itself**.

For necessity of the two consequences use the local expressions for j and q with their step names set to bottom. Their equations hold before any assumption on p. Positivity gives passage at D(T) from passage at D(V(P)). In the other direction the syntactic type entries in δ have canonical interpretations, permitted by the substitution hypothesis. All the tuple terms typecheck for passing inputs by the construction of (3), so these interpretations witness B. The instance of Vᵢ is literally T. Taking p=bottom now yields the second formula. The second formula uses the first map and makes no use of positivity. It is unavailable from the iteration tuple alone.

One can take Y at O with bottom-only predicate, k constantly bottom and a nonempty prefix of bottom inputs. In both formulas the old carrier-input coordinate can be dropped since it is the fixed passing C bottom. In the second, also discard all bottom entries. In particular if Vᵢ is a variable X, the test for z outside the tuple is just X(z). This forces **the other local arguments** to characterize the full carrier through permitted predicate choices. Having T explicitly as the type of the old input is of no help here.

### Localizing the quantifier bound

Use the [C108 policy and ordinary hierarchy argument](predicate-choices.md#from-the-diagonal-to-a-syntax-bound) for D=Fₖ, k≥2, including H at k=2. The conclusion about the following domains holds at **every site on the cycle**. Pick a finite nonempty prefix reaching it. All type operands in this finite test and all the resulting closed local tags can be kept below the width threshold by choosing it last. O is unrestricted. There is a common threshold for the finitely many chosen prefixes.

Read signs within each Δᵢ term type from the root of that term type. After deleting the old carrier-input position the following are necessary.

1. Some remaining domain has on one path k alternating universal binders starting positive. For this part alone one can also use the iteration equation for Fₖ. Indeed take the C108 payload family whose test against every parameter is the same complete predicate. For iteration, the recovered q still supplies that payload at V(P), which suffices.
2. For the full law, at a site with Vᵢ equal to a variable X, the bound must also be attained **at p=bottom**, with bottom-valued positions deleted. Start with the atom X(z) and the remaining term positions. Connect positions sharing a local type variable in opposite signs, counting the atom as positive. Keep only the component containing the atom. One remaining term type in that component must attain the bound. A position whose passage is automatic at all assignments may likewise be deleted before forming the graph.

For the component assertion, an assignment satisfying the retained positions extends to all the others. In every other component start with the canonical assignment at bottom. A shared local variable occurring in both signs would have joined the components, since every positive occurrence connects to every negative one. For a shared variable present just positively take total, just negatively take bottom-only. Both choices are available at the recorded tags. Variance keeps each position true. This proves equivalence of the second formula with its restriction. In particular a position carrying a complicated closed type disconnected from X cannot pay for this lower bound.

For the logical cost, the existential tuple of predicates costs one initial existential block. Candidate recognition in this policy is first order relative to the predicate. All local graph values in the second test are graph parameters. In the first, use the C108 input hₘ(x). The tested values δ(hₘ(x)) are graph applications of fixed parameters to x. If the asserted alternating chain were absent, the [block calculation](predicate-choices.md#reading-the-signs) puts every domain test in Σ[k] relative to its assigned predicates. Their finite conjunction and the initial existential still lie in Σ[k]. The first formula would then put the complete C108 predicate in Σ[k], and the pruned second formula would put J(T) there. Either contradicts C108. Indeed if the complete predicate were Σ[k], its complement would reduce to it by a graph, contradicting the raw fixed point of that graph. The k here still belongs to the chosen body. This does not establish arbitrarily long chains at H.

### Separate argument lists and their evolution

One can test the two arguments separately. Take a fresh y:Y and replace every kᵢ by the constant returning y on its entire list of arguments. The update Ψ returns these same constants for every payload. For b equal to the original j or q let bᵢ⁰ be its term after this replacement and normalization, and write Uᵢ for the tuple ρᵢ at these constants. We then have **open** equations

    b_{φ(i)}⁰(Uᵢ(p,Δᵢ)) =βη bᵢ⁰(Δᵢ)
    jₐ⁰(ρ(p)) =βη id             qₐ⁰(ρ(p)) =βη p,

where ρ likewise uses the constants. The update is a substitution in the displayed direction, typed for every input scope. These equations are in unrestricted contexts, before any history is supplied. In particular the composition around a cycle preserves both expressions even for independent payloads at each update.

Interpret y by bottom. For the second equivalence, keep only the local term variables free in jᵢ⁰. Those are sufficient to type the identity test. For the first bound using the C108 family, keep instead just the local term variables free in qᵢ⁰. Those suffice for the parameter-independent payload test, including for iteration. In each case keep the type variables needed in the remaining judgments. Previously established automatic tests, disconnected components in the second case of the bound, and the old carrier coordinate can still be omitted. This argument does **not** presume the two lists coincide.

### A cycle retaining the quantifier bound for the payload

Here is a finite necessary test using the actual substitutions. At each site of the cycle form groups of local term fields by connecting any two whose types share a local type variable, and taking connected components. Discard the first carrier-input field. It is closed in type, and after the first update its value is always C bottom in this test. Use all the other fields. Call a group high if one of its term types contains a chain as in the bound above. Draw edges from a group at i to a group at φ(i) when a term of Uᵢ producing a field of the latter uses a field of the former. Compute these dependencies after replacing the step by constants, with the old payload a separate variable. These edges may overestimate the dependence.

**Some directed cycle of high groups must reach a group used by qᵢ⁰ along a path consisting of high groups.** Here a group used by qᵢ⁰ means one with a field free in that term. Any chosen site on the recurring cycle can be taken as the endpoint, with a possibly different path.

To prove this, take an arbitrarily long history of bottom, ending at the desired site with the current input hₘ(x). Its tuple is obtained from the initial ρ(hₘ(x)) by the fixed substitutions Uⱼ(bottom,−) in order from a to that site. For a group at any intermediate position consider the test that its actual fields pass under **some** assignment to the local type variables in the group, at the actual tags. Tests of different groups at that position can be joined, since there are no shared local variables. Give unused type variables any permitted predicate. Y is fixed. Each test is necessary for a passing prompt by canonical typing.

Conversely the group tests of all direct predecessors imply the output group test. Assign all the required source variables at once, put bottom in other term fields, and use the actual passing first coordinate. The typed substitution supplies permitted output assignments and passing output fields. Their values are the actual ones, since the required fields use none of the replaced inputs. All tags are unchanged. This argument starts sufficiently far inside the cycle that the discarded input is the fixed passing value.

Start with the tests of the groups needed by qᵢ⁰. Their conjunction is equivalent to the complete prompt test. Replace each high group test with the conjunction of its immediate predecessor tests one stage earlier. Keep every low test. Each replacement implies what it replaced and preserves necessity, even if different stages use different assignments. In the absence of the stated directed cycle, after at most the total number of groups on the cycle plus one such rounds only low tests remain. Choose the prefix long enough first. There are only finitely many terms in the resulting test. The width threshold can again cover every operand and recorded tag. Each low test is Σ[k] by the same argument, a contradiction.

This conclusion concerns the information passed on by **the whole group**. Its most complicated field need not itself depend on x. The result holds for iteration, so it cannot by itself give an impossibility proof. For the first map test with variable Vᵢ, a corresponding argument can use an extra field z:Vᵢ passed unchanged. Its group already has to be high at every site by the stronger signed pruning argument. Neither calculation proves that the requisite complexity must grow around the cycle.

### Check at the smallest body in the bound

For D=H the plain iterator already has the required high cycle for the payload. Take T=∀A.(∀X.(X→A)→H(X)→A)→A. The iterator at g is λn.n[Y] g. The constructor at A and k supplies k[T] with the recursive call λt.t[A] k and the input. The single expanded site has local n,X,r,q, with q:H(X). It forwards q unchanged around the cycle. At bottom there is no remaining first-map test of this kind. The argument for that test needs the first map in the open law.

The revised [probe](../experiments/global-projection/continuation.py) checks the constant-step payload equations on this iterator and the five previous controls by extracting the original argument terms and the actual substitutions. On Python 3.13.13 at bdc73ad plus the revision, `python3 -B experiments/global-projection/continuation.py` passed 15 checks with 4,894 cached contractions. These equations are checked on open terms. The general bounds are ordinary arguments. Independent review confirmed the characterization by the whole tuple and suggested the separate projections and backward replacement. The bounds leave open how much of T can be encoded by one recurring collection of local arguments.
