# A paired selector at the Boolean iterator type

14 December 2026 · 17-AV · [Issue 103](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/103) · [First proposal](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/103#issuecomment-7691686295) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b8739ebe0adbfd378c63726c5ce5ef104b20ec79)

**Ordinary argument for review.** Put

    B = ∀Z.Z→Z→Z                  F X = B→X
    K J = ∀X.(X→J)→F X→J          L J = F J→(K J→J)→J
    Q A = ∀J.(J→A)→(A→J)→L J→A    H A = Q A→A
    T = ∀A.H A→A.

This is [Binary.N](../formal/FrontierResearch/SharedIteration/Example.lean). We claim that no closed typed terms

    C : F T→T
    R : ∀Y.(∀X.(X→T)→(X→Y)→F X→Y)→T→Y

satisfy the following βη conversion at fresh Y, s, p.

    R[Y] s (C p) = s[T] id (R[Y] s) p.

[C062](../research/claims/C062.md) gives open pairing and iteration together. [C063](../research/claims/C063.md) checks failure at its constructor in Lean. Here both programs may vary. The argument changes the body and carrier of [C097](../research/claims/C097.md). It does not treat arbitrary carriers. It has no new Lean theorem.

## Ingredients

Use the graphs, application, tag codes, two evaluations and typing argument of [the joint article](../paper/joint-carrier.tex), §§2–3 and Appendix A. See [the graph semantics](../formal/FrontierResearch/Layered/Meaning.lean) and [conversion](../formal/FrontierResearch/Layered/Sound.lean). Graphs are entailment-closed. Write 0 for the empty graph, Ω for the full graph and All for all graphs. A term argument (x,X) sends (f,G) to (f x,G x X). A type choice carries a closed type t, tag i, primary ordinary predicate d, rows e eventually equal to d, and binary relation V. The two graphs supplied at type application are the numerical tag τᵢ and the structural code [t]. A compound gets tag 0 and its filled structural code.

Ordinary predicates contain 0. Their arrows test all passing inputs. Their universals test every numerical tag and predicate independently. Write O for ordinary interpretation and α = O(B). Pair relatedness uses V at a variable, tests **passing** inputs at arrows and every permitted choice at universals. Passing also requires the lower value to pass the primary and each row. Later we add two more lower tests. A canonical choice at a type expression uses its actual tags, lower interpretations and recursively computed relation. For a fixed policy, permission of all canonical choices suffices for the typing induction. The induction needs no assumption that a graph is the value of a closed term.

We make three changes.

1. Replace the marker record by a direct test with result 0 on every permitted second handler. No special outputs must be included in marker relations.
2. Require V(x,0) for every x in d. At a Boolean, approximating the upper graph must leave the lower graph unchanged.
3. When filtering V also restrict the primary and the rows, except at the marker and B. This preserves the new zero condition without losing the exceptional row.

## The first choices

Fix C. Write v = (v₀,v₁) for the value of C p with p = (0,0). Ordinary typing gives v₀ in O(T). Fix a closed arrow type M, distinct from T and B. Define the following semantic graphs. Write brackets on a lower package for application to a numerical tag. Upper trials receive both tags and then both handler values.

    W q = q[1] id id 0
    q₀[i] f g l = f (g Ω)                 if i=1, else 0
    Uₘ(τᵢ,[t],w,w') = w q₀              if (i,t)=(m,M), else 0    (m≥2).

On arbitrary graph arguments, test for the private token of the numerical tag and the key of M. Thus each guard uses positive finite information. Application, constants and graph abstraction implement the rest. In particular W q₀ = Ω. The Uₘ are distinct, as witnessed by the marker and W.

All choices require V(x,0) for x in d. There are only the following further restrictions.

- At tag 0, type T, require either v in V with v₀ in d and every row, or (0,Uₖ) in V for some k≥2.
- At tag 0, type B, take d and every row equal to α. On lower values in α require V equal to the selector relation S constructed below.
- At tag 0, other types have no extra restriction.
- At i≥2 require t=M, d={0}, all rows {0} except e at i−1 which is All.
- Tag 1 is unavailable to pair choices. Ordinary tests still use it.

Every (x,Uₘ) fails relatedness at T. Test at the marker m with relation {(0,0)} and supply (W,0) at H. For any ordinary predicate D, W passes H at D by instantiating its package at tag 1 with D, both identities and bottom. Thus it passes every lower test. The upper 0 gives a related output at this marker. The trial instead gives Ω.

## A fixed point with the lower graph held fixed

Define a relation on pairs (x,X) with x in α. The following condition E does not refer to S. For each t≠B at i=0, use any two argument pairs (a,A),(b,D). For t=M at i≥2 also make the test with a=b=0 and arbitrary A,D. Form

    y = x τᵢ a b,        Y = X τᵢ [t] a A b D.

Require Y=0 or (y,Y) equal to one of the two input pairs. This is exactly the off-B part of Boolean relatedness.

Indeed, at tag zero take d and all rows All and use the relation consisting of all (z,0) and the two inputs. At t=T add (0,U₂) in one test and (0,U₃) in another. The same output belongs to both relations, so no extra output is possible. At markers take the relation with (0,0) and the two inputs. Conversely ordinary typing of x at predicate d puts y in d on any permitted inputs, so even the zero upper result is allowed. The marker only admits a=b=0.

For relations A,D on α × All let Φ(A,D) require E and, at i=0,t=B, that two inputs in A yield an output in D by the displayed formula. Its lower value is in α by the ordinary test of x at α. We need S = Φ(S,S). This is a binary version of [the selector bounds](../formal/FrontierResearch/FiniteSelectors/Bounds.lean). The following supplies the missing argument for the two levels of application.

Call a relation stable if it includes every (x,0) with x in α and is closed under unions of increasing upper graphs with x fixed. Stable relations form a complete lattice by intersection, taking the least stable superset for joins. Φ is decreasing in A and increasing in D. It preserves stability of D. The zero upper graph always works. For a fixed test of E, an increasing sequence of upper outputs takes values in a finite set, hence stabilizes. For the self test use stability of D. Application in the function position commutes with increasing unions by the graph formula.

Order pairs of stable relations by inclusion in the first and reverse inclusion in the second. The map

    (L,U) ↦ (Φ(U,L), Φ(L,U))

is monotone. Its least fixed point exists. Indeed the meet of all pre-fixed points is pre-fixed by monotonicity, and its image is then itself pre-fixed, giving equality. Swapping L and U gives another fixed point, so L ⊆ U.

### Recovering the upper graph

We prove the converse explicitly. The approximation acts on an upper graph alone. Put P₀ X = Ω if X contains the ground token and 0 otherwise. For Pₙ₊₁ X use six graph abstractions. On arbitrary inputs r,t,a,A,b,D the result is

    Pₙ (X r t a (Pₙ A) b (Pₙ D))

union the full result X r t a A b D if the graph t contains a type key other than the key of B. This guard means existence of such a key. The first summand is present even at partial tags. By incomparability of keys the guard is false on [B] and true on every other exact closed code. The operation is continuous. Each output observation uses finite information by induction, and a positive guard has a single witness.

These maps increase and lie below the identity. A graph containing the ground token is full by entailment, and the first summand preserves full graphs. This proves the base comparisons. The induction steps follow pointwise by monotonicity of application and abstraction and graph η. Hence on exact non-B codes the uncut result is recovered already at the first successor.

Every token of X eventually occurs in Pₙ X. More precisely, at depth n all tokens of tree height at most n are retained, counting ground as height zero and an arrow as one plus the maximum height of its codomain and domain entries. To check an arrow token in the six abstractions, follow its codomain six times, using the closure of the current domain at each argument. Continue through ground with empty domain and ground codomain. Since X contained the token, successive applications contain the corresponding codomains. At positions four and six we cut the argument. Each required domain entry there is a proper subtoken of the original arrow, so it survives by induction. Thus the application still contains the sixth codomain, which is also retained by the final cut. This proves membership by the abstraction formula. The same argument for ground uses its preservation above. Consequently the increasing union of Pₙ X is X.

If (x,X) belongs to U, then (x,Pₙ X) belongs to L for every n. For n=0, E at a free code with both inputs zero precludes a ground token in X. Stability gives (x,0) in L. At the successor, E is unchanged. At the self code take two pairs in U. By induction their upper cuts at n give pairs in L with the **same lower inputs**. Since U=Φ(L,U), the intermediate result belongs to U. Its upper cut belongs to L by induction. This proves membership in Φ(U,L)=L. Stability now gives U ⊆ L. Put S=L=U.

It follows directly that for x in α the first relation at literal B is S. The choice testing the self code exists, for example V=S with d and every row α. Relations outside α at this code cannot affect the test. No typing lemma for C was used to construct S.

## Obtaining membership without assuming it

Fix an arbitrary first choice at A and a passing pair of handlers at H A. Choose m≥2 above the tag at A and so late that row m−1 at A is its primary predicate. Keep m fixed throughout the second typing proof.

Add two lower predicates b and c to a choice. Use b in an additional ordinary interpretation and c in a refined one. At arrows the refined test uses arguments passing both additional tests and requires the refined result. At a universal it tests all tags and pairs b,c with b=c required at tag 1 only. The second definition of passing adds these two tests. In particular **every lower Boolean in α passes both**. For the refined test apply its ordinary selector property at the intersection of the two hidden predicates. The extra ordinary test at B is exactly α.

Second choices require e eventually equal to d, even before filtering. At tag m require b=All and c={0}. At code B require d and all rows α, and both b and c to contain α. Define

    V* = {(x,X) in V | x in b ∩ c}.

Except at a marker (i≥2) or code B take d* and every e* by intersecting the corresponding predicate with b ∩ c. In the two exceptions keep d and the rows. A second choice is permitted exactly when these requirements hold and (t,i,d*,e*,V*) is a first choice. The pair test at a variable itself uses V. Every passing first input at the filtered choice passes at the original second variable. Indeed V* supplies both extra predicates, while the narrowed primary and rows imply the old ones.

Conversely, lift any first choice by keeping its data and adding c=d, b=d except b=All at m. This works even before we know membership of v. At a marker the primary predicate is {0}, so its required pairs survive. At B the filter changes nothing on α. Elsewhere d*=d and narrowing the rows by d leaves them eventually d. At T a required trial survives since its lower value is zero. In the other alternative v₀ was in the primary and every row, so that pair also survives. All first passing inputs at the variable pass at its lift.

At literal B the second relation agrees with the first on α. In one direction take any second choice and use its filtered first choice. Second passing inputs belong to this filtered choice because they satisfy both additional tests. The first selector therefore returns a pair in V*, hence in V. In the other direction lift any first choice, keeping its inputs. The second selector returns a pair in the unchanged V. This proves agreement without interpreting C.

### Permission for a compound

The second canonical choice always works. A variable just reuses its assignment. A compound has tag zero. For any type, a primary-passing lower value paired with upper zero is related whenever at variables the implication holds. For the second interpretation we need the slightly weaker version with the lower value passing the primary **and both extra tests**. This holds at variables by the filtered zero condition. At an arrow, each lower test applies to the same passing argument. At a universal, the primary and ordinary extra tests admit the chosen predicates, and the refined extra test admits the pair since its tag is never 1. Induction gives the zero condition for the filtered canonical choice. At B use the extra tests on α just proved. Eventual equality of the rows follows from finite support in free variables.

There are two special structural codes to check.

- No proper subtree of B is closed relative to its position. Thus any compound filling to B was literal B. The preceding Boolean agreement gives the required S, also after filtering.
- The only proper closed subtrees of T are the two copies of B. Every other proper part has a reference to an enclosing binder. Thus any compound filling to T has that same outer shape with either or both copies of B possibly replaced by free variables. In every such pattern (0,Uₘ) is related in the second interpretation. A miss returns zero. At a hit the handler must pass the two additional lower tests at H with predicates All and {0}. The argument q₀ passes the additional ordinary test at Q since the result is total. For the refined test, off tag 1 its result is zero. At tag 1 let E be the common hidden predicate. The ordinary premise on g gives g Ω in E. The refined premise on f gives f (g Ω) in {0}. No premise about the operation l was needed. Consequently w q₀ = 0 for every passing second handler w, even in a pattern. The trial pair survives the filter since its lower value is 0.

This proves permission without assuming that v passes at T. The typing induction of §2 of the article now applies to the second interpretation. All four lower predicates and the pair test commute with type substitution by induction on the type, using the same choice at a renamed binder. Filtering is a condition on permitted choices, never a replacement of the variable relation in that substitution. All choices avoid tag 1. In particular C passes.

### Transfer of the handler

We need to give this C the original handler at the lifted A. The following checks give the direction of each arrow. Below J denotes a lifted first choice unless specified otherwise.

- A passing second reader at F J also works in the first test. Its Boolean argument passes by Boolean agreement and the two extra tests on α. The result relation at J is unchanged.
- At K J a passing first iterator passes the second test. For pair relatedness take an arbitrary second choice for X. Give the first iterator the filtered choice for X. A second map X→J works on first passing pairs there by the observation about V*. Its primary and row obligations follow by restriction of the input predicates. A second reader F X works on every first Boolean input, returning a pair in V. Its same lower output lies in b and c by the two extra reader tests, since any input in α passes both extra tests. This gives V* and also the narrowed primary and every narrowed row. The iterator therefore returns a pair in the required relation at J.
- For the extra lower obligations at K J, the extra ordinary predicate at J agrees with the primary or is total. For the refined test choose the intersection of the hidden predicates in the original ordinary iterator test. Both map tests give the original result predicate on that intersection, using the refined one if the extra ordinary output at J is total. Both reader tests give the intersection on every Boolean in α. This works at all tags.
- At L J a passing first operation passes the second test. The reader can be taken back by the first point. Its second continuation K J→J works on every first passing iterator by the previous two points. For the extra ordinary test the result predicate is unchanged or total. For the refined one the reader passes at the primary by its refined test on all of α. The continuation works on any ordinary primary iterator by the two extra lower obligations just proved. Thus the ordinary primary operation test suffices.
- For Q A take any second passing package and test it at the lift of each first choice J. Both map inputs keep their old pair tests, since passing at a lifted variable implies first passing. For A→J, the extra ordinary target can only enlarge and the extra refined target is the primary. For J→A the only difficulty is J at tag m. The original test in row m−1 then maps **all** graphs into the primary predicate at A, by the choice of m. This supplies both extra obligations. Use the transfer of L J. Thus the package passes in the first test.
- Apply the original handler to this package. Its own extra ordinary test agrees with its primary test at A, and its refined result follows from that ordinary test on the supplied input. The handler passes at the lift of A.

Apply C in the second interpretation to bottom, the lifted A and this handler. The output is related in the original relation at A. As A and the handler were arbitrary, v is related at T in the first interpretation.

## Excluding the open law

First canonical choices are now permitted. The zero condition follows by the primary induction above. At B use the fixed point. At a compound filling to T the replaced Boolean variables have primary and rows α and relation S on α. The ordinary and row tests therefore agree with literal T. At each replaced occurrence the Boolean is the input of a reader. Only passing pairs are used at those domains, so agreement on α gives exactly the same pair test, including inside K. Thus v is related in the pattern. Its lower value passes the primary and all rows by ordinary typing. This supplies the actual-pair alternative.

For clarity, use the step from Lemma 2 of the article. At Y use tag zero and code M, primary and rows All. Use (0,G) for s, where G records the code and three upper arguments with the injective four-field record. Write r for the upper value of R[Y] s and I for upper identity. At Y permit every pair except those with upper value

    b = record([T], I, r, 0).

The record is nonzero and r depends on tags and graphs only. This choice respects the new zero condition. Conversion of the displayed equation would imply r v₀ v₁ = b.

The step passes. Indeed equality to b on any passing inputs would force the code T and upper maps I and r. If a trial belongs to that choice, the first map sends the trial to a pair rejected at T for every lower value. Otherwise the actual pair v passes at the choice and the second map returns the forbidden b. Thus G avoids b. The lower step is bottom. First typing of R at these inputs now requires r v₀ v₁ distinct from b, a contradiction.

## Limits and tests to repeat

The zero requirement and the changed primary and row predicates work together. Cutting only the upper graph at depth zero would fail for an arbitrary relation with no upper zero at a nonzero lower. Conversely, restricting only the relation could delete such a required pair. At the marker one must preserve the exceptional row. The selector fixed point depends on the first policy requiring no specific nonzero output there. The proof uses the two particular occurrences of B and the exact package Q. A type with a different closed subtree, or an arbitrary placement of B, requires a new check.
