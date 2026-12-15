# Recording how a hidden value was produced

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7722791357) · local 58f89a8e6aae4fcfed7d93480efe9a6340bb8886, main 10c5306.

## Route

A [mixed field](global-crossings.md#arbitrarily-costly-private-types-in-a-mixed-case) can force the choice of a type of arbitrarily large relative depth. The expensive data in the example was already available at an inner producer. Try storing the arguments in scope where a hidden value is **made**, even under a function received by a callback. Test whether this permits a strict bound from public syntax at every carrier. First resolve a technical question. Can layers of records with arbitrary occurrences of earlier layers in both signs replay the identity on an open variable? The level changes are not inverses. Test the case of records in function domains, under universals, and in their own type arguments. Check what can still enter from private types, and pivot on the exploration limit if the loss does not follow.

## A change of the hidden types

Use the [open list retraction](global-crossings.md#a-list-with-just-the-incoming-public-arguments). In a fixed context, with b:O allowed, take independent Pⱼ, types Wⱼ and U independent of P, fields Fᵢ(P) and terms

    aᵢ(x) : Fᵢ(W)        c(P,h) : U        c(W,a(x)) =βη x.     (1)

Here x:U is free, hᵢ:Fᵢ(P), x is absent from c and no h occurs in a. W and the fixed context can involve free type parameters. We give a simultaneous substitution for P using finitely many record types. It does not require a branch accepting arbitrary Wⱼ values. The **fields of the records** may still involve W.

Use uⱼ:Wⱼ→Pⱼ, vⱼ:Pⱼ→Wⱼ. Transport each aᵢ(x) to Fᵢ(P) using the structural map Fᵢ(u,v), exchanging the two maps at arrow inputs. Use the direct expression mapping a term at an atom Pⱼ by application of uⱼ or vⱼ, mapping a term at an arrow by abstraction, application and the two recursive maps, and at a universal by type abstraction, instantiation and the recursive map. Choose any amount of β reduction here, up to normalization, keeping u,v as variables. They occur fully applied. Do not η shorten.

Mark **each occurrence** s of uⱼ w. Let Γₛ(P) be the telescope of its enclosing local binders, with globally distinct names. One may keep just those needed by w, closing under the type dependencies of the retained variables. This does not include x, the fixed context or u,v. Introduce

    kₛ : ∏Γₛ(P).Pⱼ

where the product symbol means the function type abstracting the telescope in order, with ∀ at a type slot. Replace each marked expression by kₛ applied to its list of variables. Write âᵢ for the resulting fields and Mₛ for w with replacements at all its inner sites. Thus Mₛ has type Wⱼ and may use the variables of Γₛ and k for proper descendants. If dropping binders from Γₛ, use the same convention at all descendants, or compute the needed variables from the inside out after replacement. Neither âᵢ nor Mₛ contains u.

Run c(P,â) by β and

    vⱼ (kₛ · δ)  →  Mₛ[δ].                                      (2)

This system terminates on the indicated typed expressions. Specialize P=W, v=id, kₛ to the abstraction of Mₛ under this same substitution, defined from the inside out. Every β step persists and each (2) takes a nonempty β sequence, even for an empty telescope. Strong normalization in System F applies. The specialization of the starting expression gives x up to βη by the identity law of transport.

In the joint normal form the [neutral spine argument](global-unfolding.md#why-the-symbolic-calculation-reaches-the-actual-answer) removes every P,k,v. Briefly, at a P-free expected type a neutral k cannot return that type. An applied v has a neutral argument at Pⱼ. Peeling v heads must end at an ordinary head, since the saturated k case is a redex. Ordinary heads have P-free types in this traversal and so need a type operand mentioning P to give Pⱼ. Such an operand anywhere on the visited ordinary spines survives the specialization and β normalization. It cannot η shorten away, since it is compound or a free type variable, and the short target x has no operand. Thus each ordinary head has only P-free operands and argument types. Introductions keep the same invariant. This leaves a P,k,v-free typing derivation, after discarding unused assumptions, with result βη equal to x.

## Layers with functions in both directions

For each j set L₀,ⱼ=O. Let Lᵢ₊₁,ⱼ be the Church sum of tuples Γₛ(Lᵢ) for all sites returning j. Concretely it quantifies an answer B, takes one handler ∏Γₛ(Lᵢ).B per site and returns B. A constructor Cₛ,ᵢ applies the selected handler to its whole tuple. Use O also for a sum with no sites.

Use simultaneous maps dᵢ:Lᵢ₊₁→Lᵢ and eᵢ:Lᵢ→Lᵢ₊₁, constant from b at i=0. At i>0 eliminate the sum. On a constructor both keep the label. The dᵢ branch transports the fields by Γₛ(dᵢ₋₁,eᵢ₋₁), the eᵢ branch by Γₛ(eᵢ₋₁,dᵢ₋₁). Type slots are unchanged. In the maps on subsequent term slots act only on the original P occurrences, never on occurrences inside a type supplied at a type slot.

Choose N strictly greater than the total number of (2) steps in the normalization. Use P=L_N and

    kₛᴺ · δ  =  d_N (Cₛ,ᴺ · δ).

Define Vᵢ:Lᵢ→W for 0≤i≤N and write Vᵢᴺ for Vᵢ after descending N to i by d. Start with V₀ constant from b. At i>0 eliminate the sum. On branch s raise the fields Γₛ(Lᵢ₋₁) to Γₛ(L_N) by the successive e with reverse maps d. Give these fields to Mₛ at P=L_N, k=kᴺ, v=Vᵢ₋₁ᴺ. The definitions are finite. Only the V maps and the translated fields need access to x.

**Result.** With âᵢᴺ the translated fields at L_N,kᴺ,V_N,

    c(L_N,âᴺ(x)) =βη x.                                         (3)

Consequently U ≤ Fᵢ(L_N) for some i. Separate the copies of x by field **after** translation, since V may have introduced x into another field. A βη normal form remains normal on identifying fresh free variables. Only one of those names survives, as the whole short answer. Replace the other inputs by defaults and abstract the selected field in the decoder. Here and throughout, the defaults are eliminations of b.

### Why a level change need not cancel

Decorate the chosen symbolic reduction as follows. Erasing decorations gives that exact reduction. Interpreting decorations gives a term at P=L_N, initially the left side of (3). The two allowed decorations are an index i on a v, interpreted by Vᵢᴺ, and a structural map around a subterm. Such a map has a path of adjacent levels from N back to N for **each free occurrence** of a P variable in the subterm's type. Use the path there and the reversed path in reverse transport. A path is interpreted with d on a descent and e on an ascent. Initially every index is N and there are no maps.

Consecutive maps combine by concatenation at atoms, reversing the order for reverse transport, by induction on types. To expose an elimination through a map, push it onto the argument with the reverse paths and onto the answer with the forward paths. At a type application push it to the answer with **empty paths in the entire substituted operand**. Equivalently, build the map under the type binder before substituting. These operations are βη equations of the literal transports. For a β step push through any maps around the abstraction and substitute, duplicating decorations as needed. Type substitution in any pre-existing map keeps the empty-path convention. Term substitution does not decrease a path minimum or an index.

For a step (2) expose the v and k applications in the same way. The argument received by Vᵢ has traveled from a constructor at level N+1 down once by d_N, through zero or more paths from N back to N, and finally down to i. After r previous steps of (2) all paths and all indices have minimum at least N−r. In particular the entire trip stays at positive levels. At each edge of the trip, elimination on that constructor produces the same constructor label, with the fields transported along the edge shifted **one level down**. This includes ascents and reversals in negative positions. At i, Vᵢ receives the tuple at level i−1, then raises it back to N for Mₛ. Thus each field acquires a map with paths from N to N and minimum at least N−r−1. Any earlier maps on the field are retained. Type arguments are unchanged. The new v in Mₛ have index i−1, while the v inherited from δ keep their indices. This is exactly a decoration of the right side of (2) with the required new bound.

At the end, the erased derivation has no P,k,v. Every remaining map has empty support and acts as identity up to βη. This proves (3). In particular no equality dᵢ eᵢ=id on arbitrary Church elements, nor cancellation at a function argument of unknown origin, entered the proof.

## How much can the records cost?

At a free type parameter X, both [relative depths](global-relative.md#a-relative-rank) of U are bounded by the maximum of both [absolute depths](global-dependence.md#a-finite-graph-of-choices) over the following expressions before substitution.

* The selected Fᵢ(P).
* The functions ∏Γₛ(P).B for a free answer atom B. One need only keep sites returning an index occurring in the selected field, and then follow indices in kept telescopes transitively.

Use the [record predicates](global-unfolding.md#a-strict-loss-at-the-leading-choices) Rᵢ at the actual layer tags, bottom alone at zero, bottom and applications of the indicated constructors to passing lists at positive levels. In particular the tests at Γₛ use the preceding R, with allowed predicates and tags at their own type slots. Choose the exceptional widths after fixing the whole finite replay including the ordinary derivations used for its terms. All needed layer tags admit these candidates.

Both d and e take the records to records, by simultaneous induction using the operation on each field with the reverse maps available too. At zero the output is bottom and at a positive level elimination on bottom is strict. Thus kᴺ passes. When x passes, Vᵢ takes the records into W by induction. In the branch calculation use the typing of Mₛ at P interpreted with R_N. The raised fields pass by the first induction, and Vᵢ₋₁ᴺ by the second and the descent lemma. This proves passage of âᴺ by its original typing, assigning the new candidates to P as a free variable in the derivation.

For arbitrary raw graphs x, passage of the selected translated field with P at R_N is now equivalent to passage of x. In the reverse direction use c at the same choices, with the other copies of x set to bottom, and (3) with those replacements. This implication uses the open equality even at failing x. Each record branch has the cost of a negative test at ∏Γₛ(P).B with a first-order graph equality in place of the result test. None of its free predicates are local predicates of the enclosing field. The [section bound](global-dependence.md#upper-bound) therefore adds no runs across those substitutions, including when signs reverse. The relative lower test at U applies since all graphs of the translation are independent of the varying predicate. This gives the bound. The same proof works for the absolute depths of U with programmable free parameters.

The bound can also be localized. Mark R₀ independent of X. At the next level mark an index as a possible dependence if a branch field mentions X or an earlier marked index. In each reached branch and in the selected field use relative counts with sources X and the corresponding marked variables. Take the maximum of both signs as before. The same proof works by storing the detached truth sets in one oracle before choosing the lower input at X. Even a dependence of rank zero must be marked, since it can [activate an existing group](global-relative.md#a-small-image-can-activate-an-old-group). Independent review checked the record predicates and suggested this refinement.

### Where the cost moves

In the [mixed example](global-crossings.md#arbitrarily-costly-private-types-in-a-mixed-case) abbreviate G(X),G(Y) by D,E. The fields are Z(D→P) and P→E, with x:D→E. At W=D the inner function after β is λd.u d, at W=E it is λd.u (x d). In both cases its record need only store d:D. All positive layers are just Z(D), and evaluation applies id or x to the stored d. In the second case the use of x moves to the second field. The cost required by the lower bound at the two fields is thus met by a **public** domain. It need not come from an arbitrary private operand.

This does **not** bound record cost by the public domains in general. Here is a countertest from independent review. For the same family Gₖ at arbitrarily large k take

    D = Gₖ(X)→Gₖ(X)        C = D→X             W = C→C
    i(y) = λ_:D.y         e(s) = λ_:C.s        x : X→X
    F₁(P) = ∀A.(P→A)→(P→X)→A                  F₂(P) = X→P→X.

Use the following normalized terms, expanding the indicated macros.

    a₁[A] k m  = k (λs:C.λ_:D.x (m (e(s))))
    a₂ y w     = w (i(y)) id
    c(P,h) y   = h₁[X] (h₂ y) (h₂ y).

Indeed their composite on y gives x y. The first field after transport and β is

    ΛA.λk m.k (u (λs:C.λ_:D.x (m (u (e(s)))))).

The inner site captures s:C inside the private W itself. Any record reconstructing e(s) pointwise on arbitrary s admits a retraction of C by applying its answer to b[C]. Its negative relative depth at X must be at least k. The public fields are fixed throughout. Even taking β normal forms of the supplied fields before labeling cannot prove the desired public bound.

In the composite, however, the outer function receives only i(y). This pending value could be stored by storing y. One can also simply use smaller D in this example. The test concerns the pointwise requirement at that site. It leaves open the possibility of a uniform bound when specializing to the actual uses.

## Checks

At local 58f89a8 plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/environments.py` (SHA-256 `362fd9c94588756c398a6c85364884b58ff5322f168fcac5281c0ad304c21e7d`) gave 54 checks with 695 cached contractions. These include the two inner producers and omission of the pending argument at k=2 through 6, and the private countertest, its projection and transport at the same depths.

For a mixed traversal use W=Z(X), x:W, H(P)=∀A.(P→A)→P→A and the producer g↦g[W] id x with observer id. The consumer supplies g[A] f p=f p. After transport the producer gives u (g[W] v (u x)). This needs a record storing g and a nullary record for x. Also test (2) directly at the branch body v (g[P] id (kₜ)), with Mₜ=x at the nullary site. This latter test instantiates the transported universal with the entire top type. In both calculations two and three layers give x, one does not, and discarding nodes on ascent at three layers fails. The normalizer limit is 20,000 contractions, with a timeout inconclusive. Independent review of the replay identified the per-occurrence map and the requirement on the entire final derivation. These are ordinary arguments and bounded tests.

The original problem is **open**. The list test comes from an arbitrary representation via the split for Z or H. Its use here removes arbitrary return branches but can still charge private binders. Can one specialize each private elimination against the recorded producing expression **before** allocating any further records, so the next record need only capture inputs at the public interface?
