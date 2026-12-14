# A fresh type for each use of the live iterator field

13 December 2026 · [Issue 74](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/74) · [Terms](../formal/FrontierResearch/FreshField/Term.lean) · [Semantic obstruction](../formal/FrontierResearch/FreshField/Trace.lean)

**Earlier argument under review.** No closed R of the required type satisfies the full open equation with the [fixed live constructor C](live-package.md). This is an ordinary argument. Lean checks the two concrete instantiations of the constructor and rules out a specified sequence of open conversions. It does **not** derive the sequence from the equation. The argument below proposes that missing implication for this one constructor. A [separate Lean proof](layered.md) now rules out the equation at the original constructor directly.

The idea comes from the two readings and the fresh-type diagonal in [#55](open-residual.md) and the decoder analysis of [#62](finite-specialisation.md). Here the changed field has a specific shape. Each time it is called, record the chosen outer type A. A child can be inspected even at a later fresh type D. The answer of that inspection has to leave through A. This is where the live construction differs from a step that can call a true identity on the child.

## Programs and target

Use these types in explicit System F.

    P X = ∀Z.Z→X                            K B = ∀X.(X→B)→P X→B
    L B = P B→(K B→B)→B                     Q A = ∀B.(B→A)→(A→B)→L B→A
    H A = Q A→A                              N   = ∀A.H A→A
    S Y = ∀X.(X→N)→(X→Y)→P X→Y              R   : ∀Y.S Y→N→Y.

Let Y be a fresh type variable, s:S Y and p:P N independent variables. Abbreviate R[Y] s by r. With the [#73 program](../formal/FrontierResearch/LivePackage/Term.lean), the proposed equation is

    r (C p) =βη s[N] id_N r p.

The only part of C p that will change is the iterator field. In the following formulas the outer variables are A, h:H A, B, f:B→A, g:A→B and l:L B.

    (C p)[A] h = h (ΛB.λf g l.f (l reader (λk:K B.k[N] j p)))
    j n = l (ΛZ.λz:Z.g (h (request n))) (λk':K B.g (n[A] h))
    (request n)[E] a b l' = a (n[E] (λq:Q E.b (h (carry q))))
    (carry q)[F] u v l'' = a (q[F] (b ∘ u) (v ∘ a) l'').

The first field reader is exactly [Joint.keep](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean). It uses p unchanged. In j, n occurs only at the two displayed calls.

## What conversion will tell us

We use strong β normalization of typed System F and confluence of **untyped** βη, as in [Peter Selinger, Lecture Notes on the Lambda Calculus](https://www.mathstat.dal.ca/~selinger/papers/lambdanotes.pdf), §8.4 Theorem 8.3 (p. 72) and §4.2 Corollary 4.1 (p. 23), read on 13 December 2026. The latter application avoids assuming that every intermediate expression of the repository's [raw conversion](../formal/FrontierResearch/SystemF.lean) is well typed.

Erase ordinary abstraction annotations, but retain type arguments. Encode distinct type variables as distinct term variables disjoint from ordinary variables. Encode U→V by arr U V and ∀X.U by all (λX.U), recursively, with fresh free heads arr and all. Encode type abstraction by λ and type application by ordinary application to the type code. This translation commutes with both substitutions, by induction with fresh binders. Each generating β or η step maps to its untyped counterpart. Write ≃ for convertibility of these codes.

Suppose both untyped expressions have the form of a free variable followed by zero or more arguments, with no leading abstraction. If convertible they have the same head, number of arguments and pairwise convertible arguments. This says nothing about an expression with a leading λ such as λz.f z. Confluence gives a common reduct and every step on such an application is inside an argument. This comparison also shows that convertible type codes have identical types up to renaming. For universals, apply the compared abstractions to the same fresh variable and use induction on the bodies. In particular, once a free head has an extra elimination it cannot lose it by η.

## An auxiliary evaluator with two readings

Introduce auxiliary syntax only for following a head computation. In C p replace k[N] j p by an instruction

    Supply(A,h,B,g,l,k) : B.

Write c for the modified C p. This instruction carries the displayed arguments and refers to the fixed free p. Read it as k[N] j p in the first reading. In the second, fix O = other N, the independent closed type in [the structural model](../formal/FrontierResearch/Diagonal/Policy.lean). Take fresh ordinary variables d₀:O→N and v₀:P O. Read the instruction as

    k[O] (λx:O.j (d₀ x)) v₀.

Thus c reads as C p and the shadow constructor on p respectively. Take every macro expansion literally as the application of a typed abstraction to its arguments. This convention keeps administrative β steps. In particular the first reading of Supply can use the expression

    (ΛZ.λd:Z→N.λv:P Z.k[Z] (λx:Z.j (d x)) v)[N] id_N p.

The fresh names below are auxiliary. There is no conversion from the first reading into the second. These names never assert a System F conversion that replaces the actual N by a fresh type.

Evaluate only at the head. Contract ordinary term and type β redexes along the left side of applications and type applications. Never enter a binder or an argument. When the exposed head is an instruction, keep all pending eliminations and use the following rules.

1. **Supply.** Create a new type variable Zᵢ and free vᵢ:P Zᵢ. Record Aᵢ = A at this moment. Introduce a private operation

       routeᵢ : ∀E.(E→Aᵢ)→Zᵢ→H E→Aᵢ.

   This signature is a typing rule for **auxiliary syntax**. From E well formed, a:E→Aᵢ, n:Zᵢ and t:H E it forms the expression routeᵢ[E] a n t of type Aᵢ. There is no definition using n[E] at the abstract type Zᵢ. The two ordinary functions giving the readings have different domains. In the first, n:N and n[E] is legal. In the second, n:O and only (d₀ n)[E] is used. The evaluator allocates names in a metamathematical argument. It requires no polymorphic name generator in System F.

   Return k[Zᵢ] jᵢ vᵢ. In jᵢ replace the domain N by Zᵢ. Replace n[A] h by routeᵢ[A] id n h. Replace a (n[E] t) by routeᵢ[E] a n t, with t = λq.b (h (carry q)). Nothing else changes. The private operation occurs only fully applied.

2. **Route.** At routeᵢ[E] a n t introduce a fresh free variable y:E. Record i, E, n and t with this y, and return a y. No reduction rule unfolds y in the auxiliary evaluator.

Use a distinct name at each activation, including when an unevaluated expression has been copied. Copying an already created operation or variable preserves its old name and entry. Records are in the current free context and mention only earlier names. In particular Aᵢ is fixed when Supply is exposed. Since evaluation never enters a binder, later substitutions for local bound variables cannot change it.

In the first reading replace each Zᵢ by N and vᵢ by p. In the second replace them by O and v₀. Expand routeᵢ as the typed term ΛE.λa n t.a (n[E] t) in the first reading and insert d₀ before n in the second, giving a ((d₀ n)[E] t). A recorded y reads as n[E] t or (d₀ n)[E] t respectively, recursively reading the saved arguments. The old entries are unchanged when the context grows.

Both readings preserve typing. They commute with ordinary substitution because the records contain only free variables fixed outside the contracted binder. In a Supply step the two routes inside jᵢ expand to the indicated uses of n or d₀ n, with one identity on the direct branch. On either side administrative β reduction gives the same program. A Route step expands to a single use of its recorded answer inside a. Thus every step preserves conversion in each reading. This remains true for all **later** steps if the reading leaves a particular recorded y as a free variable from the instant just after its allocation. In this case later entries mentioning y are expanded with that same exception.

### Termination of each head computation

For a forward simulation, choose the *first* expansion of Supply to use routes from the outset. Use k[N] j′ p, where j′ has the two fully applied route abstractions just described, with N as domain. Put this body under a typed abstraction applied to the displayed Supply arguments. Its β reduct is the original k[N] j p. Contract only the outer administrative redexes when simulating Supply. The result is exactly the first expansion of k[Zᵢ] jᵢ vᵢ. Likewise the three term β steps and one type β step of a route give a y with y expanded. Ordinary β steps translate directly. Each auxiliary head step now translates to one or more forward β steps in typed System F, so every individual head computation terminates. More explicitly this expansion is the application to A,h,B,g,l,k of

    ΛA.λh:H A.ΛB.λg:A→B.λl:L B.λk:K B.k[N] j′ p,

where both routes in j′ are the unreduced applications of ΛE.λa:E→A.λn:N.λt:H E.a (n[E] t). The saturated instruction makes this choice of expansion sufficient even if k never uses its arguments. We use it throughout the proof below. The second expansion has O, d₀ and v₀ in the corresponding places. Only conversion is needed in the second reading.

### Histories and a marked expansion

Here are precise invariants for the last assertion. Write Δ for the ordered free context. Besides the original variables and any diagnostic variables it records two sorts of extension.

- A Supply extension adds Zᵢ and vᵢ, and records Aᵢ well formed in the preceding Δ. Its private route is syntax with its displayed arity and no other reduction than Route.
- A Route extension adds y:E and records i, E, n:Zᵢ and t:H E in the preceding Δ.

The current expression is typed over Δ. Binders are renamed apart from Δ, from each other and from the fixed names in both expansions. An evaluation context is generated by a hole, applying the context to a term, or applying the context to a type. Its hole is therefore in Δ itself. At ordinary β steps, substitution acts on the current expression, including all explicit arguments of instructions. It never acts on recorded entries. At Supply and Route, all arguments are in Δ, so the stated extension is well formed. Weakening the pending eliminations along the extension preserves their types. The new head has the previous result type. This proves the invariant by induction on steps. In particular, a later type β step substitutes for a *bound* variable. It cannot change an old Aᵢ. The first reading may replace free generated names in Aᵢ by N, a closed type, but cannot introduce the later D.

**Marked expansion lemma.** Fix any state and any subset M of its already allocated Route variables. For the rest of this run, read members of M as free variables of their first-read types. Expand every other saved name recursively, using this same M in its defining expression. Then every suffix of finitely many steps from this state maps to a forward β reduction, possibly empty only for a zero-step suffix.

To prove this, expand records in order. A marked entry is a variable, an unmarked one is the application of the two previously typed operands at the recorded type. First expansion of private routes uses only the recorded Aᵢ and the closed N. This defines a typed reading and adding a new record cannot alter any previous expansion. By induction on terms, expansion commutes with substitution for a local term or type binder. In the variable case a saved expansion contains no such local name. In the instruction cases substitution acts on each explicit argument and the expansion template is fixed up to renaming. Application and abstraction follow by congruence and freshness. These facts give the following one-step simulation.

- An ordinary term or type β step maps to that same β step.
- At Supply, contract the six outer applications of the explicit template above. The two private routes now read as exactly its two unreduced route abstractions. The new vᵢ reads as p.
- At Route, write hats for this expansion. The four outer β steps of the route give â (n̂[Ê] t̂). This is exactly the expansion of a y because the **new** y is outside M. Its record may refer to older marked names. They have the same expansion on both sides.

In each case the translated pending eliminations are unchanged. Induction on the length of the suffix proves the lemma. The proof with empty M gives the termination argument above. For the second reading the same substitution and context proof applies. At Supply use the second template with O, v₀ and d₀, and at Route the new entry expands to (d₀ n̂)[Ê] t̂. One may leave β redexes on either side for this reading, since only conversion is required.

The mark used below is set **after** one particular Route step. The lemma makes no claim about simulating that step with its newly created variable marked. At that state the variable is free and absent from all older records and the pending context. Later duplication copies the same free variable. No term is replaced inside a previously reduced source path.

## Tracking an atomic argument

In the main computation the ordinary free variables are p and s. For a diagnostic calculation only, also allow x:Zⱼ, a fresh type variable D and b:H D. All these names are distinct from the generated vᵢ and y variables. All type variables Zᵢ, D and Y are distinct.

**Lemma.** For an auxiliary term n:Zᵢ in either context, the first reading reduces to a neutral term headed by p or, in a diagnostic, x. If the head is x with no eliminations then i=j.

Use **weak head β reduction** throughout this lemma and the diagnostic below. The evaluator follows the function in each application and type application. It never contracts η. After a variable head is exposed, normalizing arguments cannot change that head or its list of eliminations.

First inspect the type in the auxiliary syntax, before replacing Zᵢ by N. With an empty stack a λ has arrow type and a Λ has universal type. Neither has the atomic type Zᵢ. With a nonempty stack, typing forces an abstraction to meet its matching first elimination and form a β redex. No type conversion identifies an arrow, a universal and an atom. Instructions are saturated by construction, even after substitution, so they also take a step. Termination thus leaves a variable with a stack.

A head p or vₖ reads with head p. At s, a proper prefix of its one type and three term arguments gives a universal or an arrow. All four give the atom Y, which accepts no further argument. Similarly b has arrow type and one argument gives D. Neither can give Zᵢ. The variable x has atomic type Zⱼ. It accepts no eliminations and requires i=j.

The remaining possible head is an earlier y, possibly with pending eliminations. In the first reading its expansion starts with n′[E] t for a saved n′:Zₖ. By induction the first expansion of n′ reaches a variable by weak head β steps. Lift those steps under [E], t and the remaining stack. The variable cannot contract with any of them, even though the type of the expanded n′ is N. At least the two eliminations [E] and t remain. We have used the auxiliary type of n′ and the induction hypothesis, without inferring neutrality from N. For the induction order use the maximal β reduction length of the first expansion, then its size. The length exists by finite branching and strong normalization. Actual head steps decrease the first component. At an already exposed y the expansion of n′ is a proper subterm, with no larger maximal length. This also handles a chain of variables saved from one another. The case of an input vₖ[F] u is covered by the vₖ case, regardless of u.

## Which type reaches the step?

Let e:Y have first reading ≃ r (C p) and use the main context. The open equation gives first reading ≃ s[N] id_N r p. The head calculation therefore ends at

    s[T] f u q.

Indeed p and vᵢ read with head p, and any exposed y also reads with head p by the lemma. The type of s fixes the number of eliminations. The free-head comparison gives T in the first reading equal to N, the first reading of f equivalent to id_N, and that of u equivalent to r, all comparisons using ≃. Since N is closed and finite, a compound T containing any free Zᵢ would have a copy of N as a proper subtree after substitution. It could not equal N. The only possibilities are literal N and one of the generated Zⱼ.

Suppose T = Zⱼ. In a separate copy of the history, choose x:Zⱼ, D fresh after the entire head calculation, and b:H D. Diagnose

    (f x)[D] b : D.

Only its **first reading** is compared with x[D] b. There x has type N. In the auxiliary syntax x has type Zⱼ and f x has type N. The auxiliary calculation translates to forward β steps in the first reading. If it stops at a saved y, the lemma exposes the head of its expansion by further weak head β steps. The result is a neutral application. Only now do we compare its code by βη confluence with the neutral code of x[D] b. The head must be x with exactly the two displayed eliminations.

For example, if n = vᵢ[D] u then n can be passed to a route, but its first reading p[D] u has head p even if u contains x. The auxiliary head of the diagnostic cannot be x at result D, and none of p, s, vᵢ or b can give that reading. Thus it is a y created by a Route step. Its recorded n:Zᵢ reads with head x and no eliminations by the lemma and the argument count. There are no further eliminations on y. Consequently i=j and the first type argument E reads as D, hence E is literally D. No older record can mention this fresh D.

At the instant of that Route step in the diagnostic, the new term therefore had the form

    Ctx[a y] : D,      a : D→Aⱼ,

where Ctx is the remaining stack with a hole of type Aⱼ. It consists solely of term and type applications, since no evaluation enters a binder. The new y was absent from a and Ctx. Leave precisely this y free in the first reading **from that instant on**. Apply the marked expansion lemma to this suffix with M={y}. Its final expression expands to the variable y itself. Only β steps are involved. It gives Ctx[a y] →* y in the ordinary typed calculus with that exception. This uses no change of a branch decision, since y was a neutral variable in the evaluator all along.

Write W for the first reading of Aⱼ. This type was fixed before D. The displayed reduction gives typed maps a:D→W and c′ = λw:W.Ctx[w] : W→D with c′(a y) →* y for fresh y. Other free variables may have types depending on D. Substitute D := W→W throughout, including in their types. With z = λw:W.(c′ w) w the term z (a z) reduces in a positive number of β steps to (c′ (a z)) (a z) and then back to z (a z). This contradicts strong normalization.

It follows that the step has **literal N** in the auxiliary syntax.

## Following the recursive argument

Start with e₀ = r c where c is the modified C p above. After obtaining s[N] f u q, discard the diagnostic copy of the history. Set the next expression to u c, retaining the main history. This is well typed since u:N→Y. Its first reading is again ≃ r (C p) by congruence. Each iteration maintains the same main context extended only by the stated records.

For every finite main history, expanding its variables in order leaves only p and s in the first free term context, and p, s, d₀, v₀ in the second. Indeed the claim is immediate for the empty history. Each vᵢ maps to a fixed earlier variable, and each y maps to applications of earlier expressions with an ordinary type argument. The operation templates leave no free names beyond these contexts. The type context in both cases contains only Y after expanding all Zᵢ. The diagnostic uses a separate extended context that is thrown away. Thus at any stage the first reading of c and C p have a common β reduct, irrespective of previously saved entries. The new u need only have first reading **code-convertible** to r, which follows by comparing the third argument after the free head s, counting the type code first. This suffices for the induction by congruence of untyped conversion.

In fact write eᵢ = tᵢ c, where t₀ = r and tᵢ₊₁ is the u just obtained. Let a bar denote the second reading. In one fixed open context with p, s, v₀ and d₀, the finite sequence of head steps at stage i gives

    t̄ᵢ input =βη s[N] f̄ᵢ t̄ᵢ₊₁ q̄ᵢ.

Here input is [the shadow term](../formal/FrontierResearch/FreshField/Term.lean) applied to p. The bar on c gives input up to administrative β steps. In particular, O fills **Z** in param[O] d₀ v₀ p. This term still begins with ΛA.λh:H A after the administrative steps. It does not set A to O. When the program is used at a type Aᵢ, that argument survives in the second reading with only the generated names inside it replaced by O. Since the template reinstates the two typed calls from j, this is exactly how the direct branch of [Fresh.mapped](../formal/FrontierResearch/FreshField/Term.lean) uses (d₀ x)[Aᵢ] h. All generated variables are expanded at each stage, so no earlier term changes when entries are added. The diagnostic introduced no variables into this context. One can choose fresh names in order from a fixed enumeration at each finite step. This produces a sequence of ordinary System F terms. No recursion operator is being defined in System F.

### From finite histories to the precise link

Write B(H,a) for the second expansion of a in a finite main history H. Read each Zᵢ as O, each vᵢ as v₀, and each recorded y as (d₀ n̄)[Ē] t̄ using the earlier entries only. Extending H preserves B(H,a) up to renaming for every old expression a. Induct on the added entries, then on a. The added name is absent from a and from every old record and template. The substitution argument in the marked expansion lemma therefore applies at every prefix.

Let db translate named terms to indices in the fixed context p=0, s=1, unused=2, v₀=3 and d₀=4, with Y at type index 0. It sends a binder to a new index 0 in its own list and shifts the older indices of that list. Renaming bound variables has no effect. Under a term binder, substitution shifts the replacing term's free term indices. Under a type binder it shifts the free type indices. Induction on the body gives exactly `Tm.put` and `Tm.putTy` for the two outer substitutions.

Follow the auxiliary steps in the second reading by **conversion**. This needs no evaluation choice for d₀. The two ordinary steps translate by `Conv.beta` and `Conv.betaTy`. At Supply the two expansions have the common form k̄[O] (λx:O.j̄ (d₀ x)) v₀ after administrative β steps, including the identity on the direct branch. At Route the common form is ā ((d₀ n̄)[Ē] t̄). Congruence under the templates and `Conv.app` and `Conv.inst` for the pending stack lift these conversions. Symmetry and transitivity compose them through each finite stage.

For the history Hᵢ at the start of stage i, put u(i) = db(B(Hᵢ,tᵢ)). Since R is closed, u(0) is `Algebra.foldAt R`. The second expansion of c converts to `Fresh.input`. Indeed the two extra term slots of `Algebra.under` move the free variables of `shadow` from 1 and 2 to 3 and 4, and the argument is p at 0. At the endpoint, the history retained for the next stage is Hᵢ₊₁. Any diagnostic used a separate copy. The recursive argument therefore translates to exactly u(i+1), unchanged by any later extensions. The head s has index 1 and the literal N is closed, so it equals its lift under Y. With f′ and q′ the translations of the two other arguments at that endpoint, the conversion is

    Conv (app (u i) Fresh.input) (Fresh.literalCall f′ (u (i+1)) q′).

These witnesses give `Fresh.link` at every i and hence `Fresh.Calls R`. This last construction from the law is an ordinary proof under review. The Lean theorem [Fresh.noCalls](../formal/FrontierResearch/FreshField/Calls.lean) rules out the sequence. The same file gives a typed example of a single link.

For clarity, here is how the checked contradiction works. Use the second reading in the [structural interpretation](../formal/FrontierResearch/Diagonal/Sound.lean). Interpret Y by the code for O. Give p, d₀ and v₀ bottom. Give s the [step](../formal/FrontierResearch/FreshField/Trace.lean) that on tag N returns grow of the recursive map applied to w, ignoring the other two arguments. Here w is the second reading of c. It is fixed across all iterations. The second readings have no other free term variables. The expansion of each history entry eliminates its fresh names.

Let zᵢ be the interpreted second reading of eᵢ. The initial value is `Fresh.root R`. Soundness for the finite reductions at every stage and the literal tag N give

    zᵢ = grow(zᵢ₊₁).

This contradicts `Fresh.noTrace`. To see why its hypothesis on the initial value holds, abstract the field type, the map d, v and p as in `Fresh.param`. Every type application inside this program is at a type variable. Thus it passes the policy requiring membership of w whenever the chosen type is N. Instantiate the outside variable at O ≠ N, with bottom inputs. This proves that w itself passes. Rigidity of N now admits arbitrary instantiations for the typed recursor. The empty-list test on the map always succeeds. The gate still tests the type tag. The [accessibility argument](../formal/FrontierResearch/Joins/Criterion.lean) makes the initial value accessible, excluding an infinite chain of its children.

## Extent of the claim

This uses an arbitrary closed recursor at **one fixed constructor**. It does not establish the general simulation proposed in #55, the sufficient target split in #62 or an exclusion at every constructor of N. The operating rules for Supply, Route, the two readings, head inversion and the construction of the sequence of conversions from the law are ordinary reasoning. The [Lean check](../formal/FrontierResearch/FreshField/Term.lean) restores the exact original constructor at the ordinary inputs and checks the shadow typing. [Trace.lean](../formal/FrontierResearch/FreshField/Trace.lean) proves admission, the step behavior and impossibility of the semantic sequence. [Calls.lean](../formal/FrontierResearch/FreshField/Calls.lean) derives this semantic sequence from an arbitrary sequence of the displayed conversions.
