# Changing the handler as a function of the child

13 December 2026 · 17-child-transform · [issue 50](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/50) · `codex/tlca-17-child-transform` · base `5782edf3641cb46838b91ddbb5c8b2648a416f23`

## Route before implementation

Start with the [reader and handler of issue 47](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/b6dc2e125a547758e3f9fd85111c8e32d5ca61f7/notes/positive-encoding.md) and [C021](../research/claims/C021.md). Keep the position type N fixed. Allow the handler supplied to the recursive call to use both the enclosing child and its actual argument. Try the two open equations. A success needs a separate check for the two maps of the [Mendler step](../sources/mendler.md).

1. Try marking the word supplied by a hidden reader differently for different children. Check the equations at a variable even if the closed cases pass. Include a change of carrier and a one-law example as controls.
2. For the direct constructor, separate the word and recursive call symbolically. Track where an arbitrary typed program could recover the head of a variable. Test a reader with an open tail at arbitrary type instances. Seek a left inverse on the **entire** handler and a stop value, without assuming a fixed adapter.
3. At a fresh hidden type, test that inverse on a constant reader returning an open word. Try to force one call of the handler to retain that word while its stop case uses the recursive input. Derive both word equations uniformly. Check the possibility of an extra uninhabited parameter before applying [C022](../research/claims/C022.md).
4. Formalize the stable endpoint and check boundary examples. Distinguish the ordinary argument, Lean declarations, and executable observations. Bounded failures are UNKNOWN.

The branch advanced by fast-forward to [deff940](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/deff940ad87dfbfa9c63485da4499af9533a0584) when issues 46 and 47 landed. That commit includes the six first-round proof modules unchanged. The initial plan targeted the direct handler. The same argument below also handles an arbitrary builder at the word type.

## Result

**Ordinary proof.** No successor in the family below satisfies both open case equations. The direct version fails the successor equation alone. The transformation and the word reader can each depend on the enclosing child, the call argument, the base and the original handler. There is no assumed flag, prefix, decoder or bound on instantiations. This extends parts 2 and 3 of [C040](../research/claims/C040.md) at reader type W. We do not vary that type in the exclusion. [Step 4](#4-how-general-can-the-supplied-call-be) also lets the call change its base and identifies the remaining head of an unrestricted call.

Use Church-style System F and open term and type βη. All the programs in the statement are closed. K(A) is the channel called J(W,A) in issue 47. Here J names the program that builds a handler.

```text
O = ∀B.B                   P(V) = ∀B.B→V     E = P(O)→O
W = ∀B.(B→B)→(B→B)→B→B
K(A) = ∀X.(X→A)→(X→W)→X→A
N = ∀A.A→K(A)→A

T : ∀A.N→A→K(A)→N→K(A)
d : ∀A.N→A→K(A)→N→W
J : ∀A.A→K(A)→K(A)
s n[A] b l = (J[A] b l)[N] (λx:N. x[A] b (T[A] n b l x)) (d[A] n b l) n

z : N                       h : E→(N→E)→N→E
h a f z     = a
h a f (s n) = f n
```

Here a:E, f:N→E and n:N are distinct variables. The reader `d[A] n b l` has type N→W. The direct version takes J[A] b l = l. In general J can discard, duplicate and repackage its inputs. For example if J returns the supplied call on the hidden child and T returns l, then s is the identity. The selector h a f t = f t passes the successor equation alone. Thus the distinction between one and two laws is necessary.

For G(X) = ∀B.B→(X→B)→B the exclusion also rules out a full [Mendler computation at G](../sources/stream.md) inducing such a successor. That computation must supply both the map X→N and the recursive call X→Y. For a constructor C:G(N)→N and a recursor R the required computation on a variable u:G(N) is

```text
R[Y] g (C u) = g[N] id_N (R[Y] g) u
g : ∀X.(X→N)→(X→Y)→G(X)→Y .
```

Take Y=E and `h a f = R[E] (ΛX.λj r v. v[E] a (λx:X. f (j x)))`. On the two injections into G(N) the map j becomes the identity. This forces the two case equations for z and s obtained by applying C to those injections. We do not use a converse.

There are three steps. A successful h would give a handler L that T converts back to k after specializing the child. A call to L must recover a fresh recursive answer. Testing T at a fresh hidden type then forces L to recover every open word at other inputs. Those two word equations contradict the [Lean endpoint](../formal/FrontierResearch/ChildTransform/Point.lean). The first two steps are ordinary arguments.

### Normal forms used below

We compare well-typed terms at a common type and context. Use β-normal forms expanded at the expected arrows and universals, up to renaming. At atomic result type a neutral head and its whole list of type and term arguments must match. We use [System F normalization](https://pauillac.inria.fr/~remy/mpri/cours-sf.pdf) and [untyped βη Church-Rosser, §4.2](https://courses.grainger.illinois.edu/cs522/sp2016/LectureNotesOnTheLambdaCalculus.pdf#page=28).

Here is why this comparison also suffices for [raw Conv](../formal/FrontierResearch/SystemF.lean). Forget argument annotations on term abstractions. Keep **both** kinds of application and abstraction as ordinary untyped ones with disjoint variable names. Encode types by variables, `arr S T` and `all (λB.S)`, with two fresh inert heads. Use names up to α, taking the two inert heads outside the finite derivation.

1. Encoding commutes with substitution of a type by induction on types and then terms. Variables give the substitution itself. At an arrow and an application use congruence. At either binder rename fresh, then substitute under the corresponding λ. A term binder's annotation is ignored on both sides. The same term induction for term substitution leaves all type codes fixed. This accounts for both β rules. Each η rule becomes untyped η because the fresh name remains absent. Congruence and equivalence are preserved.
2. Type codes are injective modulo untyped βη. They are β-normal. η-contraction preserves the head and argument count of a neutral application, since it can only occur inside an argument. Thus untyped confluence matches the outer variable, arr or all and equates the corresponding arguments. Recurse on the two subtypes for arr. For all apply the equal arguments to a fresh variable and recurse on the opened bodies.
3. Induct on the sum of the sizes of the two typed long forms, which encode to β-normal terms. At an arrow the two λ annotations are the same domain by typing. At a universal both forms start with type abstractions. Apply the encodings to the same fresh name, β-reduce and use the induction hypothesis on the bodies in the extended context. At an atomic result confluence matches the neutral head and equates corresponding arguments as in step 2. Starting with the head variable's type, read the spine in order. At each universal use step 2 to identify the instance and hence the remaining type. At each arrow compare the strictly smaller term arguments at that common domain by induction. This recovers the whole long form.

This argument requires typing only of the two endpoints. It does not assert confluence on arbitrary raw annotated terms.

## 1. Extract a handler that stops and can be undone

Use fresh A, b:A, k:K(A). Let c:N be the closed zero that returns its base. We will get an expression L:K(A) with only b,k and possibly p:P(O) free, besides A. Put F[A] b l = T[A] c b l c. For a fresh r:N→A and some type V and terms R₀:V→A, D₀:V→W, y₀:V in that context extended by r, we claim

```text
F[A] b L = k
L[V] R₀ D₀ y₀ = r c
```

The point of the second equation is that the same L must serve both uses. In particular L need not be one of the probes proposed in issue 47.

### Make the reader's head visible

Normalize `d[B] n u l x` in the context of distinct type variables B and D, n,x:N, u:B, l:K(B), and then open its word at D with j₀,j₁:D→D and e:D. While the head is j₀ or j₁, record its index and continue on its only argument. The body strictly decreases in size. Write π for this finite string, possibly empty. The remaining head at D is e, n or x. Neither u nor l can head a term of type D. In the e case the word is just π. Otherwise abstract the residual body over D,j₀,j₁,e as a word and then over B,n,u,l,x as a program Δ of the type of d. In particular the residual body starts with n or x applied to **at least** a type and two terms. This last fact concerns the body before any specialization.

Work temporarily with a fresh type C and symbols

```text
i:C
q:∀B.B→K(B)→C→B
δ:∀B.B→K(B)→C→W .
```

With π acting by prefixing, define the following macro and substitution `(*)`.

```text
D(B,u,l) y = π (δ[B] u l y)                 or the closed word π in the e case
S[B] u l   = (J[B] u l)[C] (q[B] u l) D(B,u,l) i

C ↦ N             i ↦ n
q[B] u l y ↦ y[B] u (T[B] n u l y)
δ[B] u l y ↦ Δ[B] n u l y                  (unused in the e case)
```

The last two rows abbreviate substitutions of polymorphic abstractions. Prefixing means wrapping a word body in exactly the recorded applications, outermost first. By induction on the number removed this reconstructs the original body, including every nested occurrence inside the residual. Then S becomes s n. The symbols are free variables during the symbolic reductions.

### Locate the recovered head

For p:P(O) and a fresh Z, head-reduce `(h a f S p)[Z]`. After `(*)` the answer is `(f n p)[Z]`. Its symbolic head must already be f. Extract its first argument M **at this point**, retaining p and Z. Matching the spines after `(*)` gives `M* = n`. Now head-reduce `M[A] b k` with A fresh also for Z, and with fresh b,k. After `(*)` this is `n[A] b k`. Throughout these comparisons C,A,Z are distinct type variables. The substitution `(*)` leaves Z untouched. The symbolic head must now be

```text
q[A] u l i .
```

In this display the last argument need only reduce to i. We give details, since a reader can instantiate an open word at A itself.

* In these two head computations we are outside all local binders. The ambient symbols are i,q,δ,a,f,p, with b,k available in the second computation. Use induction on the number of syntax nodes in a β-normal argument y:C. It is i or a neutral headed by a,f,p,q,δ. Neither b nor k can return C. After `(*)` each such y stays neutral. For q this follows by inspecting its strictly smaller C argument. For δ it follows from the residual n or x head and the same inspection. For either symbol the C argument is a proper subterm before substitution. Since its image has variable head, applying it cannot erase that head. Thus y becomes n itself only for i. All other possibilities retain eliminations. In particular a q or δ head at Z cannot give the required f spine. Even if its C argument starts with f, it already uses f to obtain N and then adds eliminations. A direct a, p, b, k or f head never changes. This exhausts symbolic head forms at Z and A independently of the contexts used by h. All its local binders on the head path have been consumed. Normalizing arguments cannot change a variable head.
* At A, a q head can give the exact n spine only on i, at instance A with no extra eliminations. The same spine length test on a δ head would require its word instance D to be A, with residual head n, or x supplied with i. Indeed the residual head had at least three eliminations before specialization, and a residual of exactly that length has result its first type argument, necessarily D.
* In this last possibility the residual handler argument of type K(D) would have to become k. Open that argument at a fresh Y with inputs g:Y→D, m:Y→W, y:Y. Its β-normal body at D has head n,x,j₀,j₁,e,g or m. The original u,l have result B distinct from D. The n,x,g,m heads stay neutral and cannot be k. The replacements for j₀,j₁ and e have types A→A, A→A and A outside Y. A β-normal endomorphism at the atom A either returns its argument or has a fixed neutral head with a fixed first type argument if headed by k. Substitution at an atom makes no new β-redex. In the identity case descend through the strictly smaller D argument. A fixed k head cannot have the fresh first type argument Y. The same holds for the replacement of e. Thus the body cannot become `k[Y] g m y`. This rules out δ even if d depends on u,l.

### Keep the same invocation

Here is a precise way to track copies. Use ordinary weak head β-reduction, with S written as a macro until needed on the head spine. No step descends under a binder or into an argument. At the atomic result Z or A any such S must be saturated through its base and handler. On the j-th expansion of S[Bⱼ] uⱼ lⱼ introduce two **new free variables**

```text
rⱼ : C→Bⱼ              tⱼ : C→W
```

and use the expression

```text
(J[Bⱼ] uⱼ lⱼ)[C] rⱼ (λy:C.π(tⱼ y)) i .
```

Use the constant π reader instead in the e case. Keep the definitions rⱼ ↦ q[Bⱼ] uⱼ lⱼ and tⱼ ↦ δ[Bⱼ] uⱼ lⱼ. They only mention earlier names. They are neutral even when uⱼ or lⱼ is a redex.

Maintain the following invariant. Each stored expression is typed in the ambient context at its creation, including only earlier extra names. Extend this context by weakening, never by substituting for its variables. Rename every local term or type binder away from that context, including all names in stored expressions. This is possible at each finite step. Head reduction substitutes only for such local binders. Thus it commutes with expansion of the stored definitions, even when passing their variables under local binders.

Decode by expanding the remaining S macros and substituting definitions from latest to earliest. Induct on the steps. For an ordinary β-step the invariant and capture avoidance give the same β-step after decoding. For a macro step, unfold S as `ΛB.λu.λl.(J[B] u l)[C] (q[B] u l) D(B,u,l) i`. The decoded step contracts exactly these three outer binders. J is still an application on the right. Every later step inside J is an ordinary step until another macro appears on the head spine. Each symbolic step therefore gives a nonempty reduction, so normalization gives termination. A free head rⱼ or tⱼ decodes to a neutral with exactly the stored arguments in front of its current arguments. Later copying can apply such a variable but cannot β-reduce it. All the types and terms in the definitions were recorded in the ambient context, so no subsequent binder substitution acts on them.

Use this procedure in both head computations, passing the unnormalized M with its definitions into the second. Its endpoint must have head rⱼ for some j by the preceding classification. Only these variables decode to a q head. Continue head reduction on its C argument, which must reach i. Indeed its decoded normal form is i and no other symbolic head decodes to i. Thus the endpoint is rⱼ i. The instance Bⱼ must be A already before `(*)`. An arrow or universal stays compound, C becomes N, and any other variable, in particular Z, stays itself. In particular j occurred during the second computation. That expansion had no further elimination above it since its result A is atomic.

Decode the suffix starting at that expansion, **leaving rⱼ,tⱼ free**. This still decodes each later step to β-steps by the same induction. The earlier arguments u,l at j cannot contain these fresh names. We have a reduction

```text
(J[A] u l)[C] rⱼ (λy:C.π(tⱼ y)) i   →*   rⱼ i .
```

Now substitute a constant empty word for tⱼ, leaving rⱼ as a variable. Substitution preserves the conversion to the endpoint rⱼ i by congruence and β. We need only that conversion. There is no requirement that a strategy still take the same steps when new redexes appear. This gives a constant reader for the closed word o = π applied to the empty word. In the e case the reader was already constant. On the other hand, decoding the endpoint **including** the definition of rⱼ and applying `(*)` gives `n[A] u* (T[A] n u* l* n)`. The spine comparison gives `u* = b` and `T[A] n b l* n = k`.

Apply `(*)` also to the constant-reader reduction. In both comparisons specialize n to c, Z to any closed type and a,f to closed inhabitants. E is inhabited by `λp:P(O).p[I] id_I` with I = ∀B.B→B. A constant function supplies f. Write L for the resulting `l*` and r for rⱼ. This gives

```text
F[A] b L = k
(J[A] b L)[N] r (λ_:N.o) c = r c .
```

### Remove the builder

For the direct case these already give the claim with V=N. For general J, normalize the macro body `S[B] u l` at fresh B,u,l before `(*)`. There are no free variables in J. A β-normal term of atomic type has no outer abstraction. Follow the function or type-application spine to the left. By typing, an abstraction there would be a β-redex, so the spine ends at a variable in the ambient context. At B the possibilities are u, l, q or δ because i:C has no eliminations and C differs from B.

For any β-normal term of type C in this context, induct on its size. The only possible heads are i, q and δ. The first goes to n. At q the argument of type C is a strictly smaller term in the same context and hence goes to a neutral headed by n. After `(*)` q applies that term to further arguments. At δ the residual body starts with n or applies its own smaller C argument, which again has head n after substitution. Neither step can erase the head. This induction only follows a C argument of a head application, never an argument under a new binder. Nested terms under binders in the other arguments cannot change a neutral head. Thus a q or δ head at B gives a term headed by n under `(*)`.

This is the only use of the zero equation. A head n would make s applied to bottom equal bottom in the [raw model](../formal/FrontierResearch/Stream/Raw.lean). Indeed substitute bottom for n and any closed values for B,u,l. The head is empty after every elimination. In fact it suffices to test the greatest values. This contradicts Raw.live, which uses both equations. The head u gives s constantly equal to c by abstraction, contradicting the successor equation on a variable. The [Lean head tests](../formal/FrontierResearch/ChildTransform/Head.lean) prove these two exclusions directly for arbitrary raw conversion. So the head is l.

Equivalently, normalize `(J[B] u l)[C] g (λy.π(t y)) i` with fresh g:C→B and t:C→W. Substituting the neutral partial applications of q,δ for g,t creates no β-redex, so this head also has to be l. Specialize C to N, i to c, g to r and t to the constant empty word, and B,u to A,b. The head l survives, and there are exactly four arguments since the result is atomic A. Substituting L for l in that spine gives the claimed V,R₀,D₀,y₀. They may use r.

## 2. Force a word case operation

Let f:W→A be fresh and set `k_f[Y] g m y = f (m y)`. Write L(f) for L with k replaced by k_f. We will find words z₀ in context p alone and v in context p,w:W such that

```text
L(f)[N] (λ_:N.b) (λ_:N.z₀) c = b
L(f)[N] (λ_:N.b) (λ_:N.v)  c = f w .
```

The words are independent of A,b,f. Testing a closed word in place of w would lose the result.

### Tests on open terms

Use unary sets or binary relations of typed terms in fixed ambient contexts, modulo βη. An assignment for a type variable consists of an ambient type and a set, or a pair of ambient types and a relation. Interpret arrows by preservation on all admitted inputs. Interpret a universal by testing every allowed assignment. We may restrict the assignments at selected **atomic** types. At compound types allow every candidate containing the required inert terms described below. In the binary case classify by the left type, and include every pair with inert left side.

Inert terms stay inert after further eliminations. Thus the arrow and universal interpretations always contain them. These tests respect typing for terms whose type and term variables are given allowed assignments and related terms. Indeed substitution of a type into the test gives the test at its interpreted assignment by structural induction, renaming fresh binders. A variable instance uses its assigned choice. A compound instance uses the just-proved inert property. Application and instantiation now use the defining conditions. Both abstractions follow by extending the assignment and using β. This is an induction on typing, without a parametricity equation or any restriction on the syntax of instances.

### Turn the first call into a stop word

Use the left context A,b,k,p,r from the end of step 1 and the right context A,b,f,p. Allow all binary choices containing pairs with left head p. At A,A use the relation requiring only that left r c implies right b. Then b corresponds to b, p to p and k to k_f, because every result with head k differs from r c.

At V,N choose the relation that allows any right input when the left input equals y₀ or is headed by p. This relates y₀ to c. It relates R₀ to the constant b, regardless of R₀. For the word reader use a separate assignment in the same test. Specialize A to N, b to c, k to the constantly c handler, r to the constant c function and keep p. Use the total relation at A,N. Every variable in the left context then corresponds to its specialization. Denote specialization by a prime. By typing, D₀ corresponds to D₀′ and y₀ to y₀′ at their interpreted types. Every left input t permitted above corresponds to y₀′ at the interpreted V, either by that comparison or by inertness. Hence D₀ t corresponds at W to the **same** word z₀ = D₀′ y₀′ in context p alone. This proves the required comparison of D₀ with the constant z₀. Applying typing to L at V,N now transfers its answer r c to b on the right.

### Find a second call at X

Take a fresh type X and variables x:X,w:W. In the context of A,b,k,p,w,X,x put

```text
goal = k[X] (λ_:X.b) (λ_:X.w) x .
```

For the unary test take every assignment containing the neutrals headed by p or w, including their further eliminations. Give A the set of all terms of type A except goal. It contains b. The constant base, constant word and x in the displayed test of goal are admitted at X with the total set there. In particular w passes W because all its instances are inert. If L passed K(A), typing F and the first equation of step 1 would make k pass, contradicting goal. Thus for some type Y, allowed set S at Y and terms R:Y→A, D:Y→W, y:Y we have

```text
y ∈ S           R t ≠ goal and D t passes W for all t ∈ S
L[Y] R D y = goal .
```

Necessarily Y is literally X. Suppose otherwise. Remove only assignments whose ambient type **equals** X. Keep all compound choices, even those whose types contain X. In particular Y,S is still allowed. The body of W after its binder uses only arrows and its bound variable. At each retained instance the test on that body is unchanged. Hence D still passes on S, and the test at A and the membership of y have not changed either.

Now k passes K(A). For any retained first instance V and any inputs, the neutral `k[V] g m t` can equal goal only if V=X, by matching the first type argument. This option was removed. The inert p passes P(O) and b passes A. The typing induction applied to L thus gives membership at K(A) for this reduced set of choices. Test it at Y,S and R,D,y. It cannot return goal, a contradiction.

### Transfer the word at that call

Take infinitely many fresh type variables B. For **each** B add its own j₀,j₁:B→B and infinitely many fresh eᵢ:B to the left context. Add the same families to the right context A,b,p,w,f:W→A, where b:A and p:P(O) as before. We suppress the B index. These contexts are sets of available variable names. A term belongs if typed in some finite subcontext, and equality is tested in a finite common enlargement. Weakening makes this independent of that choice. Each application of the typing induction uses a finite derivation over such a restriction. An input to an arrow test may enlarge the restriction again. For this binary test take as inert left terms the neutrals headed by p, or by w whose first type argument lies **outside** this family, and their further eliminations. Use the following exceptions to unrestricted choices.

* At each such left B allow only that same right B. Require that if the left term is one of the following terms, the right one is the very same term.
  ```text
  eᵢ      j₀ eᵢ      j₁ eᵢ      w[B] j₀ j₁ e₀
  ```
  There is no condition on other terms. This relation contains the inert pairs. The two j's and each eᵢ are related to themselves. Also w passes W against itself. Indeed at B, to produce the last displayed term on the left the two function inputs must be j₀,j₁ and the seed e₀. On the right each function must agree with its respective j on every eᵢ. Choose an eᵢ fresh for the function, abstract it and use η. At any left instance outside the family the result headed by w is inert.
* At left X allow only right N with relation `R t ≠ goal` on the left argument t and no condition on the right. This relates y to c. It contains all required inert pairs even in the enlarged context. In fact the normal body of R on a variable of atomic type X either ignores it, in which case use R y ≠ goal, or keeps an occurrence. Substituting a neutral for that variable creates no β-redex. The only subterm of atomic type X in the long form of goal is the bare x. No inert term of type X is x.

Use the candidate at A,A requiring only that left goal forces right f w. It contains every inert pair. The following comparisons hold.

1. The b's correspond and p is inert. To check k,k_f at K take **any** allowed assignment Y,Y′ and **any** three pairs of related arguments g,g′, m,m′ and t,t′. Unless k[Y] g m t equals goal there is no condition to prove. In the equality case the neutral spine forces Y=X, g=λ_:X.b, m=λ_:X.w, t=x. The policy forces Y′=N. Apply m,m′ to t,t′. The left word is w. Choose a B and its variables fresh for the resulting right word. Testing there on j₀,j₁,e₀ forces that word to give `w[B] j₀ j₁ e₀`. Abstract over all four arguments and use η. The right word is w, so the right result is f w. A single fixed B would not justify this freshness step for arbitrary readers.
2. R corresponds to the constant b by the definition at X.
3. D corresponds to a constant word v. To construct v temporarily also allow the total relation at X,N. Apply binary typing to D in its **original** context. On the left use the identity substitution. On the right replace X by N and x by c. Replace A by N, b by c and k by the handler constantly c. Keep p and w. Use the total relations for both pairs A,N and X,N. This is a valid assignment since k now returns to a total relation. For each t independently, apply the resulting related functions to t and c. The total relation permits this pair for **every** t. It need not identify any two left results. The right word v is that fixed specialized D at c, with only w,p free. The type W is closed, so this W comparison is independent of the assignments to A and X. Removing the extra choice at the binder of W preserves the comparison, since each retained instance still uses exactly the same arrow test on its body. Hence D corresponds to the constant v on all required inputs.

Apply typing to L using the original restricted binary test, at the X,N choice with R,D,y on the left and the two constants and c on the right. Since the left result is goal, the right result is f w as claimed. This conclusion is an equality of open terms. The fresh test names occur on neither side.

## 3. The contradiction at W

Keep p in the context. Use the following programs, specializing the result A to W.

```text
push w  = v
H b f u = L(f)[N] (λ_:N.b) (λ_:N.u) c
```

The two transfers give H b f z₀ = b and H b f (push w) = f w. These are exactly the hypotheses of [noWordCases](../formal/FrontierResearch/ChildTransform/Point.lean) in context p:P(O). They are impossible. This completes the ordinary proof. There is no need to find a closed term of type P(O).

The Lean endpoint allows **any** extra term context Γ and any closed carrier from the grammar of C022. It uses the carrier itself as answer. At bottom values for Γ, the second equation with the identity branch makes the step reflect the full binary test. By [strictOfReflects](../formal/FrontierResearch/ChildTransform/Point.lean) any typed endomorphism reflecting that test preserves bottom. Indeed, iterate the operation that masks the input, applies the endomorphism and reads its private slice. Two stages have equal rows. Restore the missing default comparisons with the reduced policy, then descend by reflection to compare bottom with a positive stage. The empty response forces the step on bottom to be empty. Both equations together contradict this by monotonicity, using bottom as base and the greatest value as branch. The proof works even when Γ has no closing substitution.

## 4. How general can the supplied call be?

There is a stronger necessary condition. Replace `λx:N. x[A] b (T[A] n b l x)` in the statement by **any** `Q[A] n b l` for closed

```text
Q : ∀A.N→A→K(A)→N→A .
```

If both cases hold, the β-normal form of `Q[B] n u l x` on fresh variables must start with **l**. For direct J this is necessary for the successor equation alone. In particular, changing the base of the recursive call as well as its handler cannot help. This also covers a call headed by n in place of x, or by a child instantiated at a compound result type.

Here are the changes to the proof. At the atom B the only possible heads are u, n, x and l.

* The u case is exactly the constant call `λ_:N.u`. Use it directly in S, omitting q. There is then no source for the required n spine, since the residual δ was excluded independently of q. The induction on C arguments simply omits the q case.
* In the n and x cases keep q, replacing its definition under `(*)` by `q[B] u l y ↦ Q[B] n u l y`. The head analysis is unchanged up to the length test. Either n is applied to at least three arguments or y, a neutral after substitution, gets at least three more. No such head can produce the exact f spine. To produce `n[A] b k`, the normalized body of Q must have exactly three eliminations, so its first instance is B. The instance of q must therefore be A with no further eliminations. For head x, its C argument must reduce to i. For head n, **any** C argument is possible. The reader argument excluding δ still works since every C argument under `(*)` remains neutral with head distinct from k.

Thus in these last two cases the only bodies still to exclude are

```text
n[B] (U[B] n u l x) (T[B] n u l x)
x[B] (U[B] n u l x) (T[B] n u l x)
```

with U of the same type as Q and T as in the main statement. This notation just abstracts the two argument subterms over the indicated variables.

In the tracking argument stop at `rⱼ y` without reducing y. Keep the same arguments u,l recorded at the invocation. The decoded endpoint now gives `T[A] n u* l* y* = k`. The bare y may mention the fresh names of this invocation. We must keep its **fully decoded** version in this equation.

For any type D put `Pₚ(D) = p[I] id_I [D]`, with I as in step 1. Specialize n to Pₚ(N), a to Pₚ(E) and f to Pₚ(N→E). Close Z as before. Write U₀,L,Y₀ for the resulting `u*,l*,y*`. All have only A,b,k,p available. The image Y₀ has neutral head p. Indeed, in the earlier induction every head i,a,f,p now gives a p head directly. A q or δ head either starts at the specialized n or applies a smaller C argument to further inputs. Thus

```text
T[A] Pₚ(N) U₀ L Y₀ = k .
```

In the **other** decoding, leave rⱼ,tⱼ free and use the constant reader as before. Replace rⱼ by `λ_:N.r c` after specializing C to N. The endpoint becomes r c regardless of the argument. The left side is

```text
(J[A] U₀ L)[N] (λ_:N.r c) (λ_:N.o) Pₚ(N) .
```

The earlier arguments U₀,L do not contain rⱼ,tⱼ. This is why the two decodings retain exactly the same L. Removing the builder still gives `L[V] R₀ D₀ y₀ = r c`. Indeed the open macro with head q or δ would still have head n after `(*)` in context B,u,l,n, and head u is still constant. For the surviving l head, specialize u to U₀ before substituting L for l. In the direct case removal needs no head test.

Only the unary contradiction in step 2 needs adjustment. The p-headed inputs Pₚ(N) and Y₀ pass their tests by inertness. U₀ passes at A because it cannot equal goal, whose normal form contains the fresh x:X. If L passed, typing T would again make k pass. The two transfers and the word contradiction now apply unchanged.

With unrestricted J the remaining question for an l head is equivalent to asking for **any** successor at N satisfying both equations. In one direction the displayed family already gives a successor. In the other, any successful s must have l head in `s n[B] u l` by the two Lean head exclusions. Use `Q[B] n u l x = s n[B] u l`, let J return the supplied call on its hidden argument and take any constant reader. The resulting successor equals s by βη. This does not construct a successful s.

## Examples and limits

The [program checks](../experiments/child-transform/check.py) use two ways of recording a bit. The bit is true when both n and x take the zero branch of the test `t[Bool] true (ΛY.λg m y.false)`. Either child can change it. The transformation hands l a reader that packs each word together with the bit. The outer reader returns stop. The case operation on t uses `t[E] a` and a handler returning f applied to a reconstruction of t. The reconstruction runs t at A,b with a probe in place of k. On stop the probe calls its recursive argument. Otherwise it passes k the supplied reader with each code unpacked. This is the same design as the [first adapter](positive-encoding.md), except the code now depends on the child. Both examples also test a builder that passes the word as the hidden child, the identity as reader and the original call result as a constant.

* **Changed type.** Use V = ∀B.B→(W→Bool→B)→B. Take the two injections for stop and pack. Project the word by applying a code at W with default nil and branch `λw t.w`. Unpacking a marked input returns the original word even when the bit is unknown. Both open equations hold, with s:N→N(V). This is outside the theorem.
* **Same type.** Use nil as stop. Pack w as L(L w) or L(R w) according to the bit, with the outer L outside the Boolean choice. Test emptiness by a fold. Drop the two letters with two applications of the pair fold of issue 47. Zero and three sample children pass, including the zero child. In the other two the reader is constant at nil or L(R nil). Replacing the constant with a free word fails. So does a free child. The two drops compute on closed prefixes but leave a fold on an open input.
* **Read a word at A.** A separate attempt reaches `n[A] b` through the word. The remaining handler is `ΛY.λg m y.g y` instead of k. Another reader has a fixed left prefix and a neutral tail that uses all four inputs, including l. The prefix test succeeds and the open successor equation fails.
* **Arbitrary call.** Use an outer handler that follows its call once to recover the child. With direct J this fails on a variable for four supplied calls. They return the base, run x with a changed base and handler, run n with a changed handler, or run x at A→A then apply the result to b. The separate representation in step 4 returns an arbitrary open v:N→N unchanged. This checks only that representation.
* **Recursion.** At fixed N take `C p = p[N] c s`. Try to implement `R[Y] g t` by running t at Y. At zero call g at O with the two eliminations from O and the zero injection. At a successor use the recovered child as a constant map and pass the supplied recursive call. This is typed. On a variable p:G(N), the left side `R[Y] g (C p)` is headed by p. The required `g[N] id_N (R[Y] g) p` is headed by g. The two injections fail separately too. The zero instance uses O rather than N. For the open successor a constant map cannot be the identity on a fresh argument.

The [verification record](../results/child-transform/README.md) separates these concrete checks from the Lean results and the ordinary proof. No successful equal-carrier program or local P retraction was found. The remaining question at N is whether a call headed by l can work. Even for direct J, can such a call transmit an entire handler through the new l invocation and still allow the stop case? The [original question](../research/problem.md) quantifies over other representations as well.
