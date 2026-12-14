# A reply which computes the whole lower reader

14 December 2026 · 17-AV · [Issue 77](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/77) · [Base 5125b9b](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/5125b9b69063ab4852b02bfcd27040b4bb3d8eaa)

**No.** A typed reply can return exactly the lower reader in a permitted environment. The modified constructor recovers its open input and satisfies the open iterator law. The later [test of its whole function argument](reply-functions.md) rules out full recursion for this replacement.

## Question and route

Keep the constructor of [#73](live-package.md) except for the reply at the indirect occurrence of n[D]. Does the [test of #76](layered.md) always distinguish the lower interpretation of a typed reply from read? The old proof used a factorization through a single value of A on constant packages. We refute this extension by assembling a function point by point through A.

First test the reply λq.q[D] id id l on constant packages. Check the actual tag separately. Then use the second input of L to implement evaluation and abstraction in one operation. Check every type in the open context and compute the reply on **arbitrary closed semantic inputs**. Verify recovery and iteration separately. This only tests the proposed universal inequality. It cannot witness the full open law.

## A typed replacement

Use P B = ∀Z.Z→B, K B = ∀X.(X→B)→P X→B, L B = P B→(K B→B)→B, Q A = ∀E.(E→A)→(A→E)→L E→A and H A = Q A→A. Write c y = ΛZ.λz:Z.y for a constant reader and id for identity at the indicated type.

At the private choice D take the lower predicate A to be accessible trees and D to be A→A. At a second type E we shall use the same lower predicate as D, with tag zero. The **syntax** still treats A, D and E as independent type variables. For any type variable J with maps u:J→A and v:A→J and operation j:L J, use the following two typed expressions.

    tab_J(t:A→A) = j (c (v o)) (λk:K J. v (t (u (k[J] id (c (v o))))))
    get_J(y:J,x:A) = u (j (c (v x)) (λk:K J. y))

Here o:A is a dummy input. It is convenient to produce it from p:P N by o = (p[Z] z)[A] h, where z:Z and h:H A are already in scope. Its lower value is bottom. In a context containing both triples define

    move_IJ(y:I) = tab_J (λx:A. get_I(y,x)).

In the request we have a:D→A, b:A→D and l:L D. Use this as the D triple. For q:Q D replace the reply body by

    tab_D (λx:A. h (ΛE.λu:E→A.λv:A→E.λj:L E.
        get_D(q[E] (λy:E.move_ED(y)) (λy:D.move_DE(y))
                         (λr:P E.λs:K E→E.v o), x))).

The E triple is u,v,j. After the two maps, q[E] has type L E→D. Its final argument has type L E, so the body v o returns E. The [checked term](../formal/FrontierResearch/ReplyRange/Terms.lean) uses x as the unused default in the two inner moves and (p[A] x)[A] h for the final dummy. Both dummy computations involving p give bottom. Neither the child n nor an equality of the two type variables is used in this reply.

## Lower values

All applications in this calculation are graph application. At D use the lower maps

    a(y) = y ⊥                    b(x) = λ_.x
    k_y = Λ_.λ_ _. y              l(r,s) = λx. s(k_{b(x)}) (a(r[0] ⊥))
    h(q') = q'[0] a b l.

The two 0s are lower tags. For h choose the candidate D at tag zero. For r choose any candidate and use its bottom. For each closed x in A, b(x) belongs to D, so the constant iterator k_{b(x)} passes K D. Thus s(k_{b(x)}) belongs to D and takes a(r[0] ⊥) in A to a value in A. This proves the lower typing of l. The lower typing of h follows from the Q A clause. All these abstractions depend on finite evidence for each output token.

For any closed semantic x, y and t, even outside the predicates, calculate

    get(y,x) = a (λ_. y (a (b x))) = y x
    tab(t) x = b (t (a (b x))) (a (b ⊥)) = t x.

Consequently both moves are the graph identity by η. Since b ⊥ = ⊥ by η, the last argument of q[E] is bottom. The result of the replacement reply on q is

    λx. (q[0] id id ⊥) x = q[0] id id ⊥ = read(q).

This calculation matters on untyped q too. Merely returning x on constant packages would be weaker. The simpler reply λq.q[D] id id l does that, but a package returning its tag distinguishes the private index 1 from 0.

## Boundary

The [earlier proof](layered.md) remains valid for its original reply. This calculation defeats the universal extension of the lower inequality alone. To refute upper admission one would have to show failure for every choice at k[N] that could prove passage, and the full recursion equation is a further question.

At the original private hit a whole class of replies is still excluded. Let T be any lower predicate with a name and D = T→trees. Suppose b:T→D is fixed and the reply sends each passing constant c(z) into the image of b on T. Define z(x) = grow (b(x) x). This z passes D. No b(y) for a passing y can equal z, since then z(y) would be its own child. The reader returns z on c(z), which distinguishes it from the reply. This includes **every well-typed body b u**, even if u uses q repeatedly. [Boundary](../formal/FrontierResearch/ReplyRange/Boundary.lean) checks this direct range argument.

The replacement uses the larger domain A→A in its last application of tab. It is natural to test a probe for that function type, so that the new D consists of maps from A→A to trees. The typed function passed to tab could then be treated as a single argument. The [new proof of admission](reply-functions.md#passing-the-actual-constructor) uses an extra arrow to prevent marker collisions even for a constant input type.

## Checks

- [Terms](../formal/FrontierResearch/ReplyRange/Terms.lean) checks the replacement at H D and the whole constructor at P N→N, with open recovery and iteration.
- [Operations](../formal/FrontierResearch/ReplyRange/Operations.lean) checks the lower maps and the choice of h. [Calculation](../formal/FrontierResearch/ReplyRange/Calculation.lean) proves both moves give the identity on all closed graph values.
- [Witness](../formal/FrontierResearch/ReplyRange/Witness.lean) proves equality to read as a graph value. It uses the private choice for the description A given by variable zero. The initial assignment sends every free variable to trees. Choose the alternate closed tag with lower index zero for the earlier variables. These choices are permitted by [free](../formal/FrontierResearch/Layered/Admission.lean). The lower inputs p and n are both bottom, as are all unused term slots. The hit at index one fails the upper diagnostic test for **every closed upper handler**. This is the local test at the call. It does not establish failure of the whole output under every policy.
- The simpler tag comparison above is an ordinary control. The semantic operations chosen here need no definable System F implementations. The modified reply, constructor, decoder and iterator are typed System F terms.
