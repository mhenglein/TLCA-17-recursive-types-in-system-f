# A reply using a locally bound type

14 December 2026 · 17-AV · [Issue 81](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/81) · [Base d0fae3e](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d0fae3e8468269c36d2384ca09d196db6456e4a6)

**One typed reply defeats the three sufficient tests of [#80](reply-finite.md) at every choice of the hidden domain. Its constructor still has no full recursor.** To see the difference, compare two packages on the first function they receive. Constant functions hide the difference. The identity reveals it.

## Statement and example

Keep the [constructor Cₘ, context ΓD and types](reply-functions.md#statement) for P X = ∀Z.Z→X. In particular, l' : L D and q : Q D, where

    K D = ∀X.(X→D)→P X→D             L D = P D→(K D→D)→D
    Q D = ∀J.(J→D)→(D→J)→L J→D       H D = Q D→D.

Use the following reply m : H D.

    u(q)     = q[D] id id l'
    r(q)[J] z = q[J] (λ_:J.u(q)) (λ_:D.z) (λ_:P J.λ_:K J→J.z)
    m(q)     = l' (r(q)) (λ_:K D.u(q)).

The first argument of l' has type P D. The bound type J is local to that argument. Inside the two binders of r, q has term index one and D has type index one. [Term](../formal/FrontierResearch/ReplyArguments/Term.lean) checks the shifts, typing and the two open equations for recovery and iteration. This reply fails the earlier syntactic test.

For this m no closed typed R satisfies the open equation

    R[Y] s (Cₘ p) =βη s[N] id (R[Y] s) p

with Y, s and p free. Only the reply changed from #80. We first show why the previous sufficient conditions cannot establish this, then prove it using the same sample on two different inputs.

## A necessary condition for any reply

Use [the two interpretations](layered.md#interpretation). Write d for a description naming the lower predicate of A, t for a description naming S and t⁺ for the description of S→trees. A hit has lower D named by t⁺ and tag of D equal to 1. A [sample](../formal/FrontierResearch/Layered/Admission.lean) h is a closed, nonbottom graph value that passes H D at every private choice D = S→trees. For a fixed h write Copies(m,h,d,t) if there exist descriptions for B,Z and a passing lower environment at this hit where the graph value of m equals h.

For **every** typed reply in this constructor, a full recursor implies

    for each sample h, there exists d such that
      for every t with d ≠ t⁺, Copies(m,h,d,t).

The inequality compares **descriptions**. It keeps the direct call from hitting the marker. The choice d can depend on h. The witnesses for Copies can depend on t. Equality here concerns the whole graph value. It is never used to infer βη conversion.

Indeed, if the condition fails for h, choose for each d a t with d ≠ t⁺ and no such copy. These choices give precisely the targets and inequalities required by the [constructor exclusion](../formal/FrontierResearch/Layered/Exclusion.lean). The indirect call copies the actual lower reply, so it differs from h on every hit. The recorded open step then contradicts the law. This argument uses classical choice. [Necessary](../formal/FrontierResearch/ReplyArguments/Necessary.lean) proves the implication. It supplies no converse.

## One environment defeats all three tests

Recall the [sample F](reply-finite.md#one-handler-for-every-finite-set). Its output F(q)(x) is a marked tree node with child i equal to q[i] id id ⊥ x. Here i stands for a lower tag. Each child ignores an extra argument. The graph operation also acts on arbitrary closed tag arguments.

Fix **any** d and t. Give D tag 1, the other type variables tag 0 and every term variable except l' bottom. Interpret l' by the operation

    l'(r,s)(x) = a marked node whose child i is r[i] ⊥ x.

This passes L D. For any passing r and x in S, use the bottom predicate at the bound type of r and supply bottom there. Then r[i] ⊥ belongs to D and its value at x is an accessible tree. Each output token of the node needs only finite input evidence. [Operation](../formal/FrontierResearch/ReplyArguments/Operation.lean) checks closure and the entire environment.

In this environment m(q) = F(q) whenever the closed graph package q ignores its three term arguments at every closed tag. Indeed both expressions produce the same node, including on arbitrary closed arguments to the child function. The package may still depend on its tag.

* For a constant package c(w) both give the function x ↦ grow(w x). At the bottom package the node has a marker, so m is nonstrict. A [range bound](reply-growth.md#two-sufficient-conditions) on passing constants would transfer to F and contradict the diagonal argument there.
* Given any finite list of tags, choose j larger than or equal to every listed index. The pulse of #80 demands token j and gives a ground point after four further arguments. It agrees with bottom on the list but changes child j+1 at x = ⊥. Both packages ignore their three term arguments. Hence m has no such finite list.

[Failure](../formal/FrontierResearch/ReplyArguments/Failure.lean) proves these failures **together**, even when d = t⁺. In particular choosing t after d cannot restore the earlier disjunction.

## Two packages separate the reply in every environment

For a closed graph value v define Iᵥ by one positive test on the tag. When the tag contains token 1, return λf g l.f v. Otherwise return bottom. This demand occurs at tag 2 and is absent at tag 1. These are [closed graph arguments](../formal/FrontierResearch/ReplyArguments/Inspect.lean). We need no System F term defining them. They test inequality of graph functions, so they need not pass Q D.

Now allow **any** environment with D tagged 1. The call u(Iᵥ) returns bottom, independently of v. In r(Iᵥ) the first map supplied to Iᵥ is therefore constant bottom. At every closed tag and argument the reader gives the same result for all closed v. The second argument of l' is also independent of v. Thus m(Iᵥ) cannot distinguish any two such v, regardless of the interpretation of l'.

In contrast, child 2 of F(Iᵥ)(⊥) is v ⊥ because F supplies the identity. Take v = ⊥ and then v equal to the constant function returning a nonempty ground point. The children differ. [Separate](../formal/FrontierResearch/ReplyArguments/Separate.lean) proves m ≠ F at every hit. Hence Copies(m,F,d,t) fails for every d,t. In the necessary condition take t = d. Size gives d ≠ d⁺, a contradiction.

**Remaining question.** For an arbitrary typed reply, can the same F be copied at every permitted t for one d? The argument here depends on the first map being constant at the local call. It leaves open replies that use their input there. Even an exclusion for every reply would still fix the rest of Cₘ and its carrier.
