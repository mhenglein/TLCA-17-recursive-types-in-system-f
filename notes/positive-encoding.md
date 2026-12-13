# A child with a separate reader

13 December 2026 · 17-construct · [issue 47](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/47) · branch `codex/tlca-17-construct` · base `3fa888a964d97bf3151cd00b9068cd540fd83d60`

## Route before formalization

Keep the [problem](../research/problem.md) and the answer E of [C021](../research/claims/C021.md). Try both open case equations. Even the successor equation alone must hold on distinct variables a, f, n. Test it first. A success at both equations would give the local P retraction by C021, then require a separate R implementation with both maps as in [C031](../research/claims/C031.md).

Use words W = ∀B.(B→B)→(B→B)→B→B, with nil and the two prefixes L and R. Put K(A) = ∀X.(X→A)→(X→W)→X→A and N = ∀A.A→K(A)→A. Put z[A] b k = b. Try

```text
s n[A] b k = k[N] (λx:N. x[A] b k) (λx:N. L (d n x)) n
```

where d:N→N→W is any closed program. The step receives the actual child, a live recursive call and a separately tagged reader. Try d n x = x[W] nil (ΛX.λr e y. R (r y)), decode a word w by w[N] id s z, and use the decoded child in the success branch. Compute on a variable and on successive numerals. A second family drops the live call and the tag. Give the package builder the full freedom of a closed p:∀X.(X→Q)→X→N and put s n = p[N] (d n) n for closed d:N→N→Q, with Q as in [C022](../research/claims/C022.md).

Test failure against arbitrary typed selectors. Use the existing two-tag soundness proof. Mask a family of children so they agree at the default tag. At the private tag let child i use k on the word Rⁱ nil, with an identity reader and a silent call. For the live version only respond if k already responds with the smallest tagged reader, the empty call and the empty child. In that event k cannot distinguish the full successors by emptiness. Otherwise the recursive call on either hidden child is silent. Check whether finitely many rows for the private slice of each separate reader on bottom and on its own child force two successors to pass the binary test. Distinguish the two inputs using a handler that recognizes the marker and just one word. Use open conversion and typing of h to derive the contradiction.

Check both directions of the gate argument, all default candidates and the need for a tag. The proof must not assume the whole word type has finitely many rows. Test an actual change of position type as a positive control. If a scheme fails, state the surviving scope and a precise gap.

## First result and next test

The marked version failed even without the zero law. Its proof gated a response on a handler accepting a lower bound. Removing L invalidates this argument, since a reader can be empty on empty inputs. Reversing the bound fixes it. Use the greatest masked input u and ask k on the greatest call, the reader evaluated at u, and u itself. Each test child responds when either this upper query responds or its own word is selected. If the query responds, both live calls agree on the selected children. Otherwise both successor responses are empty. A word read at u cannot certify two different lengths. The compiled [proof](../formal/FrontierResearch/PositiveEncoding/Live.lean) therefore excludes the whole live-call family without the tag and the independent [package family](../formal/FrontierResearch/PositiveEncoding/Reader.lean). Both proofs use only the successor requirement.

The worktree advanced by fast-forward to verified main `9922be9ac05b340ff8559b8bf552e9c704a7da6e` after #44 landed. No imported dependency of the new proof changed. Next try an arbitrary typed program that can use b, k, the call, the reader and the opaque child before returning through k. At the upper input test the actual successor. Give the outer answer the total relation at the private tag to compare different handlers' returned words. Falsify the proposed extension when the outermost call need not be k.

## Exact families

Write W for words, N for the position type and E for the fixed result of [C021](../research/claims/C021.md). All types below are closed unless parameters are displayed. Quantification and instantiation are those of explicit System F. Every program is term closed. Each displayed law with variables uses open term and type βη.

```text
O       = ∀X.X
E       = (∀B.B→O)→O
W       = ∀B.(B→B)→(B→B)→B→B
J(Q,A)  = ∀X.(X→A)→(X→Q)→X→A
N(Q)    = ∀A.A→J(Q,A)→A
N       = N(W)
r(A,b,k)= λx:N. x[A] b k
```

Take Q = ∀B.U with U generated from variables, arrows and P(V) = ∀Z.Z→V for fresh Z. Under this grammar the result of U must be B for Q to be closed. The position type N contains a word reader and a separate recursive call. It lies outside the grammars of [C022](../research/claims/C022.md), [C023](../research/claims/C023.md) and [C024](../research/claims/C024.md). In particular J(W,A) is neither P nor an arrow. No bound on nesting or program size is imposed on any instantiation in the following claims.

The proposed case data have types z:N, s:N→N and h:E→(N→E)→N→E. The equations are h a f z = a and h a f (s n) = f n for distinct variables a,f,n. The [next equation](../formal/FrontierResearch/PositiveEncoding/Children.lean) only requires the second one.

1. [Independent package](../formal/FrontierResearch/PositiveEncoding/Reader.lean). For any d:N→N→Q and p:∀X.(X→Q)→X→N, put s n = p[N] (d n) n. No h satisfies even the next equation. The builder need not send x directly to a handler.
2. [Live call](../formal/FrontierResearch/PositiveEncoding/Live.lean). For any d:N→N→W put s n[A] b k = k[N] r(A,b,k) (d n) n. No h satisfies even the next equation. The handler can still read the original child at its abstract type, use a live call on it and request a separately computed word. In particular d can return L (d' n x) or leave the word unmarked.
3. [Arbitrary builder with a live call](../formal/FrontierResearch/PositiveEncoding/Relay.lean). For any d:N→N→Q and p:∀A.A→J(W,A)→J(Q,A), put

```text
s n[A] b k = (p[A] b k)[N] r(A,b,k) (d n) n .
```

No z,h satisfy **both** equations. The builder may discard, duplicate, transform or instantiate what it receives. This includes providing the handler a freshly packaged hidden type. The call passed into p uses exactly the b,k of this invocation. The reader d is closed independently of these arguments. The proof does not require a particular head variable or reduction strategy.

The last distinction matters. With Q = W and d constantly nil choose p[A] b k[X] r u x = r x. Then s is the identity by βη and h a f t = f t gives the next equation. The zero equation fails. This also explains why the more specific second theorem still has content.

## Proof

Use [Positions](../formal/FrontierResearch/Positions/Relation.lean), the repository's binary typing interpretation. No extra equality is imposed on System F terms. Raw conversion is sound on model values closed under entailment, even when the substituted values are not definable by programs. In this proof 0 denotes the empty value, 1 the greatest value. Application is monotone in each argument. The reduced policy tests all binary relations containing (0,0) at type tag 0, and only the total relation at tag 1. The full policy also tests agreement of emptiness at tag 1. Composite types use tag 0. Call the additional test the private test.

For a value u write mask(u) for a type-indexed function that gives 0 at tag 0 and u at tag 1. On intermediate tags it checks for the ground token. Put T = mask(1). All masked inputs to N are related under the reduced policy. T passes the full test with itself.

### Select one word

[Words](../formal/FrontierResearch/PositiveEncoding/Words.lean) uses the words wᵢ = Rⁱ⁺¹ nil, i ≥ 0. The raw handler kᵢ ignores the call and asks the supplied reader for the word at its child. It inspects that word at tag 0 with the left letter resetting to code zero and the right letter advancing one. It signals just when it sees code i+1. The codes are the independent tokens of [Tags](../formal/FrontierResearch/Tags/Witness.lean). At tag 0 equality forces two related words to agree on that inspection. The candidate containing only the empty value and individual codes shows that a self-related word cannot display two different codes. This candidate admits reset and advance. Thus kᵢ passes the private handler test with itself and recognizes only wᵢ among the wⱼ.

### Make many children

For each proof choose a query C(k) below. It respects agreement of emptiness for related handlers and can signal on at most one kᵢ. Build a masked child xᵢ whose private result at b,k is 1 precisely when

* C(k) is nonempty, or
* k[W] 0 id wᵢ is nonempty.

Otherwise its private result is 0. These are model values. Both signals need only finite positive evidence. Each xᵢ is below T and passes the full test with itself. Any two xᵢ,xⱼ with i ≠ j differ on kᵢ or kⱼ, since the query is silent on at least one of them. [Children](../formal/FrontierResearch/PositiveEncoding/Children.lean) turns this into an E-valued observation. For the chosen k, use f(u) = λ_.mask(u[1] 0 k), where [1] denotes reading at the private tag. It sends related inputs to related E values. Applying the next equation at the two children forces s xᵢ and s xⱼ to fail the full test together.

### Repeat the two observations of the reader

For every i inspect d xᵢ 0 and d xᵢ xᵢ. Each output passes with itself under the full policy. Each of the two lists is pairwise related under the reduced policy. At the private tag only the relation on U at the emptiness candidate is left. It has finitely many rows by [Positions.few](../formal/FrontierResearch/Positions/Body.lean). A row is the predicate obtained by fixing the first input. Choose i < j with equal rows for both lists. Self-relatedness of the j outputs and row equality supply both missing comparisons. The reduced comparisons carry over because U uses only arrows and P besides variables. This argument counts no rows of the whole word type.

For the hidden X at tag 0 take the relation with just (0,0) and (xᵢ,xⱼ). The two readers respect it by the preceding comparisons. For the independent package take C constantly empty. Applying typing to p immediately relates the two successors, a contradiction.

### Keep the call

For the direct live call take C(k) = k[N] 1 (d T) T, where 1 in the call slot is the greatest function. This query respects related handlers by typing of d and self-relatedness of T. It can signal on at most one kᵢ because d T T is self-related at W. If the private queries on two related handlers are empty, the actual responses are empty by monotonicity. Otherwise both xᵢ and xⱼ return 1 when called privately at their respective handlers. At tag 0 both calls are silent. In the nontrivial comparisons the calls thus respect the two-pair relation on X, including strictness at 0. Applying the handler test to calls, readers and children gives related results. The total test needs no comparison. This contradicts the next equation.

For the arbitrary builder use C(k) = (s T)[1] 1 k. This again respects related handlers, now by typing of s. When it is silent, the actual response is empty by monotonicity in the child and b. When it signals, the same two-pair argument applies to the related steps p[A] b k. Only the assertion that at most one kᵢ signals needs a new proof.

### Why at most one handler can signal

[Signal](../formal/FrontierResearch/PositiveEncoding/Signal.lean) gives a test on **any** successor at N satisfying both C021 equations for some z and h. The phrase “C021 successor” in the Lean header includes the zero equation. The identity builder shows that the next equation alone would be insufficient. It uses five coordinates of the six-place library. The sixth has no condition. For arbitrary closed model values t,b,k test every candidate containing the all-empty tuple at the all-empty tag. Also test the tag tuple (1,1,1,t,t) with the following candidate on answers.

```text
v₁ = 0  or  v₂ = 0  or  v₃ = 0  or  v₄ = v₅ .
```

Type variables use their supplied pairs of tag tuples and candidates. Every compound type gets the all-empty tag and its full interpretation. This validates arbitrary instantiation. Suppose i ≠ j. Apply typing of s with the following inputs.

| Argument | First | Second | Third | Fourth | Fifth |
| --- | --- | --- | --- | --- | --- |
| Child | T | T | 0 | T | 0 |
| Answer tag | 1 | 1 | 1 | t | t |
| Base | 1 | 1 | 1 | b | b |
| Handler | kᵢ | kⱼ | 1 | k | k |

The child tuple vanishes at the default tag and has an empty third answer at the extra tag. The base qualifies by equality. The handler tuple qualifies because any related words inspected at the default tag give equal first and second results with at most one code. Thus the first two handlers cannot both signal on related data. If C(kᵢ) and C(kⱼ) both signal, the third result must also be nonempty by [Raw.live](../formal/FrontierResearch/Stream/Raw.lean) and detection at greatest arguments. This uses the zero law. The last two results must then agree for every t,b,k. Model η yields s T = s 0, contradicting [Raw.inject](../formal/FrontierResearch/Stream/Raw.lean). This proves the missing assertion.

## A different recursive call

The next attempt changes k inside r. The preceding builder is only handed the call at the original k. The new construction instead uses two reader types U and V. Assume closed

```text
stop : V      push : U→V       base : V→Bool       drop : V→U
Bool = ∀D.D→D→D
base stop = true               base (push w) = false
```

Here true and false select the first and second arguments. The equations are open conversions. Use s:N(U)→N(V) and h:E→(N(U)→E)→N(V)→E. For k:J(U,A) and l:J(V,A) set

```text
adapt l[X] r d x = l[X] r (λy:X. push (d y)) x
probe k[X] r d x = (base (d x))[A] (r x) (k[X] r (λy:X. drop (d y)) x)
z[A] b l         = b
s n[A] b l       = l[N(U)] (λy:N(U). y[A] b (adapt l)) (λy:N(U). stop) n
recover t        = ΛA.λb:A.λk:J(U,A). t[A] b (probe k)
h a f t          = t[E] a (ΛX.λr:X→E.λd:X→V.λx:X. f (recover t))
```

The answer A is a parameter of adapt and probe, suppressed in the display. Neither definition recurses. On z the result is a. On s n it is f applied to

```text
ΛA.λb k. n[A] b (adapt (probe k))
adapt (probe k)[X] r d x = k[X] r (λy:X. drop (push (d y))) x .
```

**Exact condition for these programs.** Given the two flag equations above, the next equation holds if and only if drop (push w) = w on a variable. Sufficiency follows by substitution and the two η rules. For necessity take w:U and specialize

```text
n[A] b k     = k[U] (λy:U. b) id_U w
pick[X] r d x = d x                        (at A = U)
f n           = λp:∀B.B→O. p[U] (n[U] u pick)
```

Here u:U can be w. The two sides are λp.p[U] (drop (push w)) and λp.p[U] w. In the repository's raw conversion, apply both sides to the raw projection ΛB.λy:B.y and contract. This uses congruence and β in the metaproof only. The projection is never a typed part of the program. Equivalently in typed syntax the neutral head p[U] cannot hide different βη normal arguments.

* Take U = W and V = G(W) = ∀A.A→(W→A)→A. Choose stop and push as the two sum injections, base v = v[Bool] true (λw. false) and drop v = v[W] nil id. All laws hold on open terms. The carrier changes. This only gives the unequal-position conclusion of C021.
* Take U = V = W. Choose stop = nil and push = L. Test emptiness by folding each letter to constant false with seed true. For drop use a fold over a pair of words. Start with (nil,nil), replacing (v,u) by (L v,v) or (R v,v) according to the letter. Return the second component. On L w this gives the first component of the fold of w. It agrees on words and fails on a variable. In fact **no** choices of the four operations at W with the flag equations work for these programs. Otherwise the exact condition above gives h' a f v = (base v)[E] a (f (drop v)) and hence the forbidden [C022](../research/claims/C022.md) instance. The same reasoning applies at each type excluded by that theorem.

The [separate executable check](../experiments/positive_encoding/check.py) takes u = nil at W. It checks the changed and unchanged cases, the exposed argument, both η contractions, capture avoidance and rejection of an ill-typed direct cast. It also checks the earlier direct attempt without a prefix. For that attempt let read x count its constructors as right letters and quote w = w[N] id s z. The case result is f (quote (read n)). The round trip fixes z and commutes with s on a variable. Thus it fixes every closed numeral. It leaves a different normal form at variable n.

## Scope and next question

These are obstructions for specific ways of supplying the child and call. No positive equal-carrier case or P retraction was obtained. In particular, the unequal result gives P(T(N(W))) into T(N(G(W))) with T(M) = (M→E)→O. It supplies neither the same T on both sides nor the two maps in an R computation.

Can a program supply x[A] b (transform k) at the same carrier, with a transformation depending on the child, and bypass both the unchanged-call factorization and the fixed push/drop equation? A proof about every successor at N would need to cover such calls or reduce them to the tested forms.
