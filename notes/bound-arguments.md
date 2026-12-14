# Type arguments inside a constructor

14 December 2026 · 17-RIGID · [issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106) · base fb6385c68fda855f55f106c39b45576b3e530153

## Result

Consider the [full computation](../sources/icfp99.md) with a closed finite carrier N.

    c : F(N) → N
    r : ∀Y.(∀X.(X→N)→(X→Y)→F(X)→Y)→N→Y
    r[Y] g (c p) =βη g[N] id (r[Y] g) p

The equation uses independent variables Y, g and p. Terms are closed in the two typing judgments. Both term and type β and η are allowed. The [Lean statement](../formal/FrontierResearch/BoundArguments/Together.lean) also permits independent choices of the constructor domain and step payload.

Let N = ∀D.B. Starting from B, take the result of each arrow and the body of each universal. Require this path to end in the displayed D. **There is no restriction on the quantifier pattern in the inputs along this path.**

Choose any typed convertible pair c′, r′ with c′ in the form below. Unless r′ has the [C031](../research/claims/C031.md) proper match at an unsafe binder, c′ needs **two distinct type applications**.

1. An unsafe binder is instantiated with a compound type which some closed substitution turns into N.
2. There is a call f[Z] satisfying the three requirements below.

If no proper subtree of N is closed in isolation, the alternative in r′ is impossible. In this case every matching compound is literally N. Each conjunct is then necessary for any typed convertible choice of the constructor in the indicated form, leaving the recursor unchanged.

### What to look for in f[Z]

Strip the constructor's initial term and type abstractions. Mark every binder introduced inside a term argument of the remaining head and its nested calls. For example, in

    λp. ΛD. λh. h[N] (ΛZ. λb. λx. x[Z] v) u p

Z, b and x are marked. The outer D, p and h are unmarked. Follow binding, so a deeper binder using the same name hides the earlier one.

* The whole operand is a **marked type variable** Z. Merely mentioning it in a larger argument does not count.
* In the type ∀X.S of f at that call, X occurs positively in S. Count from the root of S, reversing at arrow inputs. Other occurrences may be negative.
* Follow f through the function side of each application. Either the head term variable is marked or there was an earlier compound match of N on this very path. This last match need not be unsafe.

Thus x[Z] in the example counts when its type satisfies the second test. An independent h[Z] does not, even if the binder of h has the same type. Type arguments in unrelated branches never qualify h. In contrast, a call on a result of h[N] can count if it has an appropriate universal type.

An unsafe binder in the first requirement, or in the recursor alternative, is different from the sign test here. For ∀X.S take the inputs along the result path of S. Some input must have a negative occurrence of X counted from that input. A proper match further requires a compound operand different from N before substitution.

### Scope of the syntax

[Form](../formal/FrontierResearch/BoundArguments/Syntax.lean) checks introductions at arrows and universals. At a type variable, use a variable head followed by type applications or applications to normal arguments. The oldest input p may also be passed as a variable without expansion. No other neutral term of compound result type is accepted as a normal answer. A neutral term here is a variable with zero or more eliminations.

The implication is about each **supplied** typed convertible form. Its use on a checked example needs no normalization theorem. In ordinary System F one may first choose a β-normal term and expand at result types as in [Régnier and Urzyczyn, §2](https://arxiv.org/pdf/cs/0212005#page=5). Expanding a neutral term at an arrow introduces a fresh variable and applies the term to its expansion. At a universal, instantiate at the fresh variable and abstract it. The new expansions descend through the type, and the existing arguments are processed by induction on the term. These steps preserve the type and conversion. The Lean development does not prove general normalization. There is no claim that the syntactic witnesses can be found in the original unexpanded program.

## Why the argument works

### Reading one term in two ways

Use the graph model and finite list of [C032 probes](../formal/FrontierResearch/Probes/Values.lean). A candidate is a predicate containing the empty graph ⊥. Put w = c′ ⊥. The large policy U allows a candidate at label N if it accepts w or at least one spike. Other labels are unrestricted. A spike for i answers with the greatest graph at i and ⊥ at every other legal type label. The small policy V restricts one private label i in that list to the total predicate. Denote ordinary membership with U by J.

The [two readings](../formal/FrontierResearch/BoundArguments/Sides.lean) agree at each type variable. Call them P and Q. In P, a function must take Q-inputs to P-results. In Q, it takes P-inputs to Q-results. In both cases use closed inputs. A universal in P tests every U choice and continues in P. A universal in Q tests every V choice and continues in Q. The type application always uses the actual structural label.

Structural induction gives

    P(A) ⊆ J(A) ⊆ Q(A).

In the arrow case the two inductions swap on the input. In the universal case use V ⊆ U. More importantly, if P(A) ⊆ q ⊆ Q(A), then

    P(S[A/X]) ⊆ P(S)[q/X]
    Q(S)[q/X] ⊆ Q(S[A/X]).

The right-hand expressions evaluate the body with q assigned to X. At X the inclusions are the assumptions. At another variable the assignments agree after shifting indices. Arrow inputs swap the two inclusions and the quantifier case shifts the insertion point past its binder. No variance assumption on S is needed.

### Supplying an operand to a neutral term

[Application](../formal/FrontierResearch/BoundArguments/Application.lean) uses q = Q(A). A compound A cannot be filled to the private i. The private type has no proper closed subtree and is wider than any operand of the program. If A fills to N, its own result still ends in its outer binder. In Q(A), only total is tested at i, so the spike at i passes. At other labels its result is ⊥. Consequently this q is admissible at the carrier label, even for a proper match.

For a variable operand, the assigned predicate works unless the variable names i. No outer variable names i. A newly bound variable can do so. If the receiving binder uses its variable only negatively, choosing total at i suffices by contravariance in that variable, after which one can use the assigned predicate. This leaves exactly the positive occurrence in the second test.

[Typing](../formal/FrontierResearch/BoundArguments/Typing.lean) proves P for normal arguments and Q for neutral heads when there is no marked call. It also proves ordinary J for neutral heads that have neither a marked head variable nor an earlier carrier pattern. For these ordinary heads an actual variable argument always works. For a compound away from the carrier there is no restriction either. At a term application P implies J on the argument. This second conclusion explains the head condition above.

A lambda in an argument receives a Q-value and adds a marked term variable. Type abstraction in an argument selects from U and adds a marked type variable. The oldest term variable remains ⊥ throughout, which accounts for the one shortcut in Form. When a normal answer ends at a variable, Q and P coincide.

### Choosing i late

The [initial abstractions](../formal/FrontierResearch/BoundArguments/Head.lean) receive the original ordinary inputs. Keep all the original universal choices there except the label i itself. At the end, the initial inputs pass Q by the inclusion from J. The preceding argument proves the required result.

If w failed under U, choose the concrete inputs witnessing that failure down the result path. At most one label per universal on that path is used. [Trace and constructor](../formal/FrontierResearch/BoundArguments/Result.lean) pick i outside that finite list from a list just one longer than this bound. The same failure would persist in the initial test, since the arrow inputs still use J exactly. This contradicts the previous paragraph. In particular no transfer of a mixed higher-order input from U to V has been assumed.

Now w passes N under U. In the absence of the recursor alternative, [the recursor test](../formal/FrontierResearch/Probes/Recursor.lean) is valid. The [finite observation](../formal/FrontierResearch/Probes/Call.lean) on the first map rules out each spike by applying it at its own label. The identity succeeds at every observation. The hidden candidate must therefore contain w, which forces the forbidden recursive call on w. The open computation makes the answer equal to its own strict extension. The answer predicate excludes that equality. This proves the second necessary call. Apply C031 to the very same convertible pair to get the compound call as well.

## Tests and limits

[Example](../formal/FrontierResearch/BoundArguments/Example.lean) uses the mixed carrier of [C032](../research/claims/C032.md). Its original constructor contains x[B] inside the first field. The new constructor supplies the default answer and passes the outer handler on with that same change. Both constructors compute with the same genuine iterator on a free argument. Only the first has the marked call. [C033](../research/claims/C033.md) already excludes full recursion for every constructor there. This example checks the distinction between the two syntax tests.

[TwoMaps](../formal/FrontierResearch/BoundArguments/TwoMaps.lean) uses a different carrier.

    J(X) = ∀B.(B→X)→(X→B)→B→B
    K(D) = ∀X.J(X)→(X→D)→X→D
    N    = ∀D.K(D)→D

Write idB for the field returning b on B, f, g, b. Write via for the field returning g(f b). Use the following operations with the evident type and term abstractions.

    clean(h)[X] a u x = h[X] via (λz.u z) x
    make p [D] h      = h[N] idB (λn.n[D] (clean h)) p
    step(g)[X] a u x  = g[X] (λz.u z) x
    run[Y] g n        = n[Y] (step g)

At the supplied handler, clean(step g) reduces to step g after the extra applications reduce. Thus run[Y] g (make p) computes to g[N] (run[Y] g) p on an open p. A full recursor type has a separate inhabitant ignoring its step. Yet **for this make, no full recursor works**. The call h[X] uses an unmarked head. The local n[D] uses an unmarked operand. The compound h[N] cannot supply the missing variable occurrence.

Lean checks that this type fails the C031 carrier test, C032's input condition and C033's handler condition at every width. In particular X→B is neither B itself nor a domain using B only negatively. There is no assertion that every constructor fails here.

The remaining question is whether a constructor with both required occurrences can arrange for the use of the inner type to preserve the first map and the exact recursive call simultaneously. The current argument gives a syntactic requirement only. It does not assert that either witness is reached in any particular evaluation. See the [readback](../reviews/bound-arguments.md) and [checks](../results/bound-arguments/checks.md).

## Route before implementation

[C032](../research/claims/C032.md) found a mixed binder where restricting one unused tag at a time fails to preserve a constructor test. Keep the original large test for every external input. Use a different test on the syntax of the constructor. Given a constructor in long normal form, mark exactly the type variables bound after descending into a term argument of a neutral term. Can the full computation force one of these marked variables to appear by itself as an instantiation operand? Look for a positive occurrence of the instantiated variable in the body being used. Allow proper matches in the constructor. Retain the separate proper-match alternative of [C031](../research/claims/C031.md) in the recursor.

Choose the private label i after testing the constructor's outer sequence of lambdas. In arguments of neutral terms use the large menu at positive binders and the menu restricted at i at negative binders. Use the opposite signs for the neutral heads. Prove that the two readings bound the ordinary reading from opposite sides. An actual type operand should admit a single predicate between its two readings. For a compound matching the carrier use the weaker reading, which accepts the spike at i. A variable can name i only if bound inside an argument. Check whether a purely negative use permits substituting total there. At a variable result the readings coincide, so a neutral head can return a normal answer.

Test the exact place where C032's example uses its new variable. Change just that part of the constructor and test the exclusion on the same mixed type with a real typed recursor. No assumption of automatic normalization or generation of long forms belongs in the formal statement.
