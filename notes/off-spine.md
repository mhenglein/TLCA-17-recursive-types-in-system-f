# The two smaller tests together do not imply the large test

13 December 2026 · 17-off-spine · [#56](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/56) · base 9ab9bb573cb9503bed5710848ceddc6aeda2771d · ordinary proof, pending independent review

**Latest result.** The [closed constructor below](#follow-up-a-closed-constructor-fails-transfer) refutes constructor transfer at degree zero. The earlier sections record how the question narrowed.

## Target and route

[Problem 17](https://tlca.di.unito.it/opltlca/problem17.pdf) asks about Mendler recursion. Use the [explicit rules](../research/problem.md) and [open law](../research/claims/C031.md). For every System F body F with at most X free, the proposed exclusion concerns closed terms

```text
c : F(N) → N
r : ∀Y.(∀X.(X→N)→(X→Y)→F(X)→Y)→N→Y
r[Y] g (c p) =βη g[N] id_N (r[Y] g) p
```

Here Y is fresh and g and p are variables of the displayed step type and F(N). Conversion is raw open term and type βη. Instances may be impredicative. Set

```text
S = ∀Z.Z→B      G = S→B      H₀ = G→B
J(X) = ∀B.H₀→X→B
V(D) = ∀X.J(X)→(X→D)→X→D
N = ∀D.V(D)→D.
```

Allow also any finite list of [#48](negchoices.md) inputs alongside H₀ before X in J. The route was to test whether the failure of argument admission goes away on passing first to J and then to N. Attach main keys to the all-letters test, detect them with isolated readers, then combine two queries at one handler.

**Result.** Both unrestricted implications in [Transfer](../formal/FrontierResearch/Arrays/Transfer.lean) fail for this extension. There is a value passing N in both smaller policies at every stage and failing N in the large policy at every stage. For uniformly bounded offsets, including the single H₀ test at degree zero, it can even be identical at every slot within each copy. This disproves a semantic proof step. The program exclusion above remains open.

## Exact assumptions

Use [Arrays](arrays.md), [Bands](../formal/FrontierResearch/Arrays/Bands.lean) and [Policy](../formal/FrontierResearch/Arrays/Policy.lean) with the new N. Each copy m has a finite alphabet K of a=m+4 distinct legal tags, including distinct private tags T₁,T₂ and O (the free-policy tag). All legal sequences admit total. Only constant sequences can have other candidates. At each constant private tag allow total, full Q and bands Q_b. Small policy j removes Q there at Tⱼ, keeping total and the bands. No condition on the special options at N beyond these alphabet rules is used.

Q eventually forbids ground in main, links each main key i to ground at auxiliary i, and bounds the number of nonempty auxiliaries by one constant. Q_b at stage n also eventually confines them to b(m) ∪ n(m). Stages grow by inclusion with uniformly bounded cardinality per stage. All arrows and universals test at all future stages on closed values as in [Typing](../formal/FrontierResearch/Arrays/Typing.lean).

Use any finite sets I_m of distinct type indices such that for each permitted b and stage n, eventually some i in I_m lies outside b(m) ∪ n(m). For any fixed degree d of allowed offsets use the words of length d+1 over K as in [absent](../formal/FrontierResearch/Arrays/Probe.lean). Their count a^(d+1) beats C a^d plus a constant. Even an arbitrary family with this common finite missing-index property works.

Write 0 for bottom and 1 for greatest. A test returns 1 on success and 0 otherwise unless specified. All definitions below are coordinatewise. They give closed model values by abstraction of finite positive tests, application, constants and finite unions. A tag match on raw values tests for the tag key, without testing absence or demanding equality. On legal codes [hit](../formal/FrontierResearch/Diagonal/Code.lean) makes this exact. A union of codes contains exactly their respective keys among type keys and omits ground. All finite conjunctions below are local to a copy. No function reads a different slot.

## A full input with visible answers

For A in K and i in I_m let s(A,i) at main return code(i) on tag A and 0 otherwise, ignoring the term. Write u(A) for the same spike with 1 in place of code(i). Define f at H₀ by

* In main, f(g) is the union of code(i) for i in I_m such that g(s(A,i)) contains key i for every A in K.
* At every auxiliary, f(g) tests whether g(u(A)) contains ground for every A in K.

Fix a passing g at G(Q) at any future stage. The auxiliary bound is exactly the matching argument of [Boundary.fullAll](../formal/FrontierResearch/NegChoices/Boundary.lean). In each copy assign distinct letters to distinct successful auxiliaries until one side runs out. Use u(A) at each assigned slot and 0 elsewhere including main. This input passes S(Q) since at most one auxiliary answers each legal letter, also on moving sequences. Applying g gives one eventual constant bound on all assigned slots. Eventually a exceeds that bound, so the assignment covers every success.

For linkage, suppose arbitrarily late copies have a returned key i with a failed auxiliary i. Choose such i and a failing A there. Use s(A,i) in main and u(A) at i only, zero elsewhere and in other copies. This passes S(Q) by the single linked answer at each match. But g then returns key i without ground at i arbitrarily late, a contradiction. Thus f passes H₀(Q). Erasing its main component recovers the [concrete boundary](../formal/FrontierResearch/NegChoices/Boundary.lean) construction on the corresponding alphabet. The erasure alone would lose the next test.

## Readers and a query

For any sequence of indices i=i(m), define e_i at G. In main, on h, return code(i) if h[A] 1 contains key i for some legal A, else 0. At auxiliary i test for ground in h[A] 1 for some legal A. Elsewhere return 0.

This passes G(Q_b) for every b and stage. Given h passing S(Q_b) at a later stage, select a main witness wherever possible and any legal letter otherwise. Instantiate h along this sequence with total and apply to 1. Eventual linkage gives linkage for e_i h. Separately select auxiliary witnesses to obtain eventual containment in the band at that stage. Support is at most one. The same proof gives G(Q). In particular f(e_i) returns key i in main whenever i belongs to I_m, since each spike succeeds at its own letter.

Define zⱼ at J(X) to be 0 at auxiliaries. In main it tests the supplied B tag for Tⱼ and, on the H₀ input p, requires

```text
for every i in I_m, p(e_i) in main contains key i.
```

Here each local reader is its main component. Ignore all other arguments. Under small policy j this passes for every interpretation of X. Total is automatic. A different constant tag gives bottom. At Tⱼ and a band, fix the final stage n and use persistence of p. Choose a missing i in each sufficiently late copy, arbitrary elsewhere. Then p(e_i) passes Q_b(n), so [invisible](../formal/FrontierResearch/Arrays/Bands.lean) excludes that key eventually. The query is eventually bottom. In the large policy at Tⱼ and Q, supply f, bottom for all other inputs and bottom at X. Main returns 1 in every copy. This refutes query transfer even at X interpreted by total.

## The same carrier value defeats both policies

Define y at N in main, with bottom at every auxiliary. For the stronger degree-zero variant use the main definition identically in every slot of copy m. On D and v test for tag T₁ at D and require **both** of the following local observations, using the main versions of z₁,z₂ throughout the definition of y.

```text
v[O] z₁ 0 0 contains ground
v[O] z₂ 0 0 contains ground
```

In small policy j, fix any passing v at V(D). Total needs no check and every other constant D tag gives bottom. At T₁ with Q or a band, instantiate v at O with total and use the actual row zⱼ, bottom function and bottom input. Its output passes the D predicate. In main the j-th observation of y therefore eventually fails. This suffices for the first version of y. For the stronger variant we need more.

For degree zero, replace zⱼ by its main definition in every slot. This new row still passes J under small policy j. The main proof is unchanged. For a band at final stage n, suppose arbitrarily late copies have an auxiliary k outside b(m) ∪ n(m) where the query succeeds. Choose one such k in each bad copy and one i in I_m there (take nonempty request sets). Put the **main** reader for i at k only, zero everywhere else including main and in other copies. This passes G(Q_b) at n. Indeed a response requires nonempty input at that same slot for a legal letter at 1. Choosing witnessing letters copy by copy gives eventual confinement at each future stage, and support is at most one with empty main. Applying p to this reader now contradicts containment at n, because query success at k implies key i there. Hence all auxiliary successes eventually lie inside the band. Its size is uniformly bounded at degree zero. This proves the required support bound, with linkage vacuous since main is eventually empty. For this variant apply v to the new row. Wherever y succeeds the j-th output contains ground, so y inherits its support and confinement. Main is eventually empty. This proves both small memberships. The size argument would be invalid for growing offsets.

For failure in the large policy take D at T₁ with Q. Define v with bottom auxiliaries. In main, on X,z,u,x, test whether **either** z[T₁] or z[T₂] applied to f, the remaining bottom inputs and x contains ground. Use the main components locally. This v passes V(Q). For every allowed X candidate and passing z,u,x, both applications pass Q at the final stage by the full-input proof and the two large options. Thus neither main output contains ground eventually, taking the later of two thresholds. But on each displayed call with zⱼ, the matching test succeeds in every copy. Hence y returns ground in main everywhere. This disproves carrier transfer.

## Checks and exact limit

* The two conjunctions serve different purposes. One omitted key defeats the query. One passing query defeats the carrier test. Replacing the latter conjunction by disjunction would lose the small-policy proof.
* All moving witnesses are chosen before applying the relevant universal bound. A fixed-letter argument would miss a spike at the newest letter in each copy. No bound is needed on a finite exceptional prefix.
* Inputs such as G, H₀→B and ∀Z.Z→G from [Control](../formal/FrontierResearch/NegChoices/Control.lean) may be appended. The queries ignore them and the handler supplies bottom. Removing H₀ removes the input used by the detector, so this does not contradict #48.
* The [constructor step](../formal/FrontierResearch/Arrays/Policy.lean) needs only a single diagonal interpretation of c applied to bottom. Even the stronger y varies with m through the finite alphabet and requests. No claim of term definability follows from model closure. In particular the test cannot inspect keys as a System F primitive. Nothing here restricts which System F instances c or r can use, or derives any conversion from semantic behavior.
* Next question: does transfer hold for one closed value repeated across **all** copies and slots? A positive answer would bypass this counterexample for the constructor. A negative answer there would still have to address definability. No Lean verification or independent review of this extension has been performed.

## Follow-up: one value for all copies and slots

13 December 2026 · continuation from a4f0b7e0e36b05143b6598b5425621ff02d9b651 · ordinary proof

**Diagonal transfer is false.** Take H₀ alone and the degree-zero bands, as for an ordinary slot of spine depth zero. The same proof allows additional ignored inputs when the bands still have degree zero. Here we use the actual nested [supply](../formal/FrontierResearch/Probes/Supply.lean), with K_m the first a=m+4 members of one injective sequence A₁,A₂,… starting with N,O and continuing with spare tags. Use distinct indices i_j=A_j for j≥1. These are auxiliary indices even before their tags enter the alphabet. The two private tags are fixed throughout.

The route is to use longer and longer finite prefixes in one value. Each small band blocks some fixed prefix eventually. The large test can read prefixes of unbounded length. The main risk is linkage at auxiliary slots, where a local key test need not see ground as a key. We use a larger argument there solely to bound the application of a passing handler.

### A fixed family of readers and one fixed query per private tag

Let R_j(h) return code(i_j) if h[A] 1 contains key i_j for some A among the first j letters, and 0 otherwise. This is the main reader from above with a fixed prefix. For fixed j, a row with main R_j and the corresponding ground reader at i_j only passes G(Q_b) at every stage. The first j letters are eventually legal. Ignore earlier copies by picking legal filler letters in the proof of the reader lemma. The same argument works for j varying with m when j≤a.

Define Z_t for private tag t as a single value, independent of m and slot. At B it requires the key of t, giving bottom on failure. On the H₀ input p it returns

```text
⋃ { code(i_j) | j≥1 and for every l=1,…,j,
                           p(R_l) contains key i_l }.
```

Ignore X's term input and any extra slots. This is an ordinary union of token sets. Each returned token has one finite witness j, then only finitely many positive application tests. Thus [finite dependence](../formal/FrontierResearch/Tags/Meaning.lean) holds token by token, even when infinitely many keys are returned. Each union is downward closed. Abstraction gives a closed value. No test asks whether a prefix is maximal or whether a tag is illegal.

We need a passing row above diag(Z_t) with exactly Z_t in main. At each auxiliary in copy m add by union the following alternative answer behind the same tag gate. Return 1 if p(U_m) contains ground, where U_m(h) tests for ground in h[A] 1 at some A in K_m. Denote the enlarged row by L_t. It is closed and dominates diag(Z_t) pointwise.

**Claim.** L_t passes J(X) under the small policy removing Q at t for every X candidate at every stage. Only the constant t with a band needs proof. At the final stage n put E_m=b(m) ∪ n(m). Fix a constant C bounding its size. Let p pass H₀ at that stage by persistence.

1. For each l≤C+1 apply p to the linked row with main R_l just proved admissible. By invisibility, eventually a main success for l implies i_l belongs to E_m. Take the largest of these finitely many thresholds. All C+1 successes are then impossible together. Every returned main key therefore has j≤C, even though later readers may use illegal letters. Main omits ground.
2. For those same finitely many readers, linkage of the outputs eventually gives ground at i_j on success j. The auxiliary reader there is below U_m once a≥C+1. Monotonicity gives ground in p(U_m) there. This proves linkage for L_t.
3. If the added test succeeds outside E_m arbitrarily late, choose one such slot per bad copy. Put U_m there only and bottom elsewhere. This passes G(Q_b) at n. For every passing h at a future stage, select a witnessing legal letter per responsive copy and use total and 1. Confinement follows at that future stage, main is empty and support is at most one. Applying p contradicts confinement at n.
4. The original union at an auxiliary could still contribute tokens independently of the added test. Any such contribution requires success at l=1. Repeat step 3 with R₁ at the chosen slot. A key response also requires nonempty input at a legal letter, so the same confinement proof works. The output of p would contain key i₁ outside E_m, again impossible.

Thus support eventually lies inside E_m and is bounded by C. This proves the claim, including C=0. Neither replacing L_t by its smaller diagonal without checking linkage nor using a growing C in step 1 is justified.

### A full input returning an unbounded prefix

Modify f above in copy m. For j=1,…,a, return code(i_j) in main on the earlier all-spikes condition for i_j restricted to the first j letters. At auxiliary i_j use the earlier all-ground-spikes test restricted to the first j letters. Set all other auxiliaries to bottom. Call this row P.

P passes H₀(Q). The previous linkage argument uses only a single failing letter from the relevant prefix, so applies unchanged. For the support proof, assign letter A_j to each successful i_j. These letters are distinct and each is tested at that slot. The row of corresponding spikes with empty main passes S(Q) on every moving letter sequence, with support at most one. Applying the given full g bounds all successes at once. This direct assignment needs no estimate on the number of choices made by g.

For j≤a every spike in the j-th main condition makes R_j return code(i_j). Thus P in main applied to R_j returns key i_j. In particular Z_t[t] applied to that main input and bottom for all remaining inputs returns at least the first a keys. This does not contradict passing at any fixed prefix.

### One closed value and its separating handler

Take the following single closed value Y, using neither m nor any slot index. On D and v return 1 just when the D tag contains the key of T₁ and both calls

```text
v[O] Z_T₁ 0 0       v[O] Z_T₂ 0 0
```

contain ground. Otherwise return 0. The calls use fixed closed arguments and finite positive observations.

In small policy j, at constant D tag T₁ with Q or a band, apply the given passing v at O with total to L_{Tⱼ}, bottom function and bottom input. Its output passes the D predicate. Wherever Y succeeds this output contains ground by monotonicity in the query. Hence Y has eventually empty main and inherits the auxiliary support bound and any confinement. All other D cases are total or give bottom. This proves both small memberships for diag(Y) at every stage.

In the large policy take D at T₁ with Q. Supply a handler v with empty auxiliaries. In main on X,z,u,x return 1 if for **either** private t, the result of z[t] on P's main component, any extra bottom arguments and x contains **all first a keys**. Otherwise return 0. This is a finite test per copy. For every passing z and x the two applications pass Q, since both private options Q are present. By linkage and the constant support bound neither main result can contain a distinct keys eventually. Thus v passes V(Q) at every stage. On both calls in Y the matching private tag succeeds by the prefix calculation. The result in main contains ground in every copy. This refutes transfer for a single closed value repeated even across copies. Only the testing handler and supporting rows vary.

### No closed constructor realizes this witness

There is a separate necessary condition for definability. Enlarge the large policy to W⁺ by allowing **every** candidate at constant N, leaving all other options unchanged. In particular constant O is still free. Then [Ready and typed](../formal/FrontierResearch/Arrays/Typing.lean) apply: the actual interpretation of N under W⁺ is among those candidates. For any closed typing c : A→N, with A any closed System F type, they give

```text
diag(ap (raw N (mark N c)) bot) ∈ N(W⁺) at start.
```

Indeed use bottom at A by [basic](../formal/FrontierResearch/Arrays/Relation.lean). This argument retains all instances through the existing allowed-tag theorem. It concerns the marked interpretation used by constructorPasses.

The separating handler above **still passes** V(Q) under W⁺. Its proof works for every X candidate, using only x at that candidate, z at J(X), the two full private tests and P. The proof for P uses only legal letters and total. Thus the same D and handler refute membership of diag(Y) under W⁺. No closed constructor at bottom can even reproduce these main ground observations arbitrarily late, let alone equal Y. The same reasoning excludes the earlier copy-dependent witnesses as constructor outputs.

This does not prove constructor transfer in general. A handler passing under the original large policy might fail the extra X=N tests of W⁺. In particular, an arbitrary candidate for X need not contain the constructor value or a probe. A remaining counterexample from a constructor would have to exploit that difference. The proof uses no assumption on the recursion body and gives no new equation in System F. The full open law remains unresolved here. The diagonal result uses degree zero, not positive-degree offsets. This follow-up has been checked by ordinary argument only.

## Follow-up: a closed constructor fails transfer

13 December 2026 · continuation from eb4798cd5dd0c999120ec491a214e662e9c5a01b · [#56](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/56)

**No.** For H₀ alone as an ordinary slot at degree zero, even the constructor's own marked value at bottom can pass both small policies and fail the original large policy built with that very value. One extra candidate at X=N blocks the separating handler. The route is to let a typed query read every one-letter request from a probe, then use the handler's X→D input on the constructor value itself.

### Exact extension and typing

Keep S(B), H₀(B), J(X), V(D), N from the start of this note. In the [path table](../formal/FrontierResearch/Arrays/Path.lean) extend the list by the single family H₀(B), erasing its domain G to an ordinary argument slot. The erased Rows path is therefore `.arg .stop`. This is an extension outside the #48 grammar. Use [Policy.big](../formal/FrontierResearch/Arrays/Policy.lean) with this N, the erased path for probes, degree zero, and the original two private tags. In particular the requested indices are the one-letter words [A] = A→vv, where vv = ∀Z.Z. The main probe P_t in copy m on D and v tests D for t and for every A in K_m tests

```text
v[A] select 0 0 contains key([A]).
```

It returns greatest on success, bottom otherwise. Here select[B] h x = h 0, by [Rows.select](../formal/FrontierResearch/Rows/Select.lean). All auxiliary probe slots are bottom. This specifies the actual probes even though the new family has no constructor in Arrays.Path.

Take the allowed positive body F(X)=X. Use the following closed System F terms, expanding all abbreviations and renaming bound variables to avoid capture.

```text
R(B,h) = ΛA.λz:J(A).λu:A→B.λa:A. h (λs:S(B). s[A] a)
Z      = ΛB.λh:H₀(B).λx:N. x[B] R(B,h)
c      = λp:N.ΛD.λv:V(D). v[N] Z (λx:N. x[D] v) p
```

Indeed s[A] a : B, so the input to h has type S(B)→B. The result of R after all arguments has type B, hence R(B,h) : V(B). Then Z : J(N), and the two final inputs to v[N] after Z have types N→D and N. Thus c : N→N. Each type abstraction uses a fresh variable. No term tests a tag. The literal impredicative instance N and the variable instances A,B,D all survive [mark](../formal/FrontierResearch/Finite/Conversion.lean). Lambda annotations do not affect [val](../formal/FrontierResearch/Diagonal/Sound.lean).

Write w = ap (raw N (mark N c)) bot, a single closed model value. The large policy W is big with **diag(w)** as its distinguished row. This definition is independent of any membership claim. In what follows Z and R in model calculations denote their marked interpretations.

### Why both small tests pass

For small policy t, P_t passes N. At any constant D tag other than t the output is bottom. Total is automatic, including all nonconstant cases. At t with a band and final stage n, choose in each sufficiently late copy a word [A] outside the offset and stage. This is possible since their union has bounded size and there are m+4 distinct words. Select passes J(X) for every X at every stage because it applies h to bottom, which passes S(B)→B. Instantiate the given handler at the resulting moving letter sequence with total, select and two bottom arguments. By band invisibility the requested key is eventually absent. Hence the probe output is eventually bottom in all slots, enough for that band. This checks the new case of [witnessPasses](../formal/FrontierResearch/Arrays/Probe.lean) without assuming admission at H₀.

Consequently the interpretation of N in small policy t is allowed at N there, as it contains P_t at start. The free tag O admits every candidate. By [typed](../formal/FrontierResearch/Arrays/Typing.lean) applied to c and bottom, diag(w) passes N there at start and by persistence at every stage. This uses no restriction on type applications and makes no assumption that w passes W.

### A full H₀ input exposes both probes

Let S₀[A] ignore the term and give paint([A]), with code([A]) in main, greatest at auxiliary [A], and bottom elsewhere. Use [cons](../formal/FrontierResearch/Finite/Pack.lean) on the raw type argument and code(vv) followed by [component](../formal/FrontierResearch/Rows/Pack.lean) at each slot. This is closed and has finite positive dependence. On every legal sequence it gives exactly one linked row per copy, so S₀ passes S(Q) at every stage. Define h₀(g) = g S₀ pointwise. Then h₀ passes H₀(Q) by the arrow test at every stage.

In main at each private t and every copy, evaluate Z[t] h₀ P_t. The probe receives the matching tag and R(t,h₀). For every requested A the main reply is

```text
R(t,h₀)[A] select 0 0 = h₀ (λs. s[A] 0) = S₀[A] 0 = code([A]).
```

Thus the result contains ground. No selector behavior is needed here because R ignores z and u. Bottom at the last input does not erase the letter. This is why the off-spine choice matters. S₀ would fail a bounded band that misses some request in each late copy, by choosing those letters. We only use it at Q.

### The separating handler

Take D at O with the [accessible-tree candidate](../formal/FrontierResearch/Arrays/Exclusion.lean) requiring an accessible main answer in all sufficiently late copies. Define v independently at each slot by [Observation.step](../formal/FrontierResearch/Joins/Observe.lean) with the following test. On v[X] z u x require the key of N in the supplied tag and ground in z[t] h₀ P_t for **both** private tags t. Here use the main versions of h₀ and P_t inside the local test even in auxiliary slots. Return grow(u w) on success, bottom otherwise. The tag and application observations are finite positive tests, and w is fixed before defining v. There is no recursive definition of v.

Check v at V(D) under W, at all future stages. Fix any legal X tag sequence and candidate q, then passing z,u,x at their successive stages.

* If q contains diag(w) at start, apply u to that row by persistence. Its result is eventually accessible in main. Adding a node preserves accessibility and bottom passes too.
* If q contains P_t at start, apply z at t with Q, h₀ and P_t. The result passes Q so eventually omits ground in main. The conjunction eventually fails.
* These cases cover every candidate at constant N. A different constant tag fails the N test. A nonconstant sequence has only total, already covered by the first case.

In any copy let y = w[O] v in main. Evaluation of c at bottom gives

```text
y = v[N] Z (λx:N. x[O] v) 0
  = grow(w[O] v)
  = grow(y).
```

Both probe tests succeeded by the calculation above. [Diagonal.noFix](../formal/FrontierResearch/Diagonal/Test.lean) rules out accessibility of such a y. This happens in every copy, contradicting the required eventual accessibility if diag(w) passed N. Thus it fails W at every stage.

### The exact missing option

At constant X=N let q₀ contain only the all-bottom row at every stage. This is a candidate in W⁺. Use the actual arguments Z, u = λx:N. x[O] v and bottom. They pass the handler's three argument tests for q₀. Indeed the only x is bottom, so Z[B] h x and u x are bottom by application, for every B, h and future stage. Nonetheless the same main observations succeed on the probes and the output has the same inaccessible cycle. Thus adding **just q₀** at N already rejects this handler. It was genuinely absent in W: the cycle excludes w = bottom by accessibility of bottom, and the successful Z tests exclude either probe being the bottom row.

The previous witness was rejected even with all N options and so could not come from a constructor. Here the test of Z uses the hidden X argument, specifically its action on each probe. Giving X the bottom-only candidate removes precisely those obligations. This explains why the earlier nonrealizability argument does not extend.

### Limits and falsification

* The policy depends on the actual w. Choosing a different distinguished value in the definition of W would not prove this failure. The definition of w uses neither the policy nor the testing handler.
* A constant choice of X tag is insufficient in the proof that v passes. Sequences mixing N and other tags can trigger the gate infinitely often. Total contains diag(w) even for those sequences.
* The ordinary path has depth zero. If a longer word is requested, R ignores the selector and cannot distinguish two suffixes for the same A with h₀ as above. This calculation makes no positive-degree claim. At the earlier G input there is also no typing for applying h to λs.s[A] a in the displayed position. The #48 theorem is unaffected.
* This refutes a universal **transfer** assertion already at F(X)=X. It supplies no recursor, no proof of the raw open βη law, and no answer to the full problem. Neither the candidate test nor the cycle is a new conversion rule.

### Scoped verification

[Constructor.lean](../formal/FrontierResearch/OffSpine/Constructor.lean) checks the above result in namespace F17.OffSpine. It imports Arrays.Bands, Rows.Probe and Joins.Observe. Since H₀ is outside Arrays.Path, large and small specialize the policy formulas locally, using the same alphabet, options, candidate definition, erased probe and actual marked value. This is not a counterexample to Arrays.transfer on its own grammar.

* counterexample combines the closed typing, both small memberships at all stages and large rejection at all stages. privateTags is supply 1 1, containing the two tags of Rows.reserved [].
* comparison proves that w passes W⁺ and that the same handler passes W and fails W⁺, at each stage. extra rejects the handler under any policy admitting q₀ at N. missingOption proves its absence from W.
* Local check PASS with Lean 4.33.1 on arm64-apple-darwin24. From formal use `lean -j1 FrontierResearch/OffSpine/Constructor.lean` with compatible compiled imports on LEAN_PATH. Used the existing TLCA-17-arrays build. Compared the 227 transitive project import sources with that checkout and checked for corresponding compiled modules. Final source was also checked via `lean -j1 --stdin` with theorem and axiom readback appended. typed uses propext. extra uses propext and Quot.sound. counterexample, comparison and missingOption use propext, Classical.choice and Quot.sound.
* No fresh dependency build, independent review, separate kernel replay or integration audit in this attempt. Those remain with the lead.

The next question is whether a different probe can prevent this typed query from supplying all answers while still admitting the probe in a smaller policy and detecting it in the large one.
