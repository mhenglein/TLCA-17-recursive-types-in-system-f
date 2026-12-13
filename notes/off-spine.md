# The two smaller tests together do not imply the large test

13 December 2026 · 17-off-spine · [#56](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/56) · base 9ab9bb573cb9503bed5710848ceddc6aeda2771d · scoped Lean checks, pending independent review

**Latest result.** [A fixed #48 list alongside H₀ defeats constructor transfer at every positive constant capacity](#mixed-inputs-and-a-limit-for-every-fixed-capacity) for the displayed word probes. The constructor depends on the capacity. An ordinary proof extends the exclusion to flat mixed inputs. Lean checks the minimal lift failure, the counterexample's source typing and the two counting steps. See also the [Lean open-law result for one fixed finite operation](#a-support-bound-for-every-finite-arity) and [single H₀ result](#checked-constructor-transfer-and-open-law-exclusion).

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

## Two letters restore constructor transfer for H₀ alone

13 December 2026 · continuation from 97ef598fe565731dc459e89b7cd6e78c49dfa6b0 · [#56](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/56) · ordinary proof pending independent review

**Claim.** Keep the single input H₀, with no further inputs in J. Change the probes as below. Every closed constructor c : L→N, for any closed System F type L, now passes the large N test at bottom. This includes the preceding counterexample. The proof uses syntax. It does not assert transfer of arbitrary closed model values.

The route is to make the selector carry a second letter. A passing semantic handler can combine the letters. For a program, first reduce the obligations at D to tests of queries at a fresh B. Inside a B computation, bound the term argument of every terminal lookup by greatest. Even under higher-order inputs and nested probe calls, this leaves at most **one free letter** influencing the resulting upper bound. A full passing answer cannot then cover all pairs.

### The new tests

Use exactly the S(B), H₀(B), J(X), V(D), N and the [large and small formulas](../formal/FrontierResearch/OffSpine/Constructor.lean) from the degree-zero counterexample. Retain the alphabets K_m, both private tags, O, Q, Q_b, stages, and the marked interpretation. Write [A,C] for the index A→(C→vv), with vv = ∀Z.Z. A and C range independently over K_m, repetitions included. All applications in the display are model applications. Zero denotes bottom at the required type.

```text
sel_C[B] h x = h (λs. s[C] 0)
ask(v,A,C)   = v[A] sel_C 0 0
P_t[D] v     = greatest if D contains the key of t and
                 for all A,C in K_m, ask(v,A,C) contains key([A,C])
               bottom otherwise
```

The last line defines the main slot. P_t is bottom in all auxiliaries. Replace **both** probes everywhere including the candidate options at N. No tag changes. At constant N allow q exactly when q contains diag(w) or some P_t at start, with w the marked c applied to bottom. At constant private t allow total, Q and the bands. The small policy at t drops just Q there. Unless specified otherwise bands retain degree zero. Degree one also works because a_m² eventually exceeds any fixed multiple of a_m plus a constant, where a_m=m+4.

Each selector is closed in the token model by abstraction, application and constants. The pair test is finite in each copy. No test asks for nonmembership. At X tagged A, sel_C is the denotation of an open typed expression of type J(A), with a fresh variable of type C valued at bottom. This remains true with A,C distinct fresh type variables even when their assigned tags coincide. For arbitrary X candidates and moving C, sel_C passes J(X) in either policy. Indeed λs.s[C] 0 passes S(B)→B by instantiating s at C with total, at every future stage. Then apply the given h. The last argument is ignored.

**Small membership.** At D=t with a band, after receiving v choose a pair outside b(m) ∪ n(m) in every sufficiently late copy, and any legal pair in early copies. Instantiate v with the sequence of first letters and total, the selectors for the second letters and the two bottom arguments. The answer belongs to the band at the current stage n. Eventual invisibility of the missing key gives eventual bottom of the entire probe row. This suffices for the band. Other constant tags give bottom and nonconstant sequences admit only total. Thus P_t passes N there. As before, this makes the small policy ready for typing every c.

**Large failure.** At D=t with Q use the following handler, with h_A and s_A given slot by slot.

```text
s_A[C] y     = paint([A,C])
h_A(g)       = g s_A
v_t[A] z u x = z[t] h_A 0
```

Here paint returns the index code in main, greatest at the matching auxiliary and bottom elsewhere. On raw arguments use component(cons A (cons C (code vv))) from [Rows.Pack](../formal/FrontierResearch/Rows/Pack.lean). Finite positive dependence and closure follow as for one letter. For moving A,C, s_A returns one linked row per copy, so passes S(Q). Thus h_A passes H₀(Q). In v_t, the test of z is permitted since Q is available at t and bottom passes every X. This proves v_t passes V(Q) even at later stages. Yet every ask returns exactly the requested paint row. Hence P_t returns ground in main everywhere on this handler, whereas any passing N row eventually omits it on the same test. In particular the observations on the identity needed in [Exclusion](../formal/FrontierResearch/Arrays/Exclusion.lean) still work.

The old selector h 0 would lose the second letter. Requiring the same answer to display all second letters would already contradict Q for a passing large handler. In the new test the earlier typed R ignores sel_C and therefore cannot answer all second letters at fixed A on h₀. We next rule out *all* typed workarounds for this carrier.

### Conventions for the program proof

Use ordinary explicit System F β-normal forms, prior to marking. The finite type N has no proper subtree closed in isolation. In particular ∀Z.Z→B still mentions B. Consequently [mark commutes with substitution](../formal/FrontierResearch/Finite/Tag.lean) and [preserves conversion](../formal/FrontierResearch/Finite/Conversion.lean). The [raw model](../formal/FrontierResearch/Diagonal/Sound.lean) validates the resulting equalities under every closed-value environment, without a membership assumption. This also permits β reduction inside open test expressions. A type argument U in a normal form has tag given by its variable if U is a variable, N if literally N, and O for any other compound. Thus every tag sequence used below admits total. The unmarked programs have no restriction on instances.

Use fresh term variables to represent supplied values. A bottom variable can have any well-scoped type. Auxiliary variables and the reductions used to order the proof are not additional source constants or conversion rules. Normalization and subject reduction are the usual System F facts. For clarity, the termination argument below gives the erased normalization bound also used for the less immediate inductions. Term β steps survive erasure, and a run of type β steps alone is finite since it removes term constructors.

### Query lemma at a fresh answer type

Fix a free type variable D with a constant allowed tag d. Fix one private t different from d. Allow the following term context:

* a variable v : V(D) and variables of type D, with arbitrary closed rows,
* any bottom variables and any variables of type N assigned the **same** row P_t.

For a fresh B, add h : H₀(B), a finite list of variables s : S(B), and any further fresh type variables called letters, assigned arbitrary legal tag sequences. The bottom variables may also use those types. The other variables above have just their stated types. Use fresh names throughout, including inside the symbolic child below. All semantic inputs are closed model values. In particular D, B and all letters are syntactically distinct.

At any stage, let B have an allowed tag and candidate q. If h and all s pass at q, **every expression of type B in this context passes q**. A total q is immediate. Otherwise the B tag is constant, say b. At b=t, q is Q or a band. Other b can have completely arbitrary candidates. We do not assume downward closure of any candidate.

Here is the entire analysis of a β-normal expression at B. Include all eliminations when identifying its head.

1. A bottom variable gives bottom after any number of eliminations. Neither v nor a D variable can return B, because the atomic result D cannot be further eliminated.
2. At s[U] e, use total at the marked U and the closed value of e. No proof obligation on the type of e is needed for this application.
3. At h g, check g on an arbitrary passing S(B) input at any later stage. Add a fresh s for that input and continue on the normal form of g s.
4. At a probe variable applied first to U, a compound U has tag N or O, so the probe gives bottom after its handler and all further eliminations. For a variable U the result is atomic, hence U must be B and the entire expression is P_t[B] R. If b differs from t this also gives bottom. In the remaining case expand the single symbolic child
   ```text
   R[A] (ΛE.λf:H₀(E).λx:A. f (λs:S(E). s[C] c₀)) u₀ a₀
   ```
   with fresh letters A,C and fresh bottom variables c₀:C, u₀:A→B, a₀:A. Normalize at B. For every assignment of A,C this child's marked denotation is exactly ask on R at those letters. We do not require R to pass V(q) to use the formula.

**Termination of this analysis.** For a natural-number measure only, replace h by λg.g s* with s*:S(B) inert, and each probe variable by the well-typed mock term
```text
ΛY.λr:V(Y). r[I] (ΛE.λf:H₀(E).λx:I. f (λs:S(E).s[I] i₀)) (j[Y]) i₀
```
where I is a fixed fresh type variable, and i₀:I and j:∀Y.I→Y are inert. Erase types. Use a common inert free symbol for these inert arguments, the introduced s variables and bottom variables, after erasure only. Identifying free inert variables cannot change β steps. The resulting term has finite maximum β length by System F normalization. In case 3 a term β step reaches the erased replacement for g s. In case 4 a term β step reaches that for the symbolic child, since the fresh type arguments erase and the bottom variables have the same inert symbol. Further source normalization of the child costs zero or more erased steps. Thus the measure strictly decreases, even with duplicated or nested probes. This is a termination device only. No probe is semantically replaced by its mock.

**The upper bound.** If b≠t, the preceding analysis already proves the lemma by induction. At b=t, construct an upper value E for each node of the finite analysis, slot by slot. Prove these properties together:

* For **all** closed assignments of h and the s variables, even ones that fail their tests, the actual value is contained in E as a token set.
* With other values fixed, E depends on at most one of the free letter variables. This is a syntactic choice of variable for the entire node, independent of the copy and of h and the s values.
* For passing h and s at any stage, both E and the actual value pass q there.

Use bottom in the bottom cases. At a lookup use s[U] greatest, where U denotes its marked tag. Application is monotone and total admits greatest. U reads at most one letter, even if the original compound type mentions several. This discards any hidden second letter in e.

At h g take h applied to the semantic abstraction over the new s of the child's E. This abstraction dominates g on every closed argument by induction, hence as a value by model η and monotonicity of abstraction. This is where a bound only on *passing* s would be inadequate. The free letter set does not grow. Both the actual g and the upper abstraction pass S(B)→B by the child's membership assertion at each later stage. Applying h proves the two required memberships **separately**.

At the live probe use the same finite conjunction as P_t, now testing the child's E at each pair of local letters. Return greatest on success in main and bottom elsewhere. This dominates the actual probe by the first induction assertion. Its free letter set is contained in the child's set with A,C removed. These upper functions are closed and have finite positive dependence on their semantic arguments: use application and abstraction as in [Tags.Meaning](../formal/FrontierResearch/Tags/Meaning.lean), and finite conjunction at a fixed copy. More explicitly, composing with finitely dependent inputs preserves each token test. For abstraction and a requested output token, use its fixed closed domain hull as the extra input and test the codomain token. At a conjunction concatenate the finite witnesses. This justifies application to the upper abstraction, including on arbitrary closed inputs.

For membership at that probe, hold the external assignment fixed. Evaluate the child's E just once with A=C=O as tags. This is a passing q answer by induction and hence is in Q. There is a constant bound on its eventual number of main keys by linkage and bounded support. If the conjunction succeeds in copy m, fix the one relevant letter of A,C at O and vary the other through K_m. If neither is relevant, fix A. The evaluated child is unchanged, yet must contain at least a_m distinct keys by injectivity of [A,C]. This contradicts the bound eventually. Thus both the probe's upper answer and its actual answer are bottom in every slot in all sufficiently late copies. Both pass q, including at a band. This uses eventual bottom only at the private tag, never at an unrestricted candidate. The induction proves the query lemma.

### Termination at the outer answer D

Here we must handle higher-order reuse in v[U] z k p. Merely inducting on syntax size would fail at k p. Use a separate measure on type erasures, treating v as a distinguished free constant V and all fresh inert term variables as a constant o. In addition to ordinary term β, allow under all contexts
```text
V z k p → k p       V z k p → k o.
```
These are **only** edges for a termination measure. No equality of interpretations is asserted.

Here are details of the normalization argument. On erased terms use reducibility candidates consisting of strongly normalizing terms, closed under one-step reduction, and containing every neutral term whose immediate reducts all belong. Neutral here excludes abstractions and V headed applications with fewer than three arguments, including bare V. Variables and o are neutral. The entire strongly normalizing set is a candidate. Nonempty intersections preserve the conditions. For candidates U,R the set of f sending each term of U by application into R is a candidate:

* Applying to a fresh variable shows normalization of f. Reduction closure follows by reducing the function.
* For neutral f with all reducts in this function set, take x in U and induct on its maximum reduction length. The application f x is neutral and has only reductions of f or x, since f cannot be a partial V or an abstraction. All reducts belong to R by hypothesis and induction.

Interpret arrows as these function sets and universals as intersections over all candidates. Substitution of a type is interpreted by assigning its interpretation to the type variable, by structural induction. The usual substitution induction for typed terms now applies. Variables use the assignment, application uses the function set, type application uses the intersection, and type abstraction uses freshness for the context. For a lambda body M after substitution of the other variables, we have M[x:=u] in R for every u in U. Taking x itself gives normalization of M. Then (λx.M) u belongs to R by neutral expansion and induction on the sum of the reduction heights of M and u. The root reduct belongs by assumption. Reductions of M preserve the substitution hypothesis by reduction closure, since the added rules are stable under substitution. Reductions of u stay in U.

Finally V realizes V(D) for every assignment to D. For arbitrary X candidate U, z in the interpretation of J(X), k in U→D and p in U, both root reducts of V z k p belong to the D candidate since o belongs to U. Reductions within the three arguments are covered by induction on the sum of their heights. Neutral expansion applies at exactly three arguments. All other context variables may be sent to inert symbols. This proves strong normalization for the required erasures. The relation is finitely branching, so maximum lengths exist. Omitting the extra rules gives the ordinary erasure argument used for the query lemma.

### Every constructor passes

To test N, fix any later stage, tag for D, allowed candidate dQ and passing v at V(D) at the stage of application. Total is immediate. Otherwise D has a constant tag d. Choose t private different from d. Keep this choice throughout, including on recursive proof obligations.

We show that every D expression in the outer context of the query lemma (before adjoining B,h,s and letters) passes dQ at the current or any later stage. Require the D variables to pass there and v to pass there. Bottom variables are arbitrary in type, valued at bottom. Probe variables of type N are assigned P_t. Use induction on the maximum length just proved. Normalize first, which does not increase that length. At atomic D, a bottom head is harmless, a D variable passes by assumption, and a probe head cannot fire. Its first instance is either D or a compound and none of d,N,O is t.

The only remaining head is v[U] z k p. Choose the candidate for X as follows. This choice uses the **syntactic** U, not equality of the assigned tags alone.

* If U is D, use dQ. The actual p passes dQ by induction since it is a subterm of the strict reduct k p. To check k on any passing input at any later stage, introduce that row as a fresh D variable. The obligation k applied to this variable has erasure k o.
* If U is literally N, use at every stage precisely the rows bottom, the current value of p, and P_t. This constant candidate is allowed at N because it contains P_t at start.
* Otherwise U is a compound tagged O: D is the only outer free type variable. Use at every stage just bottom and the current value of p. Every candidate is allowed at O.

In the last two cases p is admissible by construction. The environment and the value of p stay fixed as stages grow. The k obligations use k p, k on a fresh bottom variable of type U, or k on a fresh probe variable when U=N. Each decreases the measure by one of the displayed edges. The added variables meet the context requirements. None of this requires p to be small syntactically or to have a previously known interpretation at N.

For z, at arbitrary future stages and every B test, give it the actual passing h and the selected X input. Represent that last input by p itself, a fresh bottom or probe variable, or a fresh D variable as appropriate. The expression z[B] h applied to this representative is precisely a B expression covered by the query lemma. Its denotation agrees by application and substitution, even if p contains further calls to v. Thus z passes J(X). Applying the given membership of v proves the D result. Both inductions are well founded separately: the query lemma never calls back to the D induction.

Apply this result to c p₀ [D] v with p₀:L a bottom variable. This gives N membership of the single marked value at bottom for **every** closed typed c. It proves the requested constructor conclusion directly, without needing small membership as a premise.

### Consequence for the open law

Set w to that value. The large policy now admits its own interpretation of N at N, since this contains diag(w) at start. It is free at O. Apply [Arrays.typed](../formal/FrontierResearch/Arrays/Typing.lean) to any putative recursor. At the fresh Y choose O and the eventual accessible-tree candidate. Use the [same observation step](../formal/FrontierResearch/Joins/Observe.lean) in main in each copy, testing the N tag and, for **each** t, ground in (j P_t)[t] v_t. The observations are finite positive and succeed on the identity by large failure above.

For a passing map j:X→N, if the X candidate contains diag(w), the recursive argument applied to w is eventually accessible. Otherwise at constant N the candidate contains a probe at start, and j applied to that probe must eventually fail the corresponding observation by its N membership. Other constant tags miss N, and nonconstant sequences have total. This verifies the step just as in [Arrays.accessible](../formal/FrontierResearch/Arrays/Exclusion.lean), without using its body argument. The marked raw open computation at bottom forces the answer to equal a node with itself as child in every copy, impossible in any sufficiently late copy by [noFix](../formal/FrontierResearch/Diagonal/Test.lean).

Hence for this N the ordinary argument excludes the two closed programs with the open law for every System F body F(X) with at most X free. All type instances and both β and η rules remain available. This is a carrier-specific result. Extra inputs to J can add new B heads or ways to combine letters. There is no claim here for such lists or for arbitrary carriers.

### Checks, adversarial cases and remaining review

[Pairs.lean](../formal/FrontierResearch/OffSpine/Pairs.lean) verifies the following in F17.OffSpine.Pairs.

* control compares the very same w, at every stage. It fails the old large policy, passes the new large one, and each replacement probe passes its small test and fails the new large test. restored allows any distinguished row. The concrete policies keep degree zero. The general admission lemma admit permits degree one.
* thin proves the counting step even if the dominated direction changes with the copy. oldAsk and oldQuiet verify the first-letter dependence and the consequent failure to cover all pairs for the preceding typed reader.
* Scoped Lean 4.33.1 PASS using the same compatible imports as the preceding check. From the OffSpine directory with that LEAN_PATH, the command was `{ cat Constructor.lean; tail -n +2 Pairs.lean; } | lean -j1 --stdin` with readback commands appended inside the braces. This checks both sources together, omitting only the second file's import of the first. Read back control, restored, admit and thin. Each uses propext, Classical.choice and Quot.sound. Separate module compilation, fresh kernel replay and integration audit remain with the lead.

At this checkpoint the syntax proof and open-law consequence were ordinary arguments. The later Lean proof takes a different route. The main attacks on the syntax proof were the following.

1. A terminal s[U] e may depend on both letters via e. Only its upper value forgets e. Downward closure would give a false shortcut for linked rows. This is why the argument checks actual applications separately and proves domination on all closed inputs.
2. A nested probe may duplicate the reader and change both of its bound letters. The induction analyzes one symbolic child with fresh variables, then quantifies over its values. No step fixes the two tag sequences before taking a bound required to hold for different sequences.
3. The minimal X candidate cannot be used for a variable D merely because its tag happens to be O or N. The D branch uses its given candidate and separately proves membership of p. The erasure measure handles both duplication of p and arbitrary fresh D inputs.
4. The full handler combining both letters is a real counterexample to any dependency claim for arbitrary semantic handlers. It receives the second letter via z. The normal-form restriction applies only in the indicated source context, after substituting the selector for z.

Next question for review: can the normal-form and upper-value inductions be checked independently, especially the all-closed-input inequality under h and the two distinct termination measures?

## Checked constructor transfer and open-law exclusion

13 December 2026 · continuation from 5604e1b62557ab1d91fd1561a8fdd97c63b9b6eb · scoped Lean verification, awaiting independent review

For the two-letter probes and **only H₀** as the extra input, Lean proves both statements below in `F17.OffSpine.Transfer`. Here `start N (mark N c)` evaluates the marked constructor at bottom. The row y used by the policy is arbitrary, even before we choose it to repeat this value.

```text
S(B) = ∀Z.Z→B                   H₀(B) = (S(B)→B)→B
J(X) = ∀B.H₀(B)→X→B             V(D) = ∀X.J(X)→(X→D)→X→D
N    = ∀D.V(D)→D

constructorPasses
  Has 0 [] c (a.arr N) →
  ∀ y n, Arrays.holds (Pairs.big y) N Arrays.initial n
    (Arrays.diag (Diagonal.start N (Finite.mark N c)))

noRule
  Has 0 [] c (a.arr N) →
  Has 0 [] r (Interaction.recursion N f) →
  ¬ Algebra.Law N c r
```

Take any System F body F with at most X free. Use a = F(N) and f = F(X) in the step context Y,X, with X at index zero. This gives exactly the typings and raw open βη law in [Target and route](#target-and-route). In fact the theorem needs no relation between a and f. There is no small-test premise, positivity condition, bound on type instances or restriction on duplication.

### What replaced the two inductions

The earlier route asked for a bound on B computations and a termination measure for calls returning D. Two shortcuts are unsafe. An actual B answer can read another letter through a term argument. Also, changing D's assigned tag to N does not change D's assigned predicate. We keep a separate upper bound for B and carry the assigned predicate throughout. One induction on explicit System F typing then handles nested programs. The proof does not formalize or rely on either earlier normalization argument.

**Test environments.** [Tests.lean](../formal/FrontierResearch/OffSpine/Tests.lean) defines a base world and one query world for each ordinary array candidate q. We may advance the stage, stay in place, or move from base to a query. Once in a query we cannot leave it. A value is a family depending on a slot, an environment e of model values and a list ℓ of letters, both indexed by naturals. A sound family has closed outputs on all raw inputs and reads only a finite prefix of e and ℓ, uniformly in the slot. At base this prefix has length zero. So every sound base family is a lifted closed row (`lower`).

Predicates contain bottom and persist under these moves. Arrows and universal types test at every reachable world and later stage. Arrow arguments must also be sound. Write down(p) for testing p at base on lifted rows. Write root(q) for requiring q on lifts at base and nothing at queries. Then down(root(q)) = q.

Choose one private tag i. At base allow constant tags a other than i with predicates p such that the ordinary large policy admits down(p) at a. At query q allow legal constants other than i with any predicate, and fresh letter projections with the unrestricted predicate. Allow i there only with the answer predicate B(q) below, when q is non-total and allowed at i by the large policy. This rule persists. In particular a fresh letter may take the value i without giving a program the answer test of i.

**The B obligation.** An environment supplies a closed S row at each index. For it to pass, each row must return q on every legal moving tag and every closed term row. This follows for ordinary passing S rows by choosing total at that tag. A letter table gives legal letters per copy, shared across slots of that copy. A family is live if it returns q at all later stages under all passing environments and legal tables. B(q) requires both a live actual family and a live upper bound. The bound must be closed on closed environments, have finite positive dependence for model abstraction in e, and depend on at most one letter coordinate. It must dominate the actual output on **all** closed environments and arbitrary letters. Passing of the actual output is checked separately. Linked rows need not be downward closed.

**Lifting H₀.** [Input.lean](../formal/FrontierResearch/OffSpine/Input.lean) supplies an S argument by reading e at a fresh index k. A raw projection alone fails the soundness requirement on nonclosed inputs. The actual projection uses bottom there and agrees with e on closed inputs. Its lookup bound uses the raw projection and greatest in place of the term argument. This bound is monotone in the argument and reads at most one letter, since each permitted tag is constant or a projection.

Given an auxiliary g of type S→B, take k beyond its support and apply it to that projection. Obtain a live result and its bound u. Varying e at k shows that g at a passing environment passes the ordinary S→B test (`functionPass`). Abstracting u over k gives another passing function (`bindPass`). This function dominates g. For each token, insert the closed hull of its domain at k and use model η (`bindBound`). Restricting domination to passing S inputs would leave this step unjustified. Apply the original ordinary h separately to g and to the abstracted bound. This gives both live results and preserves domination and the one-letter bound (`liftH`).

**Nested probes.** In [Nested.lean](../formal/FrontierResearch/OffSpine/Nested.lean), take a sound passing reader R at the private query. Choose k and k+1 beyond its support. Test R at projection k with the selector reading projection k+1 and both bottom arguments. The selector passes by applying its h to a lookup at the second projection (`selPass`). Thus this single symbolic child has an upper bound u before either letter has been fixed (`childSafe`).

For each local pair A,C, replace those two coordinates by A,C. This keeps R fixed. Test the corresponding key in u and take the finite conjunction over pairs in main, with bottom in auxiliary slots. This family dominates the probe answer (`majorize`), has finite positive dependence and still uses at most one external letter. At a passing environment put O in both fresh positions. The resulting u passes q. Since u uses at most one letter, either all (A,O) or all (O,C) give this same value. The counting lemma `Pairs.thin` rules out coverage of every pair eventually, for the full candidate and for bands. Thus the bound and the actual probe are both eventually bottom (`pairBoundQuiet`, `nested`). Other constant tags miss the probe and projections have unrestricted result. This proves `probePass` at base.

**Typing and transfer.** [Typing.lean](../formal/FrontierResearch/OffSpine/Typing.lean) checks all five rules by induction on `Has` in `fundamental`, using type weakening and substitution from Tests. A marked type instance is a variable with its assigned predicate, literal N with its interpretation, or another compound marked O. Literal closed tags ignore even arbitrary raw letter assignments. O allows every predicate. The interpretation of N is allowed at N because its projection contains the private probe at start by `probePass`. This argument does not presuppose constructor transfer.

[ConstructorTransfer.lean](../formal/FrontierResearch/OffSpine/ConstructorTransfer.lean) crosses between the two relations only where needed.

1. For a lifted J argument at base and an ordinary non-total answer test q, enter query q with B(q). The tag is constant. Lift h by `liftH` and the X input by persistence. Evaluate the live answer at bottom S rows and the constant N table to recover q (`transferJ`). Total is immediate.
2. For X→D with D interpreted by root(q), stay at base and project the result (`transferK`).
3. An ordinary passing V handler therefore lifts at root(q). If its final answer is at base, every preceding test was at base. All sound arguments are lifts, and the projected X predicate is allowed by the base rule. Use the two transfers and the ordinary handler. A final answer at a query has no obligation (`liftV`).
4. For each non-total outer test, choose i different from its constant tag. Apply the typing theorem at bottom, that tag with root(q), and the lifted handler. Project the result. This proves `constructorPasses` at every stage.

### Open law and negative controls

[Exclusion.lean](../formal/FrontierResearch/OffSpine/Exclusion.lean) takes y to be the repeated marked constructor value w at bottom. Constructor transfer makes the ordinary large policy ready for `Arrays.typed` on r. At fresh Y use O and the eventual accessible-tree candidate. The step observes the N tag and tests both probes with their separating handlers. The identity succeeds on both. At constant N, if the X candidate contains y at start, the recursive argument on w is eventually accessible. Otherwise it contains a probe at start, so a passing X→N map eventually fails that probe observation. Other constant tags miss N. Nonconstant tests have total and contain y. This proves accessibility in sufficiently late copies without using the step's body argument.

The literal N passes the rigidity check. Hence `Finite.transport` applies to the raw open law. In any sufficiently late copy, `Observation.self` would identify the answer with a node having itself as child, contradicting `Diagonal.noFix`. This proves `noRule`.

* `directional` refutes transfer of unrestricted values from the auxiliary N test to the large one. The same private probe passes the first and fails the second. The earlier `Pairs.control` also checks the typed one-letter counterexample against both policies and the two-letter repair.
* `inhabited` checks the earlier constructor and a recursor typing for F(X)=X. The contradiction concerns the equation even when both types have inhabitants.
* The checked result concerns exactly this N with the degree-zero pair policy. Additional J inputs would require their own lifting arguments. No conclusion follows for arbitrary carriers or the whole of Problem 17.

### Verification and handoff

Scoped Lean 4.33.1 on arm64-apple-darwin24.6.0. Compared 227 transitive project dependency sources byte for byte against the existing TLCA-17-arrays build tree and checked the corresponding compiled modules were present. Used local links to these compiled dependencies under the ignored results/off-spine/work directory. Built each OffSpine module separately in dependency order with the following commands from the worktree root, with those links in place.

```sh
cd formal
export LEAN_PATH=../results/off-spine/work LEAN_NUM_THREADS=1
for m in Constructor Pairs Tests Input Nested Typing ConstructorTransfer Exclusion
do
  p=FrontierResearch/OffSpine/$m
  lean -j1 -o "$LEAN_PATH/$p.olean" "$p.lean" || exit 1
done
```

Read back the imported statements in a separate `lean -j1 --stdin` session. The axiom reports for `liftH`, `nested`, `probePass`, `fundamental`, `transferJ`, `liftV`, `constructorPasses`, `noRule` and `directional` list only `propext`, `Classical.choice` and `Quot.sound`. For `inhabited` they list only `propext` and `Quot.sound`. A fresh dependency build, independent kernel replay, shared imports and audit remain with the lead. Review should check the carrier and source-law match first, then the directions of transfer in `liftH` and `liftV`.

## Lifting the inputs of #48

13 December 2026 · continuation from 3e818e2852ab4cf1c0ea52aba4a08119291ee064 · ordinary proofs with selected Lean checks below

**The direct extension fails already for the list H₀, B→B→B.** The binary input can take union. It breaks the lift, and with H₀ a closed typed constructor can exploit it. The obstruction is to this proof of transfer. It supplies no recursor equation.

There is a positive result for arbitrary lists with a restriction at positive positions. It includes the first two inputs of [the #48 control](../formal/FrontierResearch/NegChoices/Control.lean). Count an ordinary argument as one position and the whole block ∀Z.Z→ as one position. Count along the result spine down to B. Start each H positive. Switch sign on entering an ordinary arrow domain. The Z argument of a block is just the bound variable. The following are equivalent for a #48 input.

1. Every positive spine has length at most one.
2. Every closed ordinary passing row lifts at that input in the query relation below, for all stages and ordinary answer candidates.

Here a closed row means closed in the model at each slot. It need not be definable. For the reverse direction a single candidate, full Q, suffices. The equivalence concerns this specific relation with one letter in each upper bound. It places no necessary condition on general System F solutions.

### Falsification by input shape

The unrestricted grammar in [#48](negchoices.md) is

```text
R ::= B | M → R
M ::= B | R → M | ∀Z.Z → M
H ::= B | M → H | ∀Z.Z → H
```

A simple domain in Arrays.Path is also an M. Read ordinary arrows on one result spine as a list. The following tests examine all ways of building a positive spine. The proofs work with alphabets of distinct legal tags growing as m+4, including O, N and both private tags. Replace N throughout by the actual list carrier.

| Positive spine | Test | Result |
| --- | --- | --- |
| B | The given row itself bounds its lift. | Pass |
| ∀Z.Z→B | Bound the term by greatest, preserving the single chosen letter. | Pass |
| M→B | Reconstruct an ordinary passing upper at M, then apply the row twice, to the actual argument and its upper. | Pass if all positive subspines in M pass |
| At least two ordinary arguments | Extract a B from each of two arguments and take union. | Fail |
| At least two choice blocks | Paint both chosen letters and take union. | Fail |
| An ordinary argument and a choice block, in either order | Union the extracted B with the painted letter. | Fail |
| Failure inside an ordinary domain | Supply the failing positive row to a test in that domain. | Fail |

For example G = S→B and H₀→B both pass. In the latter H₀ occurs negatively and has the #48 form R→B with R = G. The third control ∀Z.Z→G fails by the mixed row of the table. Its lift failure alone does not settle constructor transfer for that particular three-input control.

**Proof of failure.** Use Q. At fresh projections 0 and 1 let the two rows paint the indices ℓ(0)→vv and ℓ(1)→vv, respectively. Each family is sound, live and its own smooth single-letter bound. Their union is live by stability of Q. Suppose a live bound depends only on coordinate k. Fix a passing bottom environment and the all-N table. Vary just one of 0 or 1 different from k. Pointwise domination puts every letter key in the fixed upper main value in every copy. Eventual linkage then needs at least m+4 active auxiliaries in copy m, contradicting the fixed support bound. This uses one live table throughout the count. [Branching.lean](../formal/FrontierResearch/OffSpine/Branching.lean) checks `ordinary`, `fails` and `noLift` for binary union.

For any two positions, ignore the rest. To extract a B from M, supply bottom at every ordinary argument, O with total at every choice and bottom at the corresponding term. This passes by elimination at the current stage. To insert a B into M, return it constantly through all introductions. Thus at a selected ordinary argument supply the constant family returning its designated paint. At a selected choice instantiate with that projection and unrestricted predicate, and give bottom. Use the operation [letters](../formal/FrontierResearch/OffSpine/Constructor.lean) at the choice, so the painting works on every legal moving sequence. All these operations have closed outputs by model abstraction, application and finite positive dependence. In particular the test row itself is constant in the symbolic variables. Its ordinary answer is a union of two Q rows at the final stage. Its auxiliary answer is the impossible union above.

To propagate failure outwards, suppose a positive R in a negative M fails. The row r witnessing failure passes ordinarily. We have sound passing symbolic arguments under which r returns the bad union. Make the surrounding positive row consume M by applying it to r at that position, with bottom and O elsewhere as above. At the M position supply a symbolic function that takes this R argument, runs it on the recorded symbolic arguments and returns that B, ignoring all other inputs. It passes because its R argument must pass in the auxiliary relation. Its support in the environments is finite and its applications to closed values are closed. On the actual r it returns the same bad union. Repeat over each intervening pair of domains. This proves necessity including the negative choices on the way down. No arbitrary row has been assumed to be a source program.

### Extending the query environment

The permitted part of the grammar can be written as follows, with fresh Z in every block.

```text
R ::= B | M → B
M ::= B | R → M | ∀Z.Z → M
H ::= R | ∀Z.Z → B
```

Take any finite list of such H and one or more H₀ in any order. Use the displayed J,V,N from the previous proof, now with this entire list before X in J. Designate one H₀ for the selector. Keep the pair probes with this selector ignoring the other arguments. Keep the degree-zero bands, or degree one when the largest #48 spine depth is one. Both leave a pair missing eventually at every band and stage. The legal tag and N options are unchanged apart from the new N and probes. No restriction is imposed on F, either program or the types used for instantiation.

Keep [Tests](../formal/FrontierResearch/OffSpine/Tests.lean), changing what e supplies. Reserve infinitely many distinct indices for each R occurring in the grammar and for S. This is possible by enumeration. A passing environment at stage n supplies closed ordinary rows passing their assigned types at n with answer q. Use the ordinary large policy. All these memberships persist. S membership is equivalent to lookup at every legal sequence on every closed term row, by total and persistence. The same elimination of the newly bound variable works at every ∀Z.Z→M. It never occurs in M. The constant bottom environment still passes. Domination still quantifies over all closed environments without membership restrictions. Soundness of actual families still concerns all raw environments.

Call a family live at type T if every evaluation at a later stage in a passing environment and legal letter table passes the ordinary T test there. At B keep the same predicate of actual liveness and a live upper, closed on valid environments, smooth in e, depending on at most one letter coordinate and dominating on every valid e and arbitrary ℓ. The bound need not be sound on invalid environments. All arguments to the auxiliary arrows are sound as before.

Prove these statements together by structural induction.

* At R, a sound family agreeing on valid environments with a closed, smooth, letter-independent live family lifts. In particular this covers a fixed ordinary row and a fresh R projection. Use the cleaned projection as actual and the raw one as upper.
* At M, a sound auxiliary passing family f is live and has an upper with the four B properties just stated, live at M.

At B both statements are immediate. At R = M→B take an arbitrary sound passing argument at a future stage. By induction it and its upper pass ordinarily at all evaluations. Apply the actual function to the actual argument and its letter-independent representative to the upper. This proves both live tests separately. Monotonicity, closure and finite positive dependence give the remaining properties. Only the argument bound can contribute a letter.

At M = R→M′ choose a fresh R index k beyond f's support and apply f to the cleaned projection there. The first induction statement makes that projection admissible. Apply the second induction statement at M′. For actual liveness at an arbitrary future application, replace e(k) by the supplied passing R row, leaving f fixed. For the upper abstract the child upper over e(k), as in [bind](../formal/FrontierResearch/OffSpine/Input.lean). The same replacement and model β give liveness. Smoothness gives closure of this abstraction on valid environments and smoothness in the remaining variables. It introduces no new letter. For domination insert each closed domain hull at k and use η, exactly as in `bindBound`. These hulls need not pass R.

At M = ∀Z.Z→M′ take a fresh letter k beyond f's support. The projection at k permits the unrestricted predicate. For actual liveness, take any future ordinary test, replace ℓ(k) by its moving tag and use the lifted closed term argument at that stage. Apply induction at M′. The family f stays fixed. For the upper, use the projection and greatest term at the original stage. Let U be the resulting child upper. For slot j in copy m put

```text
U_a = U(j,e,ℓ[k := a])
V(t) = intersection of U_a over a in K_m with t ≤ code(a)
upper(j,e,ℓ) = λt.λz.V(t)
```

An empty intersection is greatest. At a legal code just the matching a remains, by key separation. Hence the upper passes on every legal sequence at every later stage by liveness of U. For any raw closed t and z and each a retained in the intersection, monotonicity bounds f t z by f (code a) greatest, hence by U_a. Model η twice gives domination. For one output token the test is a finite conjunction. For each a it asks for the token in U_a or a token of t outside code(a). These are positive finite witnesses even though the intersection was written using inclusion. Closure holds by intersection. The construction preserves smoothness and dependence on at most one external letter. [Rebuild.lean](../formal/FrontierResearch/OffSpine/Rebuild.lean) checks the raw reconstruction, including the multiple-code and no-code cases. Simply recognizing the legal keys would leave raw partial arguments untreated.

This completes the mutual induction. The remaining H = S case uses the proof of [argPass](../formal/FrontierResearch/OffSpine/Input.lean) with the supplied S row in place of the environment lookup. The unrestricted term argument can be increased to greatest in the upper. For H₀ use the original `liftH` proof, choosing a fresh index reserved for S. Changing a single environment entry in these proofs preserves all other assigned memberships. This proves sufficiency.

### Consequence for mixed lists that pass

The designated selector at C accepts all list arguments and x, then returns h (λs.s[C] 0) using only the designated H₀ row h. It is closed and passes by the same two applications as `selPass`, with persistence through the unused inputs. In the large separating handler call z at the private tag and full Q with [feed](../formal/FrontierResearch/OffSpine/Pairs.lean) in the designated place, bottom in all others and bottom at X. The two computations still give paint([A,C]) at every requested pair. A small band still misses a moving pair by the same count. Nested probes still use two coordinates beyond the reader's support. Replacing those coordinates does not alter e or any of its type assignments. The upper on the child still has a single letter. Thus the proof of `nested` and `probePass` applies.

At the outer query move to the answer world exactly once. At the successive future stages lift each actual closed list argument using the preceding induction or `liftH`, then apply z to the lifted X argument. Extract at the bottom environment and the constant N table. This proves the list version of `transferJ`. No use of the auxiliary relation on an arbitrary X value has been added. `transferK`, `liftV` and the typing induction are unchanged. The universal test for literal N still follows from its own probe. For rigidity each input subtree contains its free answer B, including under the fresh choices. The partial application ∀Z.Z→M is open in B, and its domain Z on its own is open too. J has X free and V has D free. All other proper subtrees of N are open by the displayed grammar. Hence the closed carrier has no proper closed subtree.

We obtain constructor membership at bottom for every policy row and stage. As in [the checked argument](#open-law-and-negative-controls), take the distinguished row to repeat this constructor value, type the recursor in the ordinary large policy, use both separating observations and apply transport and the accessible-tree contradiction. Therefore for **each such mixed list**, every closed c : a→N and every closed r : Interaction.recursion N f fail Algebra.Law N c r. This is an ordinary proof including all source bodies and raw open βη. The Lean theorem at 3e818e2 still has its original, single-H₀ scope.

### A typed failure for the padded probes

Set the list to H₀ followed by U(B) = B→B→B. Write J₂,V₂,N₂ for these types. Keep degree zero. Let W be the large policy for N₂ with the padded probes and the marked constructor at bottom as distinguished row. For each private tag t the small policy removes just full Q at t. Use the following closed source constructor at F(X)=X.

```text
R(B,h,b) = ΛA.λz:J₂(A).λu:A→B.λa:A.
             h (λs:S(B). b (s[A] a) (z[B] (λg:S(B)→B. g s) b a))
Z        = ΛB.λh:H₀(B).λb:U(B).λx:N₂. x[B] R(B,h,b)
c        = λp:N₂.ΛD.λv:V₂(D). v[N₂] Z (λx:N₂. x[D] v) p
```

[Branching.mixedTyped](../formal/FrontierResearch/OffSpine/Branching.lean) verifies the explicit typing. The argument to z is well typed because g s has type B. The two terms given to b have type B. Marking keeps the variable instances and the literal N₂. In particular z can ask the designated H₀ to run a reader on s. The globally repeated value w is the marked c at bottom. Each small policy admits its N₂ predicate using its own probe. The band proof only needs the passing padded selector, and the other private tag misses. The typing theorem therefore puts diag(w) in both small N₂ tests at every stage.

For large failure we need a passing H₀ input h that can respond to both endpoints. At each word i=[a,c], use the following two tests. Let s(a,i) be the S value returning code(i) on tag a, otherwise bottom, ignoring the term. Let u(a) return greatest instead of code(i). In main h(g) contains the union of code(i) over words i for which both g(s(a,i)) and g(s(c,i)) contain key i. At auxiliary i return greatest if both g(u(a)) and g(u(c)) contain ground. Return bottom otherwise. All pairs of type trees are allowed in this definition, even beyond the local alphabet. A contributing word and the two tests give a finite positive witness for each output token. There is no test for failure in the model. Repeated letters are allowed.

To verify H₀ at Q take an arbitrary passing reader g at any stage.

* Main omits ground. For linkage choose any failing endpoint and word in each bad copy. Put s(a,i) in main and u(a) only at auxiliary i, with bottom elsewhere, using arbitrary choices in good copies. This row passes S for every moving tag and term input. At a match there is a single linked answer. Otherwise the entire answer is bottom. Eventual linkage of g on this one row rules out bad copies arbitrarily late.
* For a fixed endpoint function f on words, choose one successful representative per endpoint in each copy whenever possible. Success at slot i means g there returns ground on u(f(i)). Give g bottom in main and u(f(i)) only at the chosen slots. At each moving tag at most one auxiliary answers. This row passes S. Therefore the successful representatives have a common eventual constant bound. Mapping that support through f bounds every successful endpoint, including those from unselected slots. Do this separately for the left and right functions. Their combined endpoint set has bounded length. Its square covers all successful ordered pairs, including repetitions. A bound per fixed letter would not suffice.

[Endpoints.lean](../formal/FrontierResearch/OffSpine/Endpoints.lean) checks this argument for arbitrary f and g. [TwoEnds.lean](../formal/FrontierResearch/OffSpine/TwoEnds.lean) checks H₀ membership at full for every policy and stage, including closure, both linkage tests and the answer calculation. This uses the same moving-letter stress as [Boundary.concrete](../formal/FrontierResearch/NegChoices/Boundary.lean). It does not promote full H₀ inputs into bands.

Now choose b to be union and h as just constructed. At each private t evaluate Z[t] h b P_t in main. The padded selector ignores b and a and sends the second letter C to the reader. Thus for every first letter A and second letter C,

```text
R(t,h,b)[A] sel_C 0 0
  = h (λs. b (s[A] 0) (sel_C[t] (λg. g s) b 0))
  = h (λs. union (s[A] 0) (s[C] 0)).
```

On s(A,[A,C]) the first summand supplies the key. On s(C,[A,C]) the second supplies it. Hence h supplies the requested key. The answer may include the reversed word and other keys. The probe asks only for inclusion. Consequently both private probes give ground in every main copy.

For the final large test take D at O with eventual accessible trees. In the usual observation step test the N₂ tag and, for both t, ground in z[t] h b P_t. The step passes V₂. If the X candidate contains diag(w) at start, the continuation on w is eventually accessible. At constant N₂ the remaining option contains one probe, so z on that probe with these passing inputs must eventually omit ground. Other constants miss the tag and nonconstant tests have total. The step ignores its last argument. But evaluating w on this step at O gives exactly the step at N₂, Z, the continuation λx.x[O] step and bottom. Both probes succeed, so the main result equals its own one-child extension in each copy. This violates accessibility by [noFix](../formal/FrontierResearch/Diagonal/Test.lean). The test works from every starting stage. This refutes constructor transfer for these mixed probes, even with the same closed value in every copy and slot. No definability of the test step, h or b is required.

### Positive control from #62

Read [Reader.lean](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/formal/FrontierResearch/FiniteSpecialisation/Reader.lean) and [Separation.lean](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/formal/FrontierResearch/FiniteSpecialisation/Separation.lean) at 202f630ccd23d90bad70c5cc34a4f724388ec625. Both reader types have open recovery D(C z) =βη z at their respective carriers. In the Boolean case let T be that carrier and take

```text
P x y = C (λb:Bool. b[T] x y)
L t   = D t true
R t   = D t false.
```

Substitution into open recovery and β give L(P x y) =βη x and R(P x y) =βη y with x,y free. The same P works for both. This confirms shared open pairing there. It needs no assertion about the possible values of an open Boolean. The other reader has type ∀Z.Z→T and the substitution just used is specific to the Boolean reader.

The extra hypothesis in the #56 exclusion is the **full open equation for one typed recursor**, at fresh Y, arbitrary step g and open p. Transport and the identity observation use exactly the same recursive call again as the child. Recovery and the two projection equations do not provide it. [C045](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/202f630ccd23d90bad70c5cc34a4f724388ec625/research/claims/C045.md) excludes the rule at both #62 carriers. Neither the #56 proof nor its mixed extension imposes a finite interpretation on T or disallows compound instances depending on a local type variable. The auxiliary lift applies only at the indicated input types. It supplies no general transfer for all semantic values or an obstruction to open pairing.

### Status and next question

Scoped Lean 4.33.1, one thread, same dependency setup as the previous check. From formal with the same LEAN_PATH and LEAN_NUM_THREADS, ran the previous per-module compile command for Branching, Endpoints, TwoEnds and Rebuild, then imported TwoEnds and Rebuild in a fresh stdin readback. Checked the type and term definitions and the exported statements. Axiom readback gave

* `mixedTyped` uses propext.
* `ordinary`, `twoGood`, `answersBoth` and `rebuildOne` use propext and Quot.sound.
* `noLift`, `pairBudget`, `twoPass`, `rebuildAt`, `rebuildBound` and `rebuildSmooth` use propext, Classical.choice and Quot.sound.

The grammar equivalence, the extended environment induction, the list exclusion and the assembled mixed constructor separation are ordinary proofs awaiting review. No fresh full build, kernel replay or integration was run here. The #62 comparison was read-only. The unrestricted mixed-list exclusion is still open. Can a private candidate which rejects union still lift H₀ and handle the choices of #48? Such a change would need a new proof of the separating observations and of closure at all the other inputs.

## One active auxiliary repairs the binary case

13 December 2026 · continuation from 64b143edf715642430ac6f93a9a9fd3ecaccfde0 · scoped Lean checks, pending independent review

**Result.** The old binary union attack fails. Every ordinary passing binary row now lifts, as does every closed passing H₀ row. Both separating observations survive. [SparseExclusion.lean](../formal/FrontierResearch/OffSpine/SparseExclusion.lean) proves the full open-law exclusion for the exact carrier of the preceding attack. In the following display B is the answer type and each binder is fresh.

```text
S(B)   = ∀Z.Z→B                     H₀(B) = (S(B)→B)→B
U(B)   = B→B→B                      J₂(X) = ∀B.H₀(B)→U(B)→X→B
V₂(D)  = ∀X.J₂(X)→(X→D)→X→D         N₂    = ∀D.V₂(D)→D

F17.OffSpine.Sparse.noRule
  Has 0 [] c (a.arr N2) →
  Has 0 [] r (Interaction.recursion N2 f) →
  ¬ Algebra.Law N2 c r
```

Take any System F body F with at most X free. Set a to F(N₂) and f to F(X) under Y,X with X at index zero. This excludes the original open computation at N₂. The theorem does not even require a and f to be related. Both typing premises are inhabited for F(X)=X by `inhabited`. All type instances and raw open term and type βη are retained. The #62 pairing control above still applies. The contradiction uses the full step equation.

### The candidate and the first attack

Keep [linkage](../formal/FrontierResearch/Arrays/Bands.lean). In all sufficiently late copies, main omits ground and a main key i requires ground at auxiliary i. Replace the unspecified constant support bound of Q by **at most one nonbottom auxiliary in each sufficiently late copy**. The active slot may change with the copy. Call this stage-independent candidate Q₁, defined as `Sparse.one` in [One.lean](../formal/FrontierResearch/OffSpine/One.lean).

An isolated row has bottom main and greatest at one chosen auxiliary per copy, bottom elsewhere. It passes Q₁. Union of two such rows at distinct slots in every copy fails Q₁. Thus the very operation that passed the previous Q test fails at every stage (`unionFails`). The old degree-zero bands are still options and still admit union. The rejection is at Q₁, the test used for separation.

A stronger proposed claim fails too. It is false that every passing binary row must be strict in a common input at **all** auxiliary slots of a late copy. Strict here means the answer is bottom when that input is bottom, regardless of the other input. Choose a special slot s. At s return greatest if either input is active. Elsewhere return greatest if both are active. Take bottom main. This is a closed operation by finite positive tests for nonemptiness. In a late copy the two inputs each occupy at most one slot. If s responds, no other slot can respond. Otherwise there is at most one common slot. The output passes, yet either singleton input alone can activate s.

Even the old one-letter bound fails at Q₁. Use the same operation and give it a main component returning the union of codes of the keys meeting the corresponding OR or AND test on input main keys. The operation passes by linkage of both inputs. Supply independent paints at projections 0 and 1 as in the earlier binary failure, using s = N→vv and another index t = O→vv with O = other N. Fix both letters at O. The main answer includes key t. Changing either one of these letters to N makes the main answer include key s. A single-coordinate upper must ignore one of these two changes. At the fixed table it must therefore include both keys, forcing two active auxiliaries. This ordinary counterexample explains why the new candidate needs a different auxiliary relation as well.

### What is true of every binary input

For a passing row f in copy m let L be the indices i where fᵢ(bottom,greatest) is nonbottom. Let R be the indices j where fⱼ(greatest,bottom) is nonbottom. In every sufficiently late copy every i in L and j in R must coincide. Otherwise choose such a distinct pair in every bad copy and any pair elsewhere. Apply f to the isolated rows supported at j and i respectively. Their result would have two active slots arbitrarily late. This contradicts Q₁. This one invocation handles moving failures (`crossing`).

If L is empty, monotonicity gives strictness in the left input everywhere. Otherwise choose i in L. Then R is contained in {i}, so off i monotonicity gives strictness in the right input. This proves `strictSide`. The chosen side and exceptional slot can depend on the copy and f. The conclusion holds on all raw arguments, independently of the letter and term environments. No uniform side across copies is needed.

### The new auxiliary test

Use the base and query worlds of [Tests.lean](../formal/FrontierResearch/OffSpine/Tests.lean). The large policy [Sparse.big](../formal/FrontierResearch/OffSpine/SparseProbe.lean) permits every sequence of closed type tags with total. Only constant sequences admit further predicates. At N₂ a candidate must include the distinguished row or one private probe at start. At each private tag allow Q₁, total and the original degree-zero bands. Each smaller policy deletes only Q₁ at its chosen tag. Other constants, including O, remain free. Unlike the former mixed test the ordinary policy ranges over **all closed tags**. The probe still requests just the finite m+4 letters in the original `OffSpine.keys m`. These are legal even though the carrier is now N₂. The two private tags differ from N₂ and its other tag by width.

The auxiliary rule hides one private tag i at base. In query q it exposes i only at the answer predicate below when the large policy permits q there and q is non-total. A projection of a fresh letter always uses the unrestricted predicate. Each legal letter table can now contain any closed types, shared by the slots of each copy. Term environments supply S rows passing every valid tag sequence on every closed term row. Total at all such sequences justifies this condition.

For every q require the actual family x to be live. This means every evaluation with passing term environment and legal letter table passes q at every later stage. Only at q = Q₁ require also a family X with the following properties, called a mask in [Mask.lean](../formal/FrontierResearch/OffSpine/Mask.lean).

1. X itself is live at Q₁, closed on valid environments and smooth in the term environment, as needed for model abstraction.
2. In each copy m some projection d(m) determines all auxiliary values of X as functions of the letters, with the term environment held fixed. There is no letter bound on main.
3. There is a list b(m) of uniformly bounded length such that eventually, at every auxiliary i outside b(m), x is below X for **all** closed term environments and arbitrary letter assignments. There is no comparison at main. The exceptional list is fixed before varying the environments.

This is different from pointwise domination of the whole linked row. Main keys will be controlled by linkage of the **actual** answer. It would be unsound to deduce actual membership by downward closure.

**Binary lift.** Apply f ordinarily to the two actual live arguments for actual liveness. At Q₁ use `strictSide` to select one input mask in each copy. Return bottom at main. At auxiliaries give greatest exactly where that mask is nonempty. This preserves the single occupied slot and the single projection per copy. Nonemptiness is witnessed by one token, so the new family is smooth. Outside the two old lists and the one new exception, if the selected mask is empty then the corresponding actual input is empty and f is strict there. Otherwise greatest dominates. The combined list still has a uniform finite bound. [liftBinary](../formal/FrontierResearch/OffSpine/Mask.lean) holds for every ordinary passing row, including operations with no program definition.

**H₀ lift.** [SparseInput.lean](../formal/FrontierResearch/OffSpine/SparseInput.lean) supplies a fresh S at index k beyond the finite support of g : S→B. Its lookup mask uses the raw projection and greatest term argument. Only the chosen type tag can contribute a letter. Actual projection uses the cleaned value, which agrees at every valid environment. For g applied to this projection, replace the fresh entry by any passing S row at any later stage. This proves ordinary membership of the actual g. Applying h : H₀ proves actual liveness.

At Q₁ let X be the child mask. Abstract X over the fresh term entry. The same replacement and model β show this function passes S→B. For eventual domination off the child's list, insert the closed hull of each token domain at k. Model η then bounds g by the abstraction there (`abstractMajor`). All these hulls use the **same** exceptional list and threshold. They need not pass S. Apply h to that abstraction. The resulting family is live and smooth. At each auxiliary it uses only the projection of X in that copy, and application is monotone off the same list. No domination of g at main was required. This gives `liftH`.

### Separation and the nested test

Keep the pair index [A,C] = A→(C→vv). The padded selector is

```text
sel_C[B] h b x = h (λs. s[C] 0).
```

The probe Pᵢ is bottom in auxiliaries. In main it returns greatest if the supplied tag contains key i and every requested pair has key [A,C] in v[A] sel_C 0 0. Otherwise it returns bottom. The selector passes J₂ by using total at the moving second letter. At a small band some moving pair is missing eventually. Testing the handler along this pair gives eventual bottom of the whole probe. For the large test at i with Q₁ give z the H₀ input h_A(g) = g s_A where s_A[C] ignores its argument and returns paint([A,C]). Supply bottom at the binary argument and at X. Each paint occupies a single auxiliary with its own main key, also for moving letters. Hence the handler passes. Yet every request is answered, and the probe gives ground at every main slot. [SparseProbe.lean](../formal/FrontierResearch/OffSpine/SparseProbe.lean) proves `separate` for every distinguished row and stage. In particular the identity passes both observations and a passing N₂ output eventually fails each corresponding ground test.

The crucial difference inside the program proof is that the reader R passes in the auxiliary relation. Pick k and k+1 beyond its support. Its symbolic child R[ℓ(k)] sel_ℓ(k+1) 0 0 passes the answer test. Fix any later stage, passing environment and legal letter table. A band uses the same missing-pair argument as before. At Q₁ take the child mask X **before** changing either coordinate.

Set both coordinates to the original closed letter N. In each sufficiently late copy X at this reference table has at most one active auxiliary. Add this slot to the mask's exceptional list. If d(m) = k, hold the first letter fixed and vary the second. Otherwise hold the second fixed and vary the first. In either direction the m+4 pair indices are distinct. Their count eventually exceeds the uniform bound on this enlarged list. Choose a pair outside it in every sufficiently late copy and use any allowed pair earlier. The resulting moving table agrees with the reference table at d(m) in every copy. Thus the new mask is empty at the requested auxiliary eventually. Domination gives emptiness of the actual child there. Actual liveness and linkage rule out its main key there. This proof makes no claim that the main mask itself is constant along that line. See [missingOne](../formal/FrontierResearch/OffSpine/SparseMissing.lean).

Changing the two fresh coordinates leaves R fixed. The missing key therefore kills the conjunction in main eventually. All probe auxiliaries are already bottom, so the zero family serves as its mask. This proves [nested and probePass](../formal/FrontierResearch/OffSpine/SparseNested.lean). The proof does not interchange a per-letter threshold with a threshold over all letters. It uses ordinary liveness once at the reference table and once at the chosen moving table.

### Constructor transfer and the equation

[The typing induction](../formal/FrontierResearch/OffSpine/SparseTyping.lean) now uses N₂ for marking. The auxiliary interpretation of literal N₂ is admitted via its own private probe. Variables retain their predicates and other compounds use O. For [transferJ](../formal/FrontierResearch/OffSpine/SparseTransfer.lean) enter the query once, lift h and then the binary operation at the respective future stages, apply to the lifted X input by persistence, and extract the actual live answer. The continuation projects at base. A handler returning at base has all preceding worlds at base, so all sound arguments there are lifted rows. At a query the outer root predicate imposes no obligation. This gives `liftV`. For each non-total outer test use a spare private tag distinct from its constant tag. Typing applied at bottom now proves `constructorPasses` for every closed constructor, every distinguished row and every stage. [repaired](../formal/FrontierResearch/OffSpine/SparseExclusion.lean) specializes it to the exact `Branching.build2` that defeated the old test.

Choose the distinguished row to repeat the marked constructor at bottom. This admits the ordinary large policy's own interpretation of N₂ at N₂. Type r in that policy. At the fresh result variable use O and eventual accessible trees. The step observes the N₂ tag and both probes as above. For a passing map into N₂, if the X candidate contains the distinguished row at start, the recursive argument on that row gives accessibility. Otherwise at N₂ the X candidate contains a probe at start, forcing eventual failure of its observation. Other constants miss the carrier tag and nonconstant tests have total. This proves eventual accessibility of the answer. The closed carrier is rigid by the direct subtree check. Transport of the raw open law with the successful identity observations would make an accessible answer its own child. This gives `noRule` by [Diagonal.noFix](../formal/FrontierResearch/Diagonal/Test.lean).

### Limit and checks

The binary argument has a real arity limit. As an ordinary negative control, take a ternary operation with bottom main and greatest at an auxiliary exactly when at least two arguments are active there. It passes Q₁. Two different active output slots would require two intersecting sets of at least two input positions out of three, forcing some input to occupy two slots. But give it independent paints at three projections. Each paint passes with itself as mask. For any proposed output mask, fix all letters at N and in each copy vary two projections other than its controlling projection. Give those two the same legal letter. Every one of the m+4 possible indices can now be forced active. Outside the uniformly bounded exceptions the reference mask would have to occupy all of them. This contradicts Q₁. The variation is legitimate because domination is uniform in the letters, and sparsity is used only at the reference table. This refutes a ternary lift for this particular relation. It does not refute constructor transfer there. The remaining question is whether a different invariant handles such majority operations.

Scoped Lean 4.33.1 checks passed. The nine new modules use the existing checked imports and work directory described in [Verification and handoff](#verification-and-handoff). From formal with the same LEAN_PATH and LEAN_NUM_THREADS, the per-module commands were

```sh
for m in One Mask SparseProbe SparseInput SparseMissing SparseNested SparseTyping SparseTransfer SparseExclusion
do
  p=FrontierResearch/OffSpine/$m
  lean -j1 -o "$LEAN_PATH/$p.olean" "$p.lean" || exit 1
done
```

A separate `lean -j1 --stdin` import of FrontierResearch.OffSpine.SparseExclusion confirmed the definitions of N₂, J₂, V₂, H₀, S, binary, the policies, Q₁, the uniform domination condition, the step type and the raw open law. Read back the statements and axioms in F17.OffSpine.Sparse. The results for `unionFails` and `inhabited` use propext and Quot.sound. The results for `strictSide`, `liftBinary`, `liftH`, `separate`, `missingOne`, `nested`, `fundamental`, `transferJ`, `constructorPasses`, `repaired` and `noRule` use propext, Classical.choice and Quot.sound. The special-slot gate and ternary negative controls above are ordinary arguments. No full rebuild, independent kernel replay, shared imports or integration audit here. The checked carrier is N₂ with the two inputs in the displayed order. The unrestricted list from #48 and Problem 17 remain open.

## A support bound for every finite arity

13 December 2026 · continuation from 3004def3c81d87b2162cd9b3b906ca0de16fbad0 · scoped Lean checks, pending independent review

**Two slots defeat ternary majority.** In every copy choose three distinct auxiliaries a, b, c. Take bottom main and use greatest precisely at the indicated slots.

| Row | a | b | c |
| --- | --- | --- | --- |
| First input | on | on | off |
| Second input | on | off | on |
| Third input | off | on | on |
| Majority | on | on | on |

Write Q_C for linkage with at most C nonbottom auxiliaries per sufficiently late copy. The inputs pass Q₂ and the output fails. With Q₁ the operation passes by the intersection argument [above](#limit-and-checks). Increasing the allowed support gives an operation **more inputs to answer**. [Majority.lean](../formal/FrontierResearch/OffSpine/Majority.lean) checks both judgments for the same closed model row `ballot` with bottom main, at all policies, assignments and stages. Each auxiliary returns greatest when at least two arguments are nonbottom, otherwise bottom. This uses finite positive evidence. No System F definition of majority is assumed.

### The carrier and quantifiers

Fix k = d+2 for any natural number d. Use Q_{k−1} as the extra private candidate. The index on J, V and N below is the arity k. In Lean the parameter of `carrier` and `cap` is d.

```text
U₀(B)     = B                         U_{j+1}(B) = B→U_j(B)
S(B)      = ∀Z.Z→B                    H₀(B) = (S(B)→B)→B
J_k(X)    = ∀B.H₀(B)→U_k(B)→X→B
V_k(D)    = ∀X.J_k(X)→(X→D)→X→D      N_k = ∀D.V_k(D)→D

F17.OffSpine.Arity.noRule d
  Has 0 [] c (a.arr (carrier d)) →
  Has 0 [] r (Interaction.recursion (carrier d) f) →
  ¬ Algebra.Law (carrier d) c r
```

The binary case is definitionally the preceding N₂. At d = 1, `ternaryCase` checks B→B→B→B and `ternary` gives the requested exclusion. Take any System F body F with at most X free. Set a = F(N_k) and f = F(X) in the Y,X context with X at index zero. This rules out the [full open law](#target-and-route) with raw term and type βη. The theorem even permits independent a and f. It imposes no positivity, normal form or instantiation restriction. For F(X) = X both types are inhabited by identity and r[Y] g x = x[Y] (ΛX.λz u p.u p), as checked by `inhabited`. This witness makes no equation claim.

### A necessary condition for every passing operation

[Capacity.lean](../formal/FrontierResearch/OffSpine/Capacity.lean) keeps linkage. In sufficiently late copies main omits ground and every main key i forces ground at auxiliary i. In addition, the support in each such copy must fit a list of length less than k. The list can move with the copy. The test is independent of the stage.

Let f pass U_k at this candidate. At copy m form E_j for each position j. It consists of the auxiliaries where f gives a nonbottom result on bottom in position j and greatest everywhere else. Suppose no E_j fits a list shorter than k. In position order pick distinct slots i_j from E_j. There are always fewer than k previously chosen slots.

In each such bad copy, give input j bottom main and greatest on the chosen slots except i_j, bottom elsewhere. In other copies use a repeated dummy choice in the same construction. Each of the k resulting rows is closed and occupies at most k−1 slots in every copy. The inputs pass at one common stage. At i_j in a bad copy exactly argument j is bottom. All k selected outputs are active, so eventual output membership rules out every sufficiently late bad copy. This uses **one** application to moving rows, without any common threshold assumption for different experiments.

Consequently in each late copy some j(m) has at most k−1 exceptions. Off this list, monotonicity bounds the output on arbitrary arguments with argument j(m) bottom by the bottom result of the corresponding test. This is `strictSide`. It needs neither a single fixed j for all copies nor strictness at every slot. The earlier special-slot binary example still precludes dropping the exceptions. The formal majority failure follows since every E_j for majority contains arbitrarily many distinct slots.

### Lifting the inputs and separating the tests

[ArityMask.lean](../formal/FrontierResearch/OffSpine/ArityMask.lean) requires actual liveness at all candidates. Only at Q_{k−1} require also a closed smooth live mask. In each copy its auxiliaries depend on at most one letter coordinate, common to all slots in that copy. Off uniformly bounded exceptional lists in sufficiently late copies it bounds the actual auxiliaries for every closed term environment and every letter assignment. It need not bound main.

For `liftOp`, persist each curried argument to the final stage and use ordinary application for actual liveness. For the extra mask, unite the k input exception lists and the list from `strictSide`. Their lengths have a common constant bound in total, and finitely many thresholds have a maximum. In copy m take the mask of argument j(m), set main to bottom and replace each nonbottom auxiliary by greatest. This preserves its support and makes linkage automatic. The resulting mask is live since at a given legal table and passing environment all k input masks eventually obey the bound. It is smooth by finite positive detection of nonemptiness. Outside the union, a bottom mask forces the selected actual argument bottom and hence output bottom. A greatest mask already bounds the output. This proves the lift for **every** passing operation row.

[ArityInput.lean](../formal/FrontierResearch/OffSpine/ArityInput.lean) lifts every closed passing H₀ row h. Test its argument g on a fresh S projection. Substituting arbitrary passing S rows into that entry proves ordinary membership of g, hence actual liveness of h g. At the private cap, abstract the child mask over the fresh entry. The same replacement proves membership at S→B. The comparison uses the closed hulls of token domains at that entry and model η, exactly as in the binary proof. The uniform exception list works even for closed hulls that do not pass S. Applying h to the abstraction keeps liveness, one coordinate per copy and auxiliary domination. This step never combines the supports of two masks.

[ArityProbe.lean](../formal/FrontierResearch/OffSpine/ArityProbe.lean) keeps the two-letter probes. The large policy admits total at every valid moving tag and non-total tests only at fixed tags. At N_k the candidate must contain the distinguished row or a private probe at start. At private tags the options are total, the old degree-zero bands and Q_{k−1}. The small policy removes the extra option at the selected private tag. As before the selector sends h to h (λs.s[C] 0), ignoring the operation and X. At a band some moving pair is missed. At the extra option the handler supplies bottom for both ignored arguments and h_A(g) = g s_A with s_A[C] printing the single paint [A,C]. One painted slot fits since k ≥ 2. This answers every request. Thus `separate` holds at every stage and distinguished row. Identity succeeds on the observations and passing outputs eventually omit the corresponding ground.

[ArityNested.lean](../formal/FrontierResearch/OffSpine/ArityNested.lean) checks the critical internal use of that probe. In the symbolic child of the reader take two fresh letter projections and fix both at the original N as a reference. Add the at most k−1 active slots of the reference mask to its exceptions in sufficiently late copies. Hold the controlling coordinate fixed. Vary one of the two fresh letters that it does not control. Along this line m+4 distinct pair indices eventually outnumber the enlarged list. Choose a missing pair per late copy, with arbitrary legal choices earlier. At this moving table the mask still omits the chosen auxiliary. Uniform domination and actual linkage exclude its main key. This is `missingCap`. Only the reference and chosen tables need liveness, each with its own threshold. Freshness keeps the reader fixed, so the missing request kills the conjunction. The band case uses the old missing-pair lemma. The probe itself has bottom auxiliaries, so the zero mask suffices.

[ArityTransfer.lean](../formal/FrontierResearch/OffSpine/ArityTransfer.lean) applies the two lifts at their respective future stages in `transferJ` and extracts the actual answer. The continuation projects at base. A handler returning at base has only base predecessors, so sound arguments there are lifted rows. At a query its root result imposes no condition. This gives `liftV`. The typing induction admits the marked literal carrier by the private probe, with a spare private tag distinct from the current non-total outer tag. Total is immediate. Applying the typed constructor at bottom proves `constructorPasses` for every distinguished row and stage.

[ArityLaw.lean](../formal/FrontierResearch/OffSpine/ArityLaw.lean) takes the repeated marked constructor at bottom as distinguished row, so the ordinary carrier interpretation is available to type r. The fresh result test uses eventual accessible trees. When the input candidate at N_k contains the distinguished row, the recursive argument gives accessibility there. Otherwise its private probe forces the corresponding observation of the passing map to fail eventually. Other fixed tags miss the carrier key and moving tests are total. Thus the observed result is eventually accessible. The operation type contains only arrows and B, preserving the rigidity check. Transporting the raw open law and using success at identity makes that accessible result its own child, contradicting `noFix`. The [positive pairing control](#positive-control-from-62) does not supply this step equation.

### Why the size matters

**Ordinary lower bound for this mask, separate from the Lean theorem.** Fix any positive capacity C. At arity C+2 take bottom main and greatest at a slot exactly when at least C+1 arguments are active there. This is a closed model operation by finite positive tests. It passes Q_C. In a late copy, C+1 output slots would require at least (C+1)² input incidences, but the C+2 rows have at most C(C+2) in total. The gap is one.

Supply independent one-slot paints at C+2 distinct projections, each its own mask. Fix a passing bottom environment and the all-N reference table. In each late copy at least C+1 projections are free of the proposed output mask's controlling coordinate. Set those letters equal to force any of m+4 distinct painted slots, keeping that coordinate unchanged. Uniform domination would force the reference mask to cover all those slots outside its bounded list. Eventually this exceeds C. Thus the lift fails, including at higher arities by ignoring excess arguments. This recovers the Q₁ majority obstruction. For the single-coordinate mask and positive integer capacities, k−1 is the least capacity handling every k-ary operation. This is a limit on that method, with no implication that a typed constructor realizes the threshold operation.

### Checks and scope

Scoped Lean 4.33.1 checks passed against the [existing compatible imports](#verification-and-handoff). From `formal` the equivalent per-module commands are

```sh
export LEAN_PATH=../results/off-spine/work LEAN_NUM_THREADS=1
for m in Capacity Majority ArityMask ArityProbe ArityInput ArityNested ArityTransfer ArityLaw
do
  p=FrontierResearch/OffSpine/$m
  lean -j1 -o "$LEAN_PATH/$p.olean" "$p.lean" || exit 1
done
```

A separate Lean import of `ArityLaw` and `Majority` checked the statements and definitions, including the carrier, policies, support, mask, ballot, recursion type and open law. Axiom readback for `majorityPasses`, `majorityFails`, `strictSide`, `liftOp`, `liftH`, `separate`, `missingCap`, `nested`, `constructorPasses`, `ternary` and `noRule` reported only `propext`, `Classical.choice` and `Quot.sound`. The two definitional case checks use no axioms. Full rebuild, independent kernel replay, review and integration remain with the lead.

The theorem covers one operation after H₀ in the displayed order for each fixed finite k ≥ 2. It leaves arbitrary #48 lists and Problem 17 open. At the level of the operation lift there is a useful ordinary extension. For 1 ≤ j ≤ C+1 arguments at capacity C, label C+1 slots by argument positions, using each position at least once. If each omission set has more than C elements, greedily choose distinct slots from the sets of their labels. At each slot give bottom only to its label and greatest to the other inputs, with bottom everywhere else. Each input misses at least one slot and fits C. The output exceeds C. As before, make these choices in all bad copies at once. Thus one position is strict outside at most C slots eventually, and the same mask proof works. This covers the local operation lifts for a common cap at the largest arity minus one, when that arity is at least two. The list-level typing and law are not formalized here. The next question is whether a positive spine mixing an ordinary argument and a quantified choice admits a comparable lift. A choice of type tag is shared across the auxiliaries in a copy, so the independent slot assignment in this proof does not apply directly.

## Mixed inputs and a limit for every fixed capacity

13 December 2026 · continuation from 1f2a6029c6bc8dd438693197612934f93f451802 · ordinary proofs with scoped Lean checks, pending independent review

**Result.** The fixed support bound does not extend to arbitrary #48 lists alongside H₀ by this transfer. In fact a **single list** defeats every positive constant capacity with the natural length-three probes. For each capacity there is a closed System F constructor at F(X)=X whose marked value at bottom passes both smaller policies but fails the large one. The policies here allow total at **every sequence of closed type tags**, as in `Arity.big`. The word probes ask about a finite alphabet in each copy. A compressed variant below even works with tags restricted to the carrier-specific #48 alphabet.

There is a positive result for flat inputs, including the first mixed spine. The change to the auxiliary relation is necessary even there. I give the negative control, the flat repair and then the typed obstruction. The full semantic proofs in this section are ordinary arguments. Lean checks the first control, the constructor typing for all lengths and the combinatorial steps specified below.

### One argument and one choice

At B→∀Z.Z→B let a row return its B input if Z is the original closed tag N of `OffSpine`. Otherwise paint the slot Z→vv. Ignore the Z term. This is a closed model operation. On a raw tag t, include a token if t contains key N and the input contains the token, or if for some A ≠ N, t contains key A and the paint of A contains the token. Witnesses are finite and positive. At every legal tag this is exactly the stated branch by separation of keys. The branch is shared across a copy. A single paint passes Q_C for every C ≥ 1, so splicing these answers with the passing B input preserves linkage and the cap.

Give it a paint at letter 0 and use letter 1 for Z. Fix the all-N table and the bottom environment. If the mask watches 0, vary letter 1. Otherwise vary letter 0 with letter 1 held at N. In both cases all m+4 paints can be produced with the watched entry unchanged. The reference mask has at most C active slots eventually, and the exceptions have bounded length. This is impossible. [Mixed.lean](../formal/FrontierResearch/OffSpine/Mixed.lean) proves `goodRow`, `ordinary` and `noLift` for the old auxiliary relation at all d = C−1. Reversing the argument order gives the same ordinary failure. The quantified tag is shared across a copy, so the distinct-slot test for independent ordinary inputs cannot treat it as another B argument.

### Repair for flat input lists

Take one or more H₀ and any finite list of spines made from B→ and ∀Z.Z→ ending at B, interleaved in any order. This includes no negative S domain among the extra inputs. Let p be the maximum of 1 and the number of choices on any one extra spine. Choose C ≥ 1 with C+1 at least the largest number of ordinary arguments on one extra spine. Write M = m+4 at copy m. Keep the [arity proof](#a-support-bound-for-every-finite-arity), replacing the private bands by bands of degree p and using word length p+1. The carrier is formed exactly as in [#48](negchoices.md) with this list and H₀. Choose the two private tags distinct from the carrier and its other tag.

Here is the new mask condition. Keep actual liveness for every candidate on all legal tables. Only at Q_C impose the following extra condition. For **each** choice of nonempty sets of at most M closed letters for each coordinate of copy m, simultaneously over all m, consider the product of these sets at each m. Call it the box. There must be one closed, smooth, live Q_C mask for this box, with the following bounds in all sufficiently late copies. Constants can depend on the box and the family.

* Outside O(M^p) exceptional slots per copy, the mask bounds the actual auxiliaries on the box, uniformly for **all** valid term environments, including nonpassing ones.
* As the letters vary in the box, the vector of its auxiliary values **as functions of the whole term environment** takes O(M^p) distinct values. This counts entire vectors, with all auxiliary indices together. No bound is imposed on main. Liveness of the mask still holds on all legal tables.

This is persistent and contains zero. For S lookup the old upper at the greatest term argument uses just one coordinate or a constant. At H₀ take the child's mask for the given box. Abstract it over the fresh S entry, then apply h. This maps equal vectors to equal vectors. The [same domain hull proof](#the-new-auxiliary-test) compares at each table in the box with all closed environments, using one exceptional list independent of the inserted hull. Ordinary liveness of both actual and mask uses all legal tables as before. No new letter entry is used in this abstraction.

For a passing flat operation with b choices and j ordinary arguments, freeze its choice tags and use greatest for their term inputs. At any fixed final stage the resulting j-argument operation passes. More precisely, apply the ordinary spine at that stage to any j passing rows, inserting the given moving tags and greatest under total in their prescribed order. For j ≥ 1, eventually **for all tuples of legal tags in that copy** some position is strict outside at most C slots. Otherwise choose one bad tuple in each bad copy. Label C+1 slots by the j positions, using each at least once. Greedily choose distinct witnesses to non-strictness at their labels, as in the preceding section. The j test rows have bottom main, greatest at the slots not bearing their own label and bottom elsewhere. Use bottom rows and arbitrary legal tags in good copies. This single moving application contradicts the cap. For j = 0 the output with greatest term inputs has at most C active slots uniformly over legal tag tuples eventually, by the same diagonal choice.

Actual liveness follows by ordinary application to the evaluated arguments. In a given box the b symbolic tags have at most M^b joint values per copy, since each is a constant or a projection. Unite all corresponding exceptional lists and the j input lists. This costs O(M^p). At j = 0 use zero as mask. Otherwise select the mask of the strict position for the current tag tuple, saturate its nonempty auxiliaries and erase main. Outside the box or before the threshold one can use zero. The output vectors lie in the union of the j saturated input ranges plus zero. This **adds** their sizes. The selector depends on the letters and copy alone. Thus smoothness in term inputs is preserved and actual domination follows by monotonicity. The mask passes on every legal table because each of finitely many input masks does, with main now bottom. Persistence to the final stage covers arbitrary curried applications.

For separation, when p = 1 use the H₀ selector of the pair proof. At p > 1 choose an extra spine with p choices. The selector runs that input on the last p letters with bottom at each term argument. The large handler supplies that input as a printer of the first letter followed by the p supplied letters, ignoring ordinary arguments. Use bottom at the other inputs. One paint fits the cap. The selector passes using total at the letter projections. A degree-p band still misses a word among M^(p+1) distinct requests. At the nested query take p+1 fresh letters beyond the reader's support. Put the alphabet in those coordinates of the box and singleton sets at the original values everywhere else. At a fixed passing term environment **all** mask vectors in the box have support at most C eventually. If this failed, choose one violating table in each bad copy and use liveness on the resulting table. So the union of supports plus exceptions costs O(M^p). Choose a missing word in each late copy and use actual linkage at this one moving table. This kills the probe's main conjunction. Its auxiliaries are bottom.

This proves the same nested test and constructor transfer as before. At the base the large and small tests differ only at the chosen private tag. Use the private probe for the literal carrier and the lifted inputs at their successive stages in the query. The carrier again has no proper closed subtree by the free answer variable in every input and fresh binders as above. The [accessible-tree argument](#constructor-transfer-and-the-equation) therefore excludes the full raw open law for every source body at these flat lists. This extension is an ordinary proof. The next example shows why this proof cannot simply continue through negative S domains.

### A fixed list defeating every positive constant cap

Use the following exact list. B is the answer variable. All type binders are fresh. G occurs five times. L, W, G and U all have the #48 grammar, with at most two positive choices on any spine. W and U have a negative S domain. The only extra input outside that grammar is H₀.

```text
S(B) = ∀Z.Z→B                           H₀(B) = (S(B)→B)→B
L(B) = ∀C.C→∀D.D→B                      W(B)  = ∀Z.Z→S(B)→B
G(B) = ∀Z.Z→∀Y.Y→B→B→B                  U(B)  = S(B)→B
J(X) = ∀B.H₀(B)→L(B)→W(B)→G(B)→G(B)→G(B)→G(B)→G(B)→U(B)→X→B
V(E) = ∀X.J(X)→(X→E)→X→E                T     = ∀E.V(E)→E
```

Fix a positive capacity b and n = b+1. Use the preceding large policy at T with Q_b meaning **the cap** in this section, and degree-two bands. At T the candidate must contain the distinguished row or a private probe at start. The two private tags are distinct from T and its other tag. At each private tag allow total, the cap and these bands. Only fixed tags have non-total options. All sequences of closed tags have total. The small policy removes the cap at one private tag and changes nothing else.

Let K be the m+4 distinct closed letters of `OffSpine.keys m`. Write i(r) = A→C→D→vv for r = (A,C,D) in K³. The selector for C,D accepts all arguments of J(A) and returns l[C] 0 [D] 0 using the L input. At private tag t the probe P_t has bottom auxiliaries. In main, on tag a and reader v, return greatest exactly if a contains key t and, for every r in K³, v[A] sel(C,D) 0 0 contains key i(r). Here and below 0 in semantic tests denotes model bottom.

These probes give the advertised separation independently of the attack. They pass in the small policy by the moving missing-word argument. At a band the support is confined to its degree-two offset plus a bounded stage list. Pick a triple outside their union in each late copy. Apply v at that moving A with total and the passing moving selector. Actual linkage forbids its requested key eventually. Other constant tags miss t and moving tests are total. In the large policy instantiate at t and the cap, and use the handler supplying L as the single-paint printer for [A,C,D] and all other arguments bottom. This passes as in the flat case, yet all main requests succeed. In particular identity succeeds on both observations, and a passing T output eventually omits ground on each such test.

### A finite program reading commands

A plan is a list of n commands. Each command names a triple in K³ and a position 1, 2 or 3. Its answer at a word r is the position in the **first** matching command, default 1. For example, at capacity one use the two commands ((A,A,D),2) and ((A,D,D),3) with A ≠ D. They return A and D respectively. For any n distinct words and any prescribed positions, listing the n commands gives one plan meeting every prescription. The number of plans per copy is finite. Give each plan and each of its n positions a distinct closed marker tag, with a spare terminal tag. These tags can lie outside K. They are legitimate moving instances at total. The program contains none of them as literals.

Use the following closed model inputs in each copy.

* w at W takes a marker Z and a reader s to s[next(Z)] 0. The last marker advances to the terminal. On unknown tags it returns bottom.
* g₁,g₂,g₃ at G compare the second tag Y with the first, second or third letter in the current command at Z. Return the first B argument on a match, the second otherwise. The two further gates g₄,g₅ choose the first branch if the position in that command is 1 or 2 respectively. These last two ignore Y. Unknown marker tags may return bottom.
* Give bottom at L in the outer query. The program replaces it for its inner query.

All five comparisons are positive on raw tags. For an equality gate use the token of the named key for a match, and for a mismatch use existence of a *different* type key. At a legal code these are disjoint and exhaustive. Take unions on overlapping raw evidence. The successor and position gates use only the finite marker table. Each output token needs finite positive evidence and each output is closed on closed arguments. Every gate passes the cap since it selects a whole passing argument uniformly in a copy or returns bottom. The successor passes by total at the moving successor sequence, choosing any legal tag in inactive copies and then zeroing those whole copies. No source definability of model tests is assumed.

The following is the constructor in [Routing.lean](../formal/FrontierResearch/OffSpine/Routing.lean), with binder types from the display above. Write g for the five consecutive gate arguments. Inside a command with input z₀:Z write gⱼ(Y,y,x,x′) for gⱼ[Z] z₀ [Y] y x x′. Each recursive occurrence below is finite source expansion, never a fixed point.

```text
Scan₀ = s[A] a
Scanₖ₊₁ =
  let rest = w[Z] z₀ (ΛZ′.λz′:Z′. Scanₖ using Z′,z′)
      port = g₄(A,a, s[A] a, g₅(A,a, s[C] c, s[D] d))
  in g₁(A,a, g₂(C,c, g₃(D,d, port,rest), rest), rest)

dispatch = ΛC.λc:C.ΛD.λd:D. h (λs:S(B). f (ΛZ.λz₀:Z. Scanₙ))
read     = ΛA.λz:J(A).λu:A→B.λa:A. z[B] h dispatch w g f a
ask      = ΛB.λh.λl.λw.λg₁…λg₅.λf.λx:T. x[B] read
buildₙ   = λp:T.ΛE.λv:V(E). v[T] ask (λx:T. x[E] v) p
```

In `dispatch` the variables A,a are in scope from `read`. Inside `Scan`, C,c and D,d come from `dispatch`. The type of rest and each branch is B. The abstraction fed to f has type S(B). The scan uses just the current type variable, the re-bound successor variable and the three endpoint variables for instantiation. The other instances in the constructor are variables or literal T. Thus marking at T preserves every relevant instance. Induction on the remaining commands shows that on the first marker of plan P the scan returns the value of s at the endpoint selected by P, with its supplied term argument. On a mismatch the successor invokes the tail. At a match the last two gates choose the indicated position. The default needs no successor read. This calculation holds also at repeated letters. Lean proves `Routing.typed n` for every n with the explicit rules.

### Why both higher-order inputs pass

For a plan P write P(r) for its selected position and Z_P for its initial marker. At U take f defined as follows. For an S argument q, in main include code i(r) precisely for those r satisfying

```text
∃ j ∈ {1,2,3}, ∀ plans P with P(r) = j, q[Z_P] 0 contains key i(r).
```

Take the union of the indicated codes. At auxiliary i(r) return greatest on the same test with ground instead of the key, and bottom otherwise. All other auxiliaries are bottom. This is finite positive evidence per copy. For each r,j at least one such plan exists, even by repeating its command. The result in main omits ground and has no unintended keys by key separation.

For any passing q, its evaluations q[Z_P] 0 are linked and satisfy the cap **eventually for all plans in that copy**. Otherwise choose a violating plan in each bad copy and any plan elsewhere. This is one legal moving sequence at total, contradicting ordinary membership. This proves linkage of f q. If n distinct auxiliaries pass the ground test, choose a witnessing position for each. A single plan realizes all n choices. Then q at that plan has n active slots, impossible. This is the counting implication `Routing.common` in [Plans.lean](../formal/FrontierResearch/OffSpine/Plans.lean). It proves f passes at every stage without imposing a uniform threshold over all q.

For h at H₀ adapt the [two-endpoint test](#a-typed-failure-for-the-padded-probes). Let s(a,i) return code i exactly at tag a, and u(a) return greatest there. Both ignore the term and return bottom on other legal tags, implemented by the positive key test. At main on argument g take the union of code i(r) over words r for which g(s(a,i(r))) contains key i(r) at **all three** endpoints a of r. At auxiliary i(r) return greatest if g(u(a)) contains ground at all three endpoints, bottom otherwise. Other auxiliaries are bottom. These tests are finite and positive. Main omits ground.

For linkage, in each bad copy choose a main success with a failing endpoint. Put its s(a,i) in main, u(a) at i and bottom elsewhere, using all bottom in good copies. This passes S since each application has at most one active slot and is linked. Applying g contradicts eventual linkage if bad copies occur arbitrarily late.

For support suppose n distinct auxiliary words succeed. One can choose one endpoint per word with **no letter chosen n times**. Take two different words, choose a position where they differ and use that position for both. The remaining choices are arbitrary. This also handles words like (a,a,a). In each bad copy put u(a) at each of these n slots for its chosen a, bottom everywhere else. Use bottom throughout in good copies. At any moving tag at most n−1 slots respond, so this S row passes. Now g returns ground at all n chosen slots in every bad copy. Its cap forbids arbitrarily late bad copies. See `Routing.sample`. This proof needs n ≥ 2. It does not require a system of distinct representatives for all the words.

### Failure of constructor transfer

Distinguish the repeated value v₀ of the marked buildₙ at bottom in the policy for T. The same constructor is used in every copy and slot. Each small policy admits its interpretation of T at the literal tag via its own probe. The other tag is free. Thus [Arrays.typed](../formal/FrontierResearch/Arrays/Typing.lean) applied to the closed constructor at bottom puts the repeated v₀ in both small T tests at every stage.

In main, at either private tag t, evaluate ask[t] h 0 w g f P_t. The probe asks for every r = (A,C,D). Its selector calls the supplied dispatch at C,D with bottom terms. Inside h, test the reader on s(a,i(r)) for any endpoint a of r. Choose a position j bearing that letter. **Every** plan with P(r) = j makes the scan return code i(r). Hence f supplies key i(r). This works separately for all three tests of h, so h supplies the requested key. The probe returns greatest. In particular the ground test succeeds at both private tags in every copy.

To see failure at T itself, take the free other tag for E with eventual accessible trees. Use [Observation.step](../formal/FrontierResearch/Joins/Observe.lean) at T,v₀ with the finite positive test on z that requires ground in z[t] h 0 w g f P_t for both private tags. This step passes V(E). Indeed for a passing z at J(X), if the X candidate contains the repeated v₀ at start, a passing continuation returns an eventually accessible tree there. A successful step extends that tree by one node. A silent step returns bottom. If the X tag is T and its candidate instead contains P_t, the passing inputs above and cap membership at t force eventual omission of ground on that test. Other constant tags miss T and nonconstant tags have total. The last argument is ignored. The reasoning is at each future stage separately.

Applying v₀ to that tag and step invokes the step at T, ask, the continuation λx.x[E] step and bottom. Both tests succeed. Thus in every main copy the result equals its own one-child extension. [Diagonal.noFix](../formal/FrontierResearch/Diagonal/Test.lean) forbids accessibility, contradicting membership at any starting stage. This proves the large failure. The constructor depends on b through its finite scan length. The list, word length and program schema are fixed. In particular a bound computed just from the input list cannot repair this transfer.

### Fitting the plans inside the probe alphabet

One might hope that limiting total to the m+4 letters themselves would stop the attack. **Even this restriction fails.** For the #48 alphabet use K = T :: other(T) :: supply 1 (m+1), so it contains the literal, other and both private tags in every copy. As in [Arrays.Policy](../formal/FrontierResearch/Arrays/Policy.lean), T has width one and differs from vv, its other tag. The supplied types have width at least two. With the unrestricted policy one may also keep the original K. In either case write M = m+4.

It suffices to have a family of plans that realizes every prescription on any n distinct words. There is no need to enumerate all n-command lists exactly. Use the following deterministic construction for each sufficiently late copy.

1. Let k = n(n−1)/2 and fix r = nk+1. Number the M letters by different strings of r digits in base d = ⌈M^(1/r)⌉. A word now has 3r digit positions.
2. For each list of k positions, allow commands comparing only those digits. Each of the three equality gates checks all selected digits in its own letter, with an empty check true. Include every n-command program over k-digit strings and three positions of return. The list of selected digit positions is shared by its commands.
3. For any n different words choose one distinguishing digit per unordered pair. Their projected strings are then distinct, so listing those strings and their prescribed positions realizes the prescription. In particular the same common-plan contradiction works. Every individual endpoint is attainable, for example by repeating one command.
4. There are at most (3r)^k · (3d^k)^n programs. Each needs n markers and they may all share the terminal. Since d ≤ 2 M^(1/r), the required count is O(M^(nk/r)) = o(M) for fixed n. Thus the markers fit in K eventually. Use bottom for the attacking rows before that threshold. Large failure needs successful observations only eventually.

Within the finite alphabet the gates can use a finite union of key tests for either answer. With unrestricted legal tags, treat unlisted letters as a mismatch using positive evidence of a key outside the listed matching set. The two remaining gates, successor and source syntax are unchanged. The coincidence of a marker with a requested letter causes no conflict since these are distinct argument positions. The reader at U tests all programs in this compressed family. Every application used to prove its cap is still at a legal moving sequence. The example also shows why just counting literal command lists would give a misleading lower bound on the alphabet size.

### Limits of the obstruction

The negative result requires the displayed probes and large-policy options. It rules out any auxiliary proof implying this transfer, even with a different mask. It does not exclude a different policy, probe or direct proof of the open law's failure. It does not construct a recursor or change the [#62 pairing control](#positive-control-from-62). A next question is whether a capacity growing with the copy can force transfer without allowing the old union attack. The construction here has finite program length depending on the fixed capacity and proves no such result.

### Evidence for the mixed cases

From `formal` with the [compatible imports](#verification-and-handoff), scoped Lean 4.33.1 checks passed. The equivalent commands are

```sh
export LEAN_PATH=../results/off-spine/work LEAN_NUM_THREADS=1
for m in Mixed Routing Plans
do
  p=FrontierResearch/OffSpine/$m
  lean -j1 -o "$LEAN_PATH/$p.olean" "$p.lean" || exit 1
done
```

Separate `lean -j1 --stdin` imports of `FrontierResearch.OffSpine.Plans` checked the definitions and exact statements, including the order of the five gates, the command recursion, the mixed type and the capacity. The axiom reports for `Arity.Mixed.goodRow`, `ordinary`, `noLift`, `Routing.typed`, `lookup`, `common` and `sample` use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The Lean plan interpreter is separate from the source term. The model interpretation of the scan, the semantic rows, the transfer counterexample and the positive flat-list extension above are ordinary proofs. Independent review, fresh kernel replay and integration remain with the lead.
