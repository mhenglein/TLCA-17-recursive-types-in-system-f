# The two smaller tests together do not imply the large test

13 December 2026 · 17-off-spine · [#56](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/56) · base 9ab9bb573cb9503bed5710848ceddc6aeda2771d · ordinary proof, pending independent review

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
