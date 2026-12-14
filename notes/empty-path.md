# Can a forced empty path carry an independent fold?

14 December 2026 · 17-ARBITRARY · A130 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7708719710) · base 86e14b62b3e73dc1be6499fba4d0eaaf18deaa7d

## Route before implementation

Keep F(X)=∀Y.(H(Y)→X→Y)→Y from [C125](nested-choices.md). Work on the C120 forest. Aim for a necessary condition for arbitrary representations with every result-path type demand empty. Then ask if W(S)=∀A.(S→A)→A can copy every test at W(S) at this price. Test S=J, the independent inner fold that supports the disjointness escape in C125.

Use y a leaf and ρ∅, ρ₃ for the empty type demand and singleton 3. With the slot notation of C125 set

    s   = ρ₃ (_ _ _ y)
    u   = ρ∅ ([s]y)
    N z = ρ∅ ([[u][z]y]y).

Here the F handler makes one H(Y) demand u then one T demand z. In the C122 binary reading with no allowed label comparisons and no related leaves, s compares automatically, so u fails self-comparison. This makes the handler compare. Thus N z fails and every output of an actual trace should have empty type demands on its entire result path. In a C124 policy allowing label 3 the test of u at H(Y) should always pass. Under the C119 tariff with every price zero the cost of u should be exactly zero, using one singleton predicate to get the upper bound on its price set. Try to recover all the tests of z and preserve its rigidity when z is rigid.

### What the empty slot should force

At W(S) a rigid test with empty type demand should have just one demand for S→A, returning the same token as the outer result. Use the freedom to charge all occurrences of A the same amount, then arbitrary amounts. Alternatively directly vary the allowed predicate on this one empty binder. If this works, acceptance should be the conjunction of the tests at S for the inputs to the unique call. This has no bound on bag sizes and can be used at arbitrary S. Try to ensure that every such input is individually rigid too.

### Can the earlier independent J restore a disjunction?

Try two independent groups of tips, with a third available if needed. For each group i give the C124 string labels their own pair of labels. Use only two possible predicates per label besides top. At the special token d let them select tip (i,false) or tip (i,true), at all other tokens let them accept all tips and reject the root. In the common bad policy allow both. At a good policy for group i select just one on its left and just the opposite one on its right. At every other group leave both. Include top so any payload is covered. Keep every individual tip available as key at 3. Switching the two tips of group i changes a good policy into a second one, their union the bad policy. At label 0 use the fixed predicate true only at the tips.

For a fixed Y assignment invariant under that switch, compare H(Y) in the two versions and use the union lemma of C124. At a nonempty J guard, a bad-policy Y has support in at most one group. In a failure at a particular world use an unused group whose switch also fixes that world. For the unrestricted J guard a failed Y can be intersected with its switched copy. Closure should follow by positivity of H, and the failed result remains absent. Thus a J test passing for all good groups should pass for the common bad policy. At W(J) with label 0 take one clause per group reading its disjointness test at J. This asks if some group is good. Aim for a fully guarded rigid token. The forced empty output at W(J) should be unable to read this disjunction.

Test against arbitrary choices of assignments, failure at tips, subtrees with mixed polarity and the real recovery controls. A bound at one S would leave the key issue of how strongly the same encoder has to factor through proper subexpressions for general T.

## Correction after checking the signs

In the first plan the two maps both read d at the selected tip. Thus the handler fails precisely when the two chosen bits agree. The H input then passes when every available inner bit agrees with the outer one. The good group must use **the same** bit, so we can use just one label 4+i twice. Put in two permanent substitutes per group, with unchanged tips and true at the root on y. This keeps every tip reading unchanged and leaves each offered predicate supported on at most one group. At a tip compare the whole J test directly. This leaves only the root case and two groups suffice.

## Result

**For the same F, no open split at W(J) exists.** More generally, at W(S) there is an obstruction on the rigid tests of S alone. At every T a single injection arising from the programs must preserve all the tests below and realize the separating observation with every type demand empty on its result path. TLCA 17 remains open.

Use closed T and the precise [C125 implication](../formal/FrontierResearch/NestedChoices/Body.lean) from full F recursion to F(T) ≤ T. This step instantiates the open law at F(T) with a step that maps the recursive field by the first function. The specialization takes the second function as the actual recursive call. At identity the two term η steps on the handler and type η on the package return the payload variable. Everything below needs only that split.

### The actual trace

Work throughout on the [C120 forest](../formal/FrontierResearch/TraceRelabeling/Forest.lean). A path may remove term slots and type slots in any order. In a [C122 reading](../formal/FrontierResearch/PairedTraces/Pairs.lean) let R be comparison on tokens, L comparison on labels. Comparing a pair of slots amounts to implication from all cross pairs of arguments to comparison of the results. With the terms above,

    R(N z,N z′)  iff  R(y,y) or (L(3,3) and R(z,z′)).

Indeed the silent test compares by L(3,3) ⇒ R(y,y), and u compares by implication from that to R(y,y). Evaluate the remaining two arrows. The C122 reading with no label or terminal comparisons always fails. Failure on a token with itself propagates to every result, and a nonempty type slot would make the comparison true. [The same conclusion](../formal/FrontierResearch/EmptyPath/Spine.lean) holds for the output of any raw trace. It holds *pairwise* for the images under one choice of trace injection f, since C122 transports the displayed equivalence through the two traces.

For [C124 star policies](../formal/FrontierResearch/ChoiceUnions/World.lean) require that some permitted pair covers label 3. Then u passes at H(Y) for every Y, at every world. At the unrestricted answer binder, any passing handler must yield its conclusion on the demand for z when z passes. Conversely choose the answer predicate constant in its token, equal at each world to the test of z there. Thus N z passes iff z passes. In a [C119 menu](../formal/FrontierResearch/EmptyPath/Neutral.lean) require that some permitted pair supplies 3 at zero and every supplied price for 3 is zero. Now u costs precisely zero. For the upper bound use the singleton zero price at the first unrestricted binder. The next unrestricted answer can select precisely the price set for z. This proves equality of all price sets over every cost monoid in that interface. [One f](../formal/FrontierResearch/EmptyPath/Results.lean) works before choosing z, z′, worlds, readings or prices. In particular rigidity, meaning the singleton zero price set at the free integer tariff, is preserved.

### Why one request

At W(S) take the output q=f(N z) for any rigid z. Its outer type slot is empty. Write x for the outer result, and rₕ for the return token of each requested h at S→A. S is independent of A. Reprice the unrestricted A by any integer function g on tokens. The zero price belonging to the unrestricted answer test implies that

    g(x) − ∑ₕ g(rₕ)

is also accepted. This uses the same shift for every occurrence, with multiplicities. Rigidity makes the difference zero. The constant one function gives exactly one request, and the indicator of x makes [its result x](../formal/FrontierResearch/EmptyPath/Unique.lean). With just this request, choose A to be the conjunction of all its inputs, or their supply in the price version. [The test of z is exactly that conjunction or supply](../formal/FrontierResearch/EmptyPath/Transfer.lean) on the respective menus. There is no size bound on this input bag.

Moreover a singleton supply at the free tariff makes [each input individually rigid](../formal/FrontierResearch/EmptyPath/Reflect.lean). There must be at least one price at each occurrence. Vary one occurrence keeping the others fixed. Its price is unique. Negation of integer prices permutes all unrestricted assignments, commutes with addition, and fixes the free tariff. Therefore the unique price equals its own negative.

### Two groups suffice

On the C124 star take these [offers](../formal/FrontierResearch/EmptyPath/Options.lean). The empty label predicate allows all persistent assignments. Otherwise a permitted label predicate must be a singleton.

* At 0 use base, false everywhere at the root and true everywhere at tips.
* At 3 include every key, true just at the chosen tip on all tokens.
* At 4+i include top, both permanent substitutes, and the offered signals. A signal for bit b is false at the root. At tips it holds on every token except d, on which it holds exactly at (i,b). Its substitute agrees at all tips and holds at the root exactly on y. Here d and y are distinct leaves.
* There are no options at 1 and 2. In the common policy B offer both bits for every i. In G(i,b) offer just b at group i and both everywhere else. The separating test only uses groups 0 and 1. The key ranges over the entire star.

At every T, a guarded [F(T) probe](../formal/FrontierResearch/EmptyPath/Probe.lean) reads unanimity at group i. It asks 4+i at the outer and H binders, then 3 at the inner handler. Its two maps demand d and return d. With two signals the handler passes when no key sees d on both sides, precisely for different bits. Since the H answer y fails only at the root, the H input passes just when all offered second bits equal the first. Top and substitutes impose no additional test at y. The outer double implication asks that all first bits have this property. The recursive argument goes unused.

Transport these two rigid probes into T. At F(T) use [two requests at label 0](../formal/FrontierResearch/EmptyPath/Join.lean), each reading one of them and ignoring H. At the root this gives disjunction, passing G(0,false) and G(1,false) and failing B. Rigidity is retained because the free tariff sums zero costs. Transport it into T, and then transport N of that token. Thus a rigid test with an empty result path must separate the two policies from B.

### Why J cannot supply the conjunction

Every J token passing G(0,false) and G(1,false) passes B. Here J = ∀Y.(H(Y)→Y)→Y. At a tip every type agrees across these policies, since each missing predicate has an exact substitute there. For a root failure fix the assignment U at Y that closes every demanded clause at every world but misses the desired conclusion at the root.

If the label predicate is nonempty, U mentions at most one group. Pick i among 0 and 1 outside that group. U is still offered by G(i,false) and invariant under swapping the two tips in group i. If the label predicate is empty take i=0 and replace U by the intersection V with its switched copy. In the nonempty case use the same intersection, which equals U. V is persistent and still misses the conclusion. It closes the clauses under B by positivity of H and [equivariance](../formal/FrontierResearch/EmptyPath/Flip.lean) under the swap.

For this invariant V, any H(V) token passing at the root under G(i,false) also passes under G(i,true) by the swap. The C124 union lemma applies, since the two menus cover B by union and top covers any simultaneous payload at a changed label. Thus it passes under B. At tips use agreement again. This makes V closed in G(i,false), contrary to that J test passing. [The formal proof](../formal/FrontierResearch/EmptyPath/Symmetry.lean) does the root case by transferring closure directly. The case of testing the implication at a tip uses persistence of the entire J test and tip agreement.

In consequence no conjunction at J can be the required separating test. For a general S the same proof needs this implication only for rigid tests. This excludes W(S) whenever all such S tests transfer. Passing the implication is sufficient for exclusion, with no converse.

### Boundary

[Both actual recovery splits](../formal/FrontierResearch/EmptyPath/Results.lean) transport the self-comparison failure, star observations and charged observations. Their reader bodies are different from F. Their mixed fold variables need not have the one-request property. Even another W binder can supply a disjunction at a nonempty guard. The next question is whether the same trace can pass an arbitrary rigid observation through a proper subexpression when the result variable is used inside the call inputs. An extra occurrence of that variable can change the price equation, so counting calls alone cannot justify this step.
