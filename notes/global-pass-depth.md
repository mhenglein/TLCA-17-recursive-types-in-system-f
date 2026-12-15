# How deeply must a local variable occur?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7728271406) · local ad81181b00a104daa86d851ffcb6f8ecdb6e49b9, main 95fc2c8.

## Route

Use the [intersection of the positive tests](global-pass-width.md) at a final group with no extra slots in the selected activation. Vary one local predicate at fixed code. With no further dependent groups, term gates may still quantify over all graph arguments, but each layer of dependent arguments adds only one alternation. Try to separate these levels directly by a diagonal on families of sets. Test the last occurrence at an atom, a vacuously quantified atom, a spine taking term inputs, and a shared result type. Check whether equality fixes an actual child and an older result needed to carry it. Seek an obstruction at all carriers, check Joint and Binary, prior examples and independent review. Pivot at the exploration limit.

## Exact last occurrence depth

Take [the hypotheses and selected bijection](global-pass-width.md#what-the-last-activation-must-test) for Z(S) ≤ T. The path has full length, its final group G has maximal width compared with eligible targets at this sign, and H at a single public activation receives precisely the variables of G. We use only the pass of G with older assignments canonical. There is **no** edge out of either G or H, even to a group skipped by the selected paths. Allow b:O throughout.

For each occurrence of a variable Y of G in an immediate term domain U of G, assign the pair

    (d,e) = (number of arrow domains entered from the root of U,
             1 if the spine ending in this occurrence takes any arguments, 0 otherwise).

Count both type and term arguments for e. Thus Y, ∀C.Y, A→Y, Y→A, (∀C.Y)→A give (0,0), (0,1), (0,1), (1,0), (1,1) respectively at the displayed Y. Order lexicographically. The sign in U is determined by d.

**Claim.** Some positive incident gate needs the actual input x:U. Its tested domain V contains the corresponding variable of H at a pair at least as large, measured from V. It also contains **all signs of all free variables of U**, after older substitutions as in the previous result. The gate can depend on the chosen occurrence. All comparisons use the same activation and bijection, fixed before the semantic tests.

If the gate is r arrows below the activation, its enclosing immediate term domain at H has this occurrence with first coordinate increased by r, which is even. Thus in a self split choose a longest path of greatest final width at the given sign, then the greatest pair among these endpoints. If any pair exists, **the gate for that pair is an argument of the selected activation itself** and the pair agrees exactly. No later use of a stored reference can substitute for this test. This concerns the supplying term and its test. It does not assert that the term is just x.

### Reducing to countably many graph arguments

Use the [structural graph interpretation](arbitrary-carrier.md#interpretation-and-assumptions) with one change. Restrict the universe of closed graphs to a countably infinite set D. Include bottom and all closed type codes. Close under application, the values of all raw finite term expressions in environments from D, and the graph templates below with all their parameters from D. Start with the constants and iterate the countably many finitary operations over the natural numbers. The templates use only abstraction, application, positive code guards and injective records. No acceptance table is an operation used to generate D.

Candidates are arbitrary subsets of D containing bottom. In an arrow test take just inputs in D. Universals still test **all** closed type codes and their permitted predicates. The finite wide-label restriction and typing proof work with this range. A compound type argument cannot produce a restricted rigid code, and a variable uses its assigned predicate. For abstraction the typing obligation is on every input in D. Interpretation of syntax, including the graph of an abstraction, still uses the original model. Evaluation and substitution stay in D. Equality on raw graphs is unchanged, including η. Canonical play in the [public comparison](global-pass-parents.md#a-game-on-the-whole-segment) uses only these facts. The selected component is syntactic, so we may reuse the [intersection conclusion](global-pass-width.md#what-the-last-activation-must-test) in this universe. There is no restriction on the cardinality of the **predicate** ranges.

### Levels of tests

Vary Y as a function of p in Cantor space (infinite bit sequences), at one fixed unrestricted tag. Keep all other predicates fixed. At each graph in D the set of p giving acceptance by Y will be closed in the first test and open in the second. Raw graphs and type codes do not depend on p. These are complexity levels in the parameter p. The map from p to a predicate need not be continuous.

Use Σ₁ for open sets, Π₁ for closed sets, Σₙ₊₁ for countable unions of Πₙ sets and Πₙ₊₁ for complements of Σₙ₊₁ sets. The classes at each level are closed under finite unions and intersections. They include both preceding classes since a countable basis of clopen sets handles the first step, and thereafter one uses countable unions or intersections. Continuous inverse images preserve each class by induction.

At each n there is a Πₙ set outside Σₙ. On two bit sequences u,p take the open test that some finite prefix of p has its corresponding bit true in u. Its sections exhaust the open sets. Complement for closed, then quantify over countably many independently coded sections in one u for a countable union, and complement again. The coding splits one bit sequence into countably many by fixed coordinate projections. Inductively this gives a Σₙ set B with every Σₙ set as a section. The test (p,p) outside B is Πₙ and cannot equal any section of B by evaluation at its own parameter.


For each V in question every child containing Y is free of the **local** binders of its parent spine. Otherwise this would be an outgoing edge from the group. This holds down the entire path of every occurrence. So for each tuple of graph and tag arguments of a spine, its matrix is a disjunction of

* a fixed truth value for the Y-independent part, including all local predicate quantifiers,
* the negations of its Y-dependent children at the given arguments,
* the terminal predicate test, if the terminal is Y.

Indeed take the latter two kinds of disjuncts out of the universal predicate quantifiers. All the other disjuncts and menu conditions depend only on the tuple, fixed data and locally quantified predicates. Arbitrary predicates bound deeper in detached parts cost no extra level. Interpret Y here also as its corresponding public variable. Older actual assignments cannot refer to it.

Intersect over the countably many tuples. Consequently the upper bounds at V with any Y occurrence are

* Π at level 1 + max d for **closed** tests at individual graphs,
* Π at level 1 + max(d+e) for **open** tests, with one exception. At V=Y itself this gives an open set.

Each passage up an arrow domain negates and then intersects, costing at most one level. For a terminal alone a countable intersection of closed sets stays closed. For open sets with arguments it is Π₂, and without arguments the terminal stays open. A parent with such an open atom as child uses its closed negation directly. A spine without Y gives a constant.

### A matching test at one occurrence

For e=0 use closed tests at individual graphs. For e=1 use open tests. On the chosen path we can realize **any** Π set at level 1+d+e as passage of one fixed graph x at U. At e=0 start with an arbitrary closed set in the terminal predicate Y. At e=1 start with a countable intersection of open tests there. Every step up through a parent will implement

    ∀j in ℕ. the chosen child test with index j fails.

These operations give exactly the claimed repertoire by the definition of the classes. Choose for the main test a set outside Σ at that level. In particular it is nonempty and has nonempty complement.

Here are details of the implementation. Use the [record templates](global-dependence.md#building-tests-at-a-prescribed-type) at fixed codes for the free variables. Guard every internal type argument by a fresh wide code with a single programmable candidate, except at the final Y where an unguarded type input may be used as an index. Inactive guards return bottom. Each active result records a distinct template header, all code and term inputs and any parameters from the preceding spines. Encode j by distinct closed type codes. The graph templates are fixed before the tables. Applying to active codes and bottom inputs displays a record, proving injectivity in the parameters and distinction from bottom at each assigned type. All comparisons with templates are in the predicate tables.

At a parent of the chosen child let the result table reject exactly when the input at that child is its prescribed template for some j, and all other term inputs are bottom. The child records the earlier parameters and j. The test therefore implements the stated operation, even when the parent result is also Y. At the final Y, when e=1, use one type slot as j by recording its unguarded code, enumerating all closed codes once. This is possible since the remaining term inputs can be bottom and the terminal Y is external to that spine. Alternatively with a term slot use distinct templates indexed by j there. Give each such template a passing constant table at its guarded result for all arguments. Reject just the designated tuples on failing open tests and accept everything else. This requires only open or constant decisions at any particular graph. With e=0 the terminal record itself reads the closed test for its parameter tuple.


### Keeping the other signs in the very same test

For each free occurrence except the chosen one add a favorable flag as in the [simultaneous sign test](global-projection.md#all-signs-of-one-input-must-coexist). For each variable there is a lower and a higher predicate. They lie below and above all the main choices, also for Y. A positive flag means the variable has moved to its high choice, a negative flag means it has moved to low. At a positive occurrence use the positive flag as literal at the result. At a negative occurrence use the **negation** of the negative flag as the local literal. Both are increasing with the local predicate. At the chosen occurrence extend all the Y decisions of the main test by taking them true at high and false at low. Use these changes only on the designated records, leaving all comparisons and constant decisions intact. This realizes the required inclusions. With main predicates the new flags all vanish. The goal is passage if the main test holds **or any favorable flag holds**. In particular changing Y in the direction of the chosen occurrence suffices by itself, since all the alternating quantifiers have nonempty ranges.

To verify coexistence, at even path depth require the main test or any flag below, at odd depth the main test and the absence of every flag below. At each ordinary parent, for every off-path child use a template from the simultaneous sign test. Its requested formula is the same relative to parity, with just its flags (empty disjunction false or empty conjunction true). If it has no flags the unused input can instead be bottom as specified below.

* At even depth require the same indexed tuple in the rejection clause, but at every other child with flags require its template. Also require failure of the favorable literal at the result if present. A rejection is possible exactly for failure of the main test with no favorable change in any subtree or at the result.
* At odd depth retain the old indexed rejection using bottom at all other inputs. Add a rejection with just one other child at its specified template and all other inputs bottom, for each child with flags. Add a rejection with all inputs bottom for failure of the local result literal if present. A rejection is possible on failure of the main test or any favorable change below.

In either case the continuing child with index j already includes its own flags. Crucially each flag is the same across all j. Only the main subtest varies with j. At the terminal Y use a term slot for j whenever there is one, guarding the local type slots as usual. At even depth the indexing template at that term slot can itself carry the flags of its subtree, with the extra parameter j. With no flags there use constant passage. Require the other designated children as in the even rule, and failure of the indexed open test. At odd depth use a constantly passing indexing template and bottom in the other slots for the main test, plus the separate rejections for the children, with a distinct template header even at the indexing slot. If only type arguments are available for j, no term child needs flags. At the atom itself there are no further demands. All variable decisions at the main predicates are as before or constant, including on inputs outside the record formats.

At fixed p with the main assignments, the graph has a passing alternative at some main parameter. Hence passage equals the finite intersection of positive incident tests. Each gate omitting any required sign always passes. Indeed it passes after the corresponding favorable change by canonical typing, so it passes before it by variance. This works also on changing an older variable, using the actual older substitutions. A gate independent of x always passes by comparison with all inputs bottom.

If all remaining gates had smaller pairs for Y, then with e=0 each would have level at most d in the closed test, or be constant when d=0. With e=1 each would have level at most d+1 in the open test, allowing also the open atom itself. The intersection would belong to Σ at level 1+d+e in both cases, contradicting the choice at U. This proves the claim.


## Examples and limits

Write I=∀Y.Y→Y. With Z(I) as target, neither Z(∀Y.(∀C.Y)→Y) nor Z(∀Y.(O→Y)→Y) splits into it. The first case uses the type index even though C is vacuous. For the depth condition take

    S = ∀Y.((Y→Y)→Y)→Y
    T = ∀Y.(Y→Y)→((Y→O)→O)→Y.

The joint sign set is available and the greatest depth for Y is also available. They are in different fields, so Z(S) cannot split into Z(T).

On local ad81181 plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/pass_depth.py` (SHA-256 `4ce1d31710adb5eeefa491fcfc9e1fa9a99710e5be9726a2a51ed60b68e05abd`) passed 160 Boolean tuple tests. An initial trial allowing different flags at the two indices fails, as expected on inspection. A flag cannot remove an unrelated rejection at another index unless it is shared. The actual test uses the common change of one predicate. The upper and lower bounds are ordinary arguments, not consequences of the finite tests.

Of 10,180 closed types through ten nodes, 213 passed the previous width and sign requirements for Z(S) ≤ S. The depth coordinate alone rejected no further example this small. The extra argument bit rejected 16, leaving 197 undecided. Every identity control into Z(S) passed. The larger examples above were checked separately. The four earlier compressions at widths 1,2,3,6 still pass the necessary condition. The run includes 14 typed checks with 829 cached contractions including both Joint and Binary reader controls, limits 20,000 cached contractions and 50,000 traversal steps. Their reader equations still hold, and both carriers fail the separate Z self test.

Independent readback checked the countable interpretation, both upper tests and the diagonal distinction, flag clauses, examples and script. The problem is **open**. A maximal endpoint could be in a detached subtree. Can we remove parts that are used only to transfer themselves and force a maximal endpoint to play a role before it has any of its own arguments?
