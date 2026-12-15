# What a repeated pass can inherit from its parent

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7727441194) · local d87f60bd89595a68d5b743751e484569d0f68a11, main b3f9f85.

## Route

Use the [exact pass substitution](global-layer-origins.md) for the iterates of one split Z(S) ≤ S. Retain the parent of each public visit, including the exact occurrence and its earlier assignments. Each lifted chain of visits has a finite list of written addresses. Try taking powers to stabilize the ancestry maps. Ask when a recurring type assignment has to be at a proper descendant or can instead be repeated at its own written address, and which earlier occurrences can then play its parent. Check multiple type slots, the two lists, the reader controls and the effect of case excursions. Seek a contradiction for arbitrary finite S. Require independent review and fast tests, pivot after the exploration limit.

## An earlier dependency at a particular transfer

The parent of a public reference is the visit that supplied it. A reference used repeatedly still points to that visit, including the actual earlier choices. Looking for a bound on how often this happens did not give a decrease. Instead vary information available at **two different passes**. One pass will have to inherit information from the other. The proof uses the earlier [public game](global-interfaces.md#what-gets-tested), with a new comparison of the data at the two times.

Suppose Z(S) ≤ T for finite closed types, allowing b:O. First use the [isolated application](global-projection.md#isolating-a-single-use-of-the-encoder) on open p and f. Open the long identity at the remaining S as in the [pass comparison](global-composition.md#a-tree-for-each-fresh-type). Take any spine b in that S. Suppose a term domain U on b has free occurrences of X and Y, with X bound on a strict ancestor of b and Y bound on b. Use the [group graph](global-dependence.md#a-finite-graph-of-choices) for all statements about paths. A source reaches a group if it occurs free in a child assigned to the group or reaches it by following further edges.

1. Some edge of the actual transfer path Pᵧ at b has an **earlier ancestor visit** at a proper prefix of its public address whose actual type operand contains the external X free. This earlier visit was already made before the pass of b, no earlier than the pass introducing X.
2. Suppose in addition that in U an internal group C is reached from **both** X and Y. There must be a path of at least **three groups** in T, none on its leading spine, ending at the sign of C in S. More precisely, the first group supplies an earlier operand as in 1. The second is at an activation in the pass of b. That activation is an ancestor of, or equal to, a transfer of Y on Pᵧ, with the first group above both. The last group is inside the type of a public term argument tested in this pass. It need not actually be opened in this pass. There may be intermediate groups.

The assertion about an operand is about its whole value after previous type substitutions, before evaluating external variables as codes. An operand containing X need not equal X. Part 1 also gives an edge between two nonleading groups as shown below. The conclusions on actual visits refer to the isolated split. Isolation is unnecessary if the requirement that the groups be off the leading spine is dropped.

### The game at b

Trace to b with the earlier exterior terms at bottom and the earlier predicates interpreted canonically. No earlier answer is computed by applying a semantic bottom. The trace is the syntactic traversal under the neutral heads, taking their indicated arguments and extending the assignments. We evaluate their environments on graphs. All earlier assigned terms pass at their canonical types by typing and the fixed menu policy. Use the [width convention](global-menu-game.md#the-lower-experiment), after choosing the whole finite derivation and trace. Fix all codes. Graph values are independent of predicate assignments and of the menus.

Let the incoming side at b try to establish passage of just one argument x at U. Supply bottom at the other term arguments. As in the public game, at each public type slot opened in this pass the supplier chooses a predicate, and at each term slot the supplier loses if its argument fails. If all pass, the incoming side wins. Pin to the given predicate of each fresh local type variable **just the transfers along its path** to the required head. Leave all other new choices free. In particular two assignments receiving identical types need not be identified. One can pin all transfers of the other locals if desired.

The incoming side wins exactly when x passes at U. Indeed if x passes, play canonically on the incoming side. Every required choice agrees with canonical play since the transfers along each pinned path start at the incoming variable and each prior transfer on it is pinned. This maintains local typing at all receptions until the opponent first loses. For the converse play canonically on the opposite side against a winning strategy. Its prior environment passes, including the earlier exterior variables. No supply fails. At the required exterior head the inherited free type predicates are canonical and the local operands at the ends of the paths have the required predicates. The head arguments therefore pass. They are precisely the supplied arguments by open conversion, including on arbitrary raw graph assignments. The [private typing argument](global-interfaces.md#why-the-private-contractions-are-safe) only requires that each end of a private compound use the environment at that operand and that the earlier terms be passing before the current pass. The roles of E,D are exchanged at a negative b. This proof of pinning is simultaneous along all paths and does not need a declaration on a sibling branch.

### Separating the components

The winning formula uses conjunction with the incoming supplier's actual term tests and disjunction with the negatives of the opposite supplier's tests. Call those signed term tests gates. New unpinned choices have existential or universal quantifiers respectively. All their ranges are unrestricted candidates containing bottom. Pinning is substitution of a parameter. Connect gates when they use the same **unpinned new choice**, taking transitive closure. Each gate depends on the predicates at the free variables of its public domain under the enclosing public assignments. Include each gate even if isolated. The vertices for the earlier choices and the pinned parameters are fixed inputs, never links. A vacuous choice is harmless.

By [eliminating from the inside](global-interfaces.md#proof) the formula becomes a finite positive Boolean combination of factors, each using one component. For an existential use disjunctive normal form to move independent factors out of the quantifier, and dually for a universal. A factor retains the signs of its gates. The number of resulting factors is fixed before choosing the predicates or menus.

Vary the predicate of X by a row index and that of Y by a column index, independently. The only way a factor sees the row is through an **earlier assignment with X in the actual operand**. All other earlier predicates for the same menus and codes are independent of X. The only way it sees the column is through a Y pin. A later choice of a compound mentioning X or Y is an unpinned quantified predicate, not an evaluation of that compound at the external predicates. Formulas of the gates test actual graphs, which were held fixed, with domain predicates determined by the public assignments.

To prove 1 take a fixed x comparing the two predicate rows for equality, with infinitely many possible rows on each side. This is [the comparison at a child](global-dependence.md#building-tests-at-a-prescribed-type), using just the two free occurrences. Hold the menus fixed. Without a component seeing both indices the formula has only finitely many distinct rows as a Boolean matrix, impossible for equality.

### Common ancestry

Here and in 2 keep the dynamic opening of each public binder distinct. In a component seeing the column, consider all new choices occurring in its gates, **including pins**. Choose a shallowest such occurrence. Every gate using that choice is in a domain below its activation. If another gate is joined by a new choice, the latter is on the same path at or below that activation, by minimality. The new gate is still below the activation. Thus all gates in the component lie under a single such activation. A fixed earlier occurrence used by one of these gates must be a strict ancestor of this activation. It is common to all their public paths. In particular the Y pin is below the earlier X-bearing occurrence. The latter cannot predate X. In the isolated split even the first pass at S comes after the one use of the public leading spine.

For the group statement the shallowest participating choices belong to one group there. In fact the new choices of one gate lie on one public branch. At a single spine any of them are grouped by the child containing the gate. At different spines the earlier variable is free in a child assigned to the later group. Along a chain of joined gates this gives reachability from the shallowest group. To see the upward step in detail, every choice reached this way is in a child at the shallowest activation containing a free occurrence of some member of its group. Any further gate using that choice is in **the same child** unless the choice itself is at that activation, in which case its own occurrence suffices. A further new choice on the path to that gate is either at the shallowest activation and in the same group or below it. If it lies strictly between the shallowest activation and an already reached choice, it has an incoming path from the shallowest group whenever it is linked to that choice by this gate. This last assertion needs care about which child witnesses the link. We give a direct verification below.

Suppose a group H has already been reached by a path from the shallowest group. A new K above H in the same gate has a variable free in the child leading to H. If the path already has a group at K's depth above H then both groups share that child, hence coincide. Otherwise take the path edge crossing K's depth. The edge's source variable occurs in a child of its target, so is free also in the child of K leading to H. This gives the edge into K from that source. The cases at or below H follow directly from the common gate. Finally, any gate involving an old X-bearing choice lies in a child of the shallowest activation assigned to its group, by the same reachability. This gives the edge from the old group to that group.

## A joint test with an internal quantifier

### Lower bound

Write G for the set of closed graphs, κ=|G| and λ=2^κ. Allow finitely many rows and λ columns. For **each table** W on these indices we can choose a menu at a single wide label so that the fixed graph x passes at U precisely on the entries of W, or precisely on the complement if C has positive sign relative to U. Here the first alternative is for negative relative sign. The predicates Xᵢ and Yⱼ encode the two indices independently of W. The graph x and all other parameters are fixed. Menus increase by inclusion with W. These menus need not have first-order definitions.

Indeed choose paths from X,Y to C. There is a common group with both sources entering directly from their free occurrences, with a path from there to C. Choose the shallower first group on the two paths. If the other first group is deeper, the corresponding source occurs in the very child leading from the shallower group to C. A variable of that shallower group also occurs there by its next edge. If the depths coincide, both groups coincide by the same child, or both are C. Use the [programmable row test](global-menu-game.md#the-lower-experiment) carrying the pair of indices from this common group. Compare the designated coordinate with each free source and copy pairs by agreement within and between groups. At C give the selected binder the true-flag pairs in W and a fixed false-flag dummy. Demand the true flag. All agreements and flag checks are local row tests at the fixed labels. On a shared child use disjoint mismatch headers and the continuing main tuple as in the [path construction](global-dependence.md#following-a-path). The negations at successive spines, including skipped ones, give the asserted sign. This also verifies that on the same graph argument changing W never changes a raw public argument.

### Upper bound and diagonal

Internal predicate quantifiers of any gate which are detached from **all** new choices used in that gate may be put into the earlier data. Include pinned parameters as new sources. To check this, factor by [groups](global-relative.md#a-relative-rank) with the earlier assignments fixed. A maximal detached part has a truth table on finite graph tuples independent of all new predicates. There are at most λ possibilities. The menus *inside* this part may depend on W. The predicate assignments and these tables for any fixed finite set of rows, including everything chosen before b, together have at most λ possibilities and are independent of the column. Call this earlier data. After fixing it, the only remaining menu dependence in a component can be at internal groups reached from its new choices. Internal graph and code quantifiers by themselves read no varying menu. A vacuous predicate binder can be dropped since each menu is nonempty.

First ignore signs. Of the finitely many output factors let m be the number in components without a row source. Pick k>m rows. For each potential tuple of earlier data, also including the truth bits of all factors without a column source on those k rows, reserve one distinct column. If no component seeing both indices has a reachable internal group, then on this column every such mixed factor is fixed for those data. The other m bits independent of the row admit at most 2^m full column patterns. Select a missing pattern out of the 2^k possibilities and prescribe it by W on that column. This works simultaneously for all possible earlier data. The actual data of the resulting menu then give a contradiction.

### Signed version

Use the [lexicographic cuts](global-menu-game.md#why-the-earlier-data-cannot-pay). There are more than λ ordered cuts on a set of at most λ thresholds, with any two distinct cuts separated by a threshold. Set k=2^m. Index columns by strictly increasing k-tuples of thresholds, using at most λ columns. For each cut take the table with entry (i,j) present just when threshold i of tuple j is in the cut. These tables are nested. Fix k+1 cuts in strictly increasing order with identical earlier data, including the row-only bits. This is possible since the number of data values is at most λ. Select one column with successive thresholds separating those cuts. The desired column patterns are all distinct and increase with the cuts for negative C at U, decrease for positive C.

Two of these cuts have identical values on all m bits for this column. Suppose all internal groups reachable from new choices in components seeing both indices have the wrong sign for the change. With the earlier data held fixed, every such factor is monotone in the opposite direction. Indeed an existential choice at an enlarging menu can only help, a universal can only hurt. All other quantified ranges, including the newly played public choices, are fixed. Factorization uses only positive combinations after signs have been taken into account. Thus the two output patterns are comparable in the wrong direction, a contradiction.

At positive b a public internal group of sign t in T has sign −t in the winning formula. At negative b it has sign t. Since U is a domain of b, the required agreement of the formula sign and the sign of C in U says exactly that t equals the sign of C in S. The common ancestry argument yields an old group and a current group. Inside the gate with this required sign, a new source has a path to the internal group. That source's group is reached from the shallowest participating group, possibly being that group itself. The first internal edge is below the gate boundary, strictly below its source. This gives 2.

## Counting from the two ends

There is a stronger argument for **arbitrarily long paths** using the equality test and ordinary Ramsey theory. The earlier signed endpoint test remains useful because this argument initially counts groups without regard to sign.

For a finite branch of the external η tree use any consecutive segment of passes. Keep every public activation in the segment and **all** its fresh type slots, pinned or unpinned. Join two such slots when some gate in the segment uses both of them free in its domain with these actual bindings. Use components of this undirected relation, including isolated vertices. Keep the individual openings distinct. Passing an operand along **does not** join two slots. Earlier assignments made before the segment are parameters. A gate with no segment variables is a separate test.

For an external type variable X introduced in the segment give its successive transfers on Pₓ weights +1,−1,+1,…,+1. For a component D write n(D,X) for the sum of its weights there. This can be negative or zero. Summing over all D gives one.

**Conservation.** If two distinct external type variables X,Y introduced in the segment occur free in one term domain of the last spine, then

    n(D,X) = n(D,Y)    for every D.                              (1)

The same holds if the domain was on an earlier spine of the segment. Apply the last-spine assertion to the prefix. Extension can unite components, but cannot split them or add new transfers to the given paths.

### A game on the whole segment

Use the comparison graph at the indicated last domain, with all other inputs bottom, including term inputs introduced on earlier passes. The two compared variables have separate families of predicates indexed by the natural numbers. At indices r,s the argument passes exactly for r=s. Fix the policy and codes throughout.

The player trying to establish passage is the incoming side of the **last** pass throughout the segment. Use exactly the public tests and choices as before, now from the beginning of the segment. Keep the syntactic traversal fixed. At each earlier surviving neutral proceed to the indicated argument, introducing its list. Do not run any new test of the neutral or its arguments at this transition. There is no pending computation over an external neutral. A new outside term variable enters with the indicated graph, bottom until the final list.

Temporarily allow the pins along either of the two paths to be assigned different predicates at the same code. Give all other paths their usual constant assignments. Read each varied path **from the endpoint of the player trying to establish passage**. This may reverse a path. Its length is odd so this preserves each transfer's weight.

* For a forward test, require equality of pins 2 and 3, 4 and 5, etc., on each such path. Use the first pin as the predicate at the starting endpoint. If the indicated argument passes at the two starting indices, the player can win.
* For a backward test require equality of pins 1 and 2, 3 and 4, etc. Use the last pin at the opposite endpoint. If the argument fails there, the player cannot win.

The two assertions can refer to different games. To verify the first, play canonically on the starting player's side. In the original path order, if it introduced the external variable then its first supply is at that variable. Every further supply along the path must equal the preceding reception. These are precisely the forward requirements. If instead it received the final variable, it supplies at the even positions in original order, each equal to its preceding reception. In reverse order these are again the forward requirements, with the endpoint predicate given by the last reception in original order. The opposite player's canonical play gives the backward requirements.

The canonical typing invariant only has to hold for **one player at a time**. Before the segment use the canonical assignments on both sides. Throughout the segment keep the verified player's term and type assignments with their own predicates as in the private typing argument. On entering an earlier neutral's argument, the new body on that side, if it is the supplying side, is precisely the argument expression with its previous assignments. Its initial introductions use the lexical type of that argument. A term introduced there with graph bottom passes at its declaration. The other side retains the term variable whose expansion is required, also at bottom. Any earlier type variable in the argument declaration has the endpoint predicate of the side containing it. Indeed at the creating pass these are the introduced variable and the last lexical type argument of the surviving head. Passing to a domain preserves their respective occurrences and interchanges the sides. A stored declaration keeps its earlier assignment. This is the endpoint induction of the [surface comparison](global-composition.md#every-terminal-uses-the-whole-path). No equality between the two endpoints is needed at an external neutral. The surviving head is never evaluated as a private application connecting them.

Thus a passing input at the last introduction suffices for the first assertion. For the second, canonical play by the other player against a winning strategy would give passage of every supplied argument at the final neutral with that player's predicates. The raw graph of the indicated argument equals the original input by the open identity with the same codes. This contradicts the failed comparison. These two implications do not assert that the entire earlier term derivation admits a single interpretation assigning different meanings to the same variable.

### Shifting the indices in one component

To prove (1) fix D. For each of the paths under comparison, walk along the transfers from the chosen starting end. Begin at integer height zero. On an odd transfer in D go up one. On an even transfer in D go down one. Stay level on all other transfers. At each transfer choose these two heights as indices, subject to a simultaneous increasing relabeling into natural numbers.

| Position | Forward pin | Backward pin |
| --- | --- | --- |
| Odd | height before | height after |
| Even | height after | height before |

Use the corresponding candidate family of X or Y. These are distinct transfers even if their parameter values coincide. The forward equalities hold by construction and both starting indices are the relabeling of zero. The backward equalities also hold, with final indices taken at n(D,X) and n(D,Y). If (1) fails the two games consequently have opposite outcomes.

Outside D the indices of corresponding pins have not changed. Within D **every varied pin has increased by one**, including those at downward steps. This is before relabeling. Apply the finite factorization as above, now with all pins as individual parameters. Joining also by shared pins can only unite components. Each resulting factor involving any changed pin sees no varied pin outside D. If there are no changed pins, (1) already holds. Otherwise, let r count the distinct forward heights for these changed pins. Color each increasing r-tuple of naturals by all the truth bits of these factors at that tuple substituted in order of the distinct heights. All other parameters of the factors are fixed. There are finitely many colors. By infinite Ramsey for r-subsets take an infinite homogeneous set. Only this elementary form is needed. For r=1 use pigeonhole. For r+1 successively pick a least point and restrict the remaining infinite set by the r case to make the color with this first point constant on the tail. Finally retain an infinite set of picked points with the same constant.

Relabel the whole finite interval of heights by increasing elements of this set. The backward tuple of changed pins has exactly the order and repetitions of the forward tuple. Thus all these factors have the same values. The other factors agree directly, which contradicts the opposite outcomes. This proves (1).

In the single-pass version one can also take an older X compared with local Y. Shift just Y. If D has nonzero count for Y but no gate in it sees an earlier choice whose operand mentions X, its factors with changed pins are independent of the older row. Choose the homogeneous set first and then give X the relabeled index of zero in both tests. This gives the same contradiction. Thus **each** component with nonzero count at Y needs such an earlier choice for every earlier X compared with it, even in different domains. The components and paths do not depend on which comparison graph is subsequently used.

## A path bound without collapsing repeated signs

Count one for each group on a directed path, including consecutive groups of the same sign. Let h(S) be the maximum, with zero for an empty graph. Let h₀(T) be the maximum after deleting the leading groups and their edges. The result for a split Z(S) ≤ T is

    h(S) ≤ h₀(T).                                               (2)

Take any directed group path G₁,…,Gₖ in S. Its spines lie on a single branch. End the traversal at the spine of Gₖ. For each i take the suffix of this branch starting at the pass of Gᵢ. In **each** choice component of that suffix the signed counts of all variables in Gᵢ,…,Gₖ are equal. Indeed the links in a group are by co-occurrence at a domain. An edge of the path also has such a witness between one earlier and one later variable. Use (1) up through each witnessing spine and then extend. This handles skipped spines too.

In the first suffix take a component with positive common count. Restrict to the next suffix. Deleting earlier visits and gates may split this component. The path of any variable of G₂ is wholly in the second suffix, so its former positive count is the sum over the parts. Choose a contained component with positive count, and repeat. There is no condition to check for the empty path.

Each selected component has a shallowest public activation as in [common ancestry](#common-ancestry). Its group reaches the groups of every participating choice. For a singleton with no gate, positive count entails a transfer at a nonvacuous binder since every external group member has a terminal and the [terminal walk](global-composition.md#every-terminal-uses-the-whole-path) crosses that edge. The shallowest activation in the i-th component occurs in the pass of Gᵢ. It is an ancestor or the activation itself for a transfer at Gᵢ, and cannot predate that pass in this suffix. In particular the nested components' shallowest activations are strictly descended, with strictly increasing pass times. Within the preceding component each new shallowest group is reached from the preceding one. They give a path of at least k groups even if the connections use different gates or siblings. All are below the leading spine of T, proving (2).

### Tight length

When h₀(T)=k the last selected component has only one activation and one group. A further participating descendant would lengthen the path. All transfers from Gₖ in it therefore have the same weight, necessarily positive. The public group has the sign of Gₖ. If the common count is t, it has at least t times as many binders as Gₖ by disjointness of transfer paths. Each selected transfer has all the terminal parity requirements of its source, at positive distances when required.

In particular when S=T choose a longest path maximizing the number of binders in the last group. If the split exists then h₀(T)=h(T). In the nonempty case the selected final count must be one and the transfers there give a bijection of the two final groups. This does not yet make the terms or even the domains of these binders identical.

## Controls and checks

For the signed test alone take

    Q = ∀I.(∀J.(I→J)→J)→I
    U(X,Y) = ∀C.(X→C)→(Y→C)→C
    S = ∀X.(Q→Q)→(∀Y.U(X,Y)→X)→X.

Both endpoint signs of the [one-source test](global-menu-game.md#one-necessary-edge) are available off the leading spine. There is no three-group path there. The common C in U demands one ending positive. At the identity Z(S) ≤ Z(S) and at the [delayed callback](global-interfaces.md#why-discarding-every-private-return-fails) with its whole S slot, this test passes. The actual Joint and Binary reader carriers do not give a common C for this comparison. The earlier one-source exclusion at Z still applies to them.

To test (1) with a negative intermediate count let K(A)=∀Y.(Y→A)→Y→A, S=∀X.K(X)→X, R=∀B.S→K(B)→B and T=∀A.R→K(A)→A. Use

    e z [A] r k = r[A] z k
    d t [X] k   = t[X] (ΛB.λz l.z[B] l) k.

In long forms lift both through Z. In the public type Z(T), after the outside answer, the three X transfers have indices 1,2,3 and the subsequent Y transfers 4,5,6. The public term gates connect exactly (1,6), (2,5) and (3,4). The two sets of counts on these components are both 1,−1,1. The script checks the actual links by inspecting the earlier assignments on entry to the public references.

On local d87f60b plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/pass_parents.py` (SHA-256 `915ac23cf801deaeac455b34047cff778df7125c63dcdab532e9ab94863f1aa2`) passed eight typed checks with 276 cached contractions. These include the two reader recoveries and iterations, their separate late callbacks, the pair above and the delayed callback. Limits are 20,000 cached contractions and 50,000 steps of the delayed traversal.

* The two implementations of joint reachability agreed on all 6,835 bodies through eight nodes with two allowed free variables, one node for each variable occurrence, universal or arrow. There were 36 hits. The small table and signed chain comparisons passed 98,304 and 2,066 cases respectively.
* All 43,690 choices of changed positions for odd paths through length 15 gave the required endpoint indices, paired equalities and simultaneous unit shifts.
* Of the 10,180 closed types through ten nodes, the height inequality for Z(S) ≤ S fails at 6,090. Of those at equal height another 3,488 fail the final sign or width comparison on some longest path. None fails when testing Z(S) ≤ Z(S).

The finite calculations are tests of specific programs or of consequences. Independent reviews checked the common path and menu tables, the signed cut argument, pinning, the two canonical implications on longer branches, the Ramsey step and strict descent of the nested components. The signed cut argument and the width consequence were suggested in review. The bounds are ordinary proofs conditional on the earlier public game, transfer and graph constructions.

**Open.** A longest path can start in a detached component at a proper domain. The counts do not yet connect such a component to the leading spine. How can the very same detached group give all its own transfers and also be used to carry an earlier part of the calculation?
