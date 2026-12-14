# Can the first map exclude choices invisible to every reader?

14 December 2026 · 17-ARBITRARY · A110 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7695986032) · Base 981f11ccf962c1c9afa4f91d05c826f5186f2eb1

## Route before implementation

The actual extra field in [C105](../research/claims/C105.md) can store the previous separating handler because it never consults its first map. Seek a new powerset test for arbitrary closed T with H(T) ≤ T. Require a positive off-spine domain that goes beyond even a complete iterator step K(Z) = ∀X.(X→Z)→P X→Z. Aim for a repeatable reduction to controlling projections of input types, and find its limits at L(Z) = P Z→(K(Z)→Z)→Z.

### Keep a finite menu of labels

Use the marked C105 row semantics with candidates only at O,I,b,c,k. The last three are selectors with two, three and four arguments. O,I remain unrestricted, and each of the five admits total. All literal operands needed by marked typing are still available. For p passing P X the responses fall in five ranges, each dominated by its value on the greatest row at the corresponding label. No test for a negative property is needed in a graph. The bound comes from monotonicity and the permission of total.

Designate main, guard, center, one bit per index r and one auxiliary per r. R is again all closed graphs. For eight distinct colors let xᵢ carry code i on main and every auxiliary and bottom elsewhere. Let d have greatest at guard and bottom elsewhere. At k admit total, X consisting of bottom and the eight xᵢ, and competitors Y containing bottom, d and at most five colors. Every reader at X still passes at some Y, because comparable nonbottom colors are equal. Yet j, identity on the guard and bottom elsewhere, maps X to T and fails on d at **every** closed T. Follow the result path with bottom arguments and the bottom-only choice at O. A greatest guard survives every application.

### A missing color

At c use V(S,J) with J ⊆ S ⊆ R. Check the guard first.

* With source key require that main and every auxiliary agree, either all bottom or all the same pin(i,r), an injective marked pair. A nonnull response requires the center to supply either an omission marker for some color other than i or a wildcard with r in S. This test has priority if the guard has several keys.
* With the exact target guard require that main and every auxiliary agree, either all bottom or all the same output code out(r) for r in J.
* Forbid just the complete alarm. Its guard encodes the exact target guard of a handler result, its bits spell S and its auxiliary at every r in S is out(r). Encode every guard response in a region disjoint from the source and target. All other rows pass.

Admit at c also total and small choices that contain every possible trial response (main bottom and wrapped guard) and up to five ranges each having an actual maximum, plus bottom. Bit erasure in these responses supplies an admitted counterpart in every V. At b use the C105 two-element selectors plus total. No total choice can put all its good rows inside T.

The handler at V(S,S) returns the target guard only on k when the first map at d shows ground and the second map at bottom shows source. This forces X. At main and at each auxiliary, inspect the second map on all eight local input colors. Require the corresponding eight pin markers, and return the output for the first pin's index if successful, bottom otherwise. Since every colored row is legal at X, the source condition enforces agreement. The center input on them is always bottom. No single omitted color works, so the first index belongs to S. Without guard activation these observations are unrestricted.

At c the trial for S wraps the actual guard response to j and a constant source guard on the second map, and at auxiliary r reads the result of using the map sending each xᵢ to pin(i,r), bottom to null, with source guard and wildcard center. For r in S this entire call is legal. A matching complete alarm at V(S,J) forces every r in S into J. At V(S,S) the handler above realizes the complete alarm. Check the empty S separately. Use the outer choice at b as in C105.

### Compare the projection that the iterator can see

For fixed J show the possible main and guard graphs of K-input pairs f:X→V(S,J), p:P X do not depend on S. The policy in this comparison is the full W. Where the source marker occurs, each range with a passing maximum uses at most one nonnull pin color, by monotonicity and incomparability of the color keys. For O,I restrict X to bottom and the five response ranges of p. At b the two-point selectors are bounded and total has a maximum. At c replace a V choice by the five ranges plus bottom and all possible trial responses. The extra responses have the same main input bottom and can be admitted in the original V by changing only their bits. At k for X with a source marker retain the at most five used colors and add d. It still has source priority by monotonicity and all ordinary coordinates of bottom. When X has no source marker no replacement is needed. Total and competitors are already bounded.

Erase f's output bits, and replace its center by a constant omission marker avoiding the at most seven used colors. This keeps both observed graphs. It prevents an unwanted alarm and removes all dependence on S. In particular the first map is essential to the trial. Include the exact K, direct Z and independent inputs among the admissible operations ending at Z. Compute the possible main and guard outputs of each actual operation as a monotone function of J and collect the r with target guard and out(r) at main. Use intersection of pre-fixed sets to close under a finite list of such operations. A failed path forces S equal to this closure, since a proper closed J would preserve that path. Count the lists as in C105.

Check against the actual L field of both examples. In particular a treatment of K as a passing argument does not immediately cover K→Z as the input of an operation. Test whether a projection can depend on unboundedly many center requirements there. A graph selecting all colors at the guard is an early falsification test. No conclusion about arbitrary types before this is settled.

## Checked result

[C106](../research/claims/C106.md) proves this exclusion. The [operation grammar](../formal/FrontierResearch/HiddenChoices/Operation.lean) is slightly wider than planned. It also permits the whole reader P Z as an input to an operation. The complete K(Z) can be the final part of an operation. The proof has no hypothesis on normal forms, operand size, a numerical bound on instantiation, or the number of closed proper subtrees.

### Why the first map is detectable

The labels allowed for tests of universals form a list of five, but the theorem still concerns ordinary System F with unrestricted instantiation. The [marked typing judgment](../formal/FrontierResearch/ContinuumRequests/Relation.lean) uses only the tags of the environment for bare variables and O,I for compound operands. Every original derivation is accepted. The conversion of the two marked programs on arbitrary graph inputs uses the open inverse on a variable. Marking is applied to this equation via the typed conversion theorem of C103. The five labels belong to the semantic test.

At the hidden label k take [X and its competitors](../formal/FrontierResearch/HiddenChoices/Reader.lean) as in the plan. The checked version permits a competitor {d} ∪ D for any D contained in X and covered, apart from bottom, by at most five of its own good members. Good means closed under entailment at each coordinate. For the reader p take D to consist of bottom and **all** legal responses. A response has a witness at some label on some argument. At that same label grant the total candidate to the greatest argument. By monotonicity the reply there bounds the original reply, and belongs to D. These are at most five actual upper bounds. In particular no assumption about how many terms denote these values is needed.

The first map j is the identity on the guard and bottom elsewhere. Every value of X goes to bottom. On d the guard of the image is greatest, which [fails every closed type T](../formal/FrontierResearch/HiddenChoices/First.lean). Apply at bottom down every arrow and use the bottom-only choice at O for every universal. A greatest graph stays greatest and fails the final variable. Thus j rejects every competitor and total. More generally if any passing first map gives a ground token at this test then its guard output there is greatest by entailment closure, forcing the choice X.

### What the iterator can observe instead

Use the [V(S,J) relations](../formal/FrontierResearch/HiddenChoices/Menu.lean) in the plan. A pin is a pair with a color code and arbitrary closed graph as payload. Testing for a color uses one finite observation in the first projection. Two comparable pins must agree on the color. The signature bits are nonempty. The center and guard have separate coordinates. The wrapper on a trial's guard response has a third, disjoint tag. The marker for omitting color i requires a different color even for an index in S. Without this requirement, one common omission could allow all eight colors and an index outside S.

For an actual pair f,p admissible at a test of K(V(S,J)), choose any other signature S′. The [replacement theorem](../formal/FrontierResearch/HiddenChoices/Alternatives.lean) retains the label, the entire p, and the actual main and guard graphs of f. It obtains a choice under which this pair, with f changed only elsewhere, is admissible into V(S′,J). This lemma does not require the relation V(S′,J) itself on the trial menu.

Here are the bounds used in that argument.

* If all inputs except bottom are below five actual legal inputs, then the nonnull source-mode colors of their images under f are among at most six colors. Indeed the source key persists upward, as does the color of a nonnull image. Count the main image at bottom separately. Any further inputs with bottom main graph cost at most one additional color.
* At O,I use the five ranges of p, at b the two-element choices or total. Total itself has a greatest legal input. At k a competitor has at most one extra main-bottom input. For X, if the source marker is absent at bottom it is absent on every color, because the guard is identical there. Retain X in this case. When the source marker is present, shrink to the five ranges and add d. The marker persists there, and main and auxiliaries have their bottom-input values. This is where priority for a source marker is essential.
* At c, if the original choice is V, add [all possible trial responses](../formal/FrontierResearch/HiddenChoices/Cloud.lean) to the ranges. The extra rows have bottom main graph. With their bits erased they pass the original V. Hence the responses of f on these inputs agree in main, guard and every auxiliary with responses on old legal inputs. If the original choice already uses this enlargement, the same bound holds immediately.
* With at most seven colors used, the [new map](../formal/FrontierResearch/HiddenChoices/Trace.lean) uses an omitted color at the center and erases the output bits. Baseline and output obligations hold and no complete alarm is possible. There is no need to choose one smaller candidate for every reader at once.

### Why adding the first map changes the result

The [handler](../formal/FrontierResearch/HiddenChoices/Trigger.lean) uses the guard test of the plan. When triggered at V(S,S), the choice has to be X. All eight color inputs have bottom guard and center. Consequently all eight replies of f obey the source condition with a common center. Main and all auxiliaries must agree on each of them. If all eight expected pin markers appear, the center can omit none of them. It must be the wildcard and the first index lies in S. The [observation](../formal/FrontierResearch/HiddenChoices/Observe.lean) returning the first payload with a target marker is then sound. If a color is absent the ordinary outputs are all bottom. If the guard does not trigger the handler has bottom guard, which imposes none of these requirements.

Use the [trial](../formal/FrontierResearch/HiddenChoices/Trial.lean) of the plan. For each r in S, the first map j and the entry map into the r component, with bottom reader, are legal at the one hidden choice X. The guard is the same at every r. For the [trial to fail](../formal/FrontierResearch/HiddenChoices/Accept.lean) at a permitted V(S,J), equality of signatures and a complete alarm require every r in S to occur in J. The displayed handler realizes this at V(S,S). When S is empty the guard and signature suffice. The additional small choices at c admit the whole trial response by construction. The outer encoded choice therefore forces [one fixed failure](../formal/FrontierResearch/HiddenChoices/Policy.lean) at T which disappears on **every** deletion of one V(S,S).

### Closing under several observations

Work in the unchanged full policy W, after transferring the common choices at the missing positive binder. As in C105, freeze the assignment σ at the relevant domain of T's result path. Only Z and the binders introduced later or away from that path may vary. A passing argument in a domain ending at Z now induces a family of possible output indices depending on an input set J.

For every actual operation on a failed path, keep the syntax, the two depths, and the main and guard graphs of its head. For this code and J collect indices r visible in the target mode on a result path with **any** good head having those graphs. Permit every assignment over σ, with Z interpreted by any V(S′,J′) with J′ contained in J. Do not require the head itself to pass. This family is monotone in J by its definition.

The [projection argument](../formal/FrontierResearch/HiddenChoices/Project.lean) has two distinct directions.

1. Every index collected at S is in S. To see this, reproduce the observed coordinates along the original head under the actual assignment. First move to the actual signature, preserving J′. Independent inputs still pass. For a direct Z input change only the center and bits, and for P Z do this separately at each label using total. The [reader proof](../formal/FrontierResearch/HiddenChoices/Readers.lean) keeps the main and guard functions intact even at other inputs. For K apply the replacement theorem, possibly changing the hidden choice. Now increase J′ to S keeping the actual signature. The same input tests are legal by inclusion. The terminal target is an output of the original passing operation, so its index belongs to S.
2. If J ⊆ S contains all indices collected at J, the original operation passes at V(S,J). In this direction the signature stays fixed. Every actual argument tested at V(S,J) is still legal at V(S,S) by inclusion, including each map from the chosen hidden type. Only target outputs could be lost, and the hypothesis retains them all.

Intersect the sets closed under the finitely many coded families. This [least closed set](../formal/FrontierResearch/HiddenChoices/Closure.lean) exists by monotonicity, without any finiteness assumption on those families. It is contained in S. If strictly smaller, all actual arguments on the same failed path survive together. A terminal failure survives by inclusion, contradicting the test at that retained choice. Hence the [least closed set must be S](../formal/FrontierResearch/HiddenChoices/Failure.lean). The code is a finite list of C105 entries using nested records, including both depths. Cantor's argument again shows that [some deletion preserves failure](../formal/FrontierResearch/HiddenChoices/Boundary.lean) under the stated syntax hypothesis, giving the contradiction.

### The next obstacle occurs on the actual fields

For [the sample](../formal/FrontierResearch/HiddenChoices/Controls.lean) put

    Q(A) = ∀B.(B→A)→(A→B)→K(B)→(P B→B)→A
    T₁   = ∀A.(∀X.(X→Q(A))→P X→A)→A.

The step can obtain an A by instantiating Q(A) at A with identities, the iterator that projects a child using I, and the same projection P A→A. Both program types are inhabited. The guards for both C103 exclusions and for C105 fail here. The stronger exclusion applies.

For the actual quantified and Boolean packages take a fixed b₀ in S. Their common field has the form

    L(B) = F B→(K(B)→B)→B        K(B) = ∀X.(X→B)→F X→B

using the respective reader F. There is [one value of L](../formal/FrontierResearch/HiddenChoices/Escape.lean) for this b₀ which passes at V(S,S) and fails at **every** V(S,J) with J properly contained in S. It ignores the reader. On g it runs the eight-color handler with first map j and second map

    x ↦ g (constant iterator returning entry(b₀,x)).

At the full choice this second map takes X into V(S,S), so the guard argument applies. For r in S outside J, choose g to apply the supplied iterator at O and bottom arguments, then [relabel](../formal/FrontierResearch/HiddenChoices/Relabel.lean) every source pin by r, retaining its color and using the wildcard center. Outside source mode give the result bottom guard. This operation passes at V(S,J) since r lies in S. The [actual call](../formal/FrontierResearch/HiddenChoices/Supply.lean) produces all eight expected pins at r, forcing a forbidden target. No definability of this field by a typed term is claimed.

Thus controlling calls **to** K leaves a precise problem about arguments **consuming** K. The first map is enough to distinguish a hidden choice, yet an arbitrary consumer can reuse one common component of the source relation and relabel it by each missing index. Can a relation prevent this relabelling and still preserve the projection lemma? Other carriers and the original problem remain open.
