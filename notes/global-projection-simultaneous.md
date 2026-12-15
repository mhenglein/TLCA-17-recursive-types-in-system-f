# Keeping many earlier choices available

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7726621407) · local 47f321238b956e10443c34d22a5e16b878491c12, main d5f9ea7.

## Route

Try to falsify the [simultaneous condition](global-composition.md#a-count-that-increases-on-composition) as a sufficient obstacle. Modify the [fixed coalgebra](global-recurrence.md) with an operation opening a new mixed binder each time its step is invoked. Can the observing side retain all earlier choices and call them at both parities every time? Check the actual delayed traversal, including where the ordinary argument is fixed, and check whether these extra calls can affect the final answer. If this works, seek a stronger consequence of composition involving the role of the transferred choices. Check the reader controls, independent review and fast tests. Pivot at the exploration limit.

## A fixed pair with unboundedly many active assignments

Modify the [coalgebra](global-recurrence.md). Write I for ∀A.A→A with i its identity, and put

    K(A,R) = ∀Q.(A→Q)→(Q→A)→R
    M      = ∀A R.K(A,R)→R
    N      = ∀B.(∀X.M→(X→Z(X))→X→B)→B
    W      = Z(N).

The package pack_X(m,a,x) acts on B,k by k[X] m a x. Supply

    m₀[A][R] k = k[I→A] (λx.λ_:I.x) (λy.y i)
    e p = pack_W(m₀,Z(d),p).

Define d n by opening n at W with the following handler at X,m,a,x. Call m[X][W] on

    ΛQ.λu:X→Q.λl:Q→X.
        Z(λy.pack_X(m,a′,y)) (a′ x)
    where a′ = λv:X.a (l (u v)).

This is an ordinary finite definition of d independent of e. On m₀ we have l(u v)=v. Thus d(e p)=Z(e ∘ d) p as before, including the exact package after reducing a′ by η. With j=e ∘ d the n-layer equation is Zⁿ(jⁿ) p and the open base still fails. The number of operations performed to obtain this normal form is a separate matter.

In the unshared traversal with the original references and no reduction inside a delayed closure, the holder of the step and hidden state on D receives fresh u,l from m₀ each time, by entering the **same** M reference. The D handler runs on X and receives the new functions at the new Q. Enter the step with the state, retaining the unevaluated a′ for the new package. On the next observation the handler again receives m and a′. There are now two pairs through which the state is sent on the way into the original step. More explicitly, after r openings of m₀ the current step is the original a₀=Z(d) composed on the right with

    l₁ u₁ ∘ … ∘ lᵣ uᵣ.

The retained expressions also work if one reduces the administrative β redexes in the handler before starting, but keep the input references and do not simplify a supplied m₀ against them. The original step forces its state at the next exterior type operand. Each lⱼ opens uⱼ's output by passing i. The parameter of lⱼ is a terminal Q at distance two in K. The application of uⱼ has terminal Q at distance one. These visits are consecutive in this order as far as Q terminals of this assignment are concerned. They are followed by the state unchanged, on **every** supplied expression. No older pair is consumed. It is still present in the step of the next package. The D repackaging is private, keeping the same m.

Induction therefore gives one new execution at Q at exterior counts 0,2,…,2n−2, each at I→W. Each has both distances on its creation interval and **every** indicated later interval. All n can be visited in the final such interval. This is at the same written binder with the same closed type. The state can be a genuine open input. Replacing u by a constant with default result changes even the first surviving state head. The [simultaneous count](global-composition.md#a-count-that-increases-on-composition) alone is not a contradiction.

An initial expectation that the carrier still met the [consumer conditions](global-deep.md) failed. In M the positive A is mixed, with distance three at the input of A→Q. When reversed, its other use at Q→A is at distance two but is not a direct input. Neither set of conditions applies. This correction does not change the computation.


## The visits must be preserved together

For the fixed iterates of a split there is a **single injection** of all ordinary public type assignments into those two clocks later. It preserves their public sign and ordinary operands up to the same renaming of exterior names. For each external clock, form the word of all public visits. Each letter specifies the assignment binding its terminal and the parity of its distance from that assignment. Apply the injection to the assignment names and keep the parities. The resulting word must occur as a **subsequence** at the clock two later. This holds simultaneously on any finite initial set of clocks.

Indeed use the [first transfer edge](global-composition.md#lifting-the-assignment) for every assignment. In one pass distinct freshly introduced variables have disjoint trees. The same written binder can be used again at a different execution, but one execution of one type slot has only one operand. In particular if variables receive equal compound operands later this does not identify their slots in the old trace. Different visits have disjoint intervening passes in the delayed traversal. Together this proves injectivity. The first edges have the original signs because the two initial exterior heads have been passed. For each original visit select a traversal of its assigned edge in the net direction on the surface of its pass. This includes a terminal bound in that visit itself, for which we assert even parity, not distance zero. Each pass precedes the next in the order of actual visits, even with intervening pending suffixes. Thus the selections are in order. Determinism and the same naming convention as in the shift proof give the joint conclusion. One can discard letters for selected assignments from the comparison, keeping the subsequence requirement for any remaining assignments and their images.

In the first example, at zero there are two negative assignments with both visit parities, the X of the outer handler and the Q of the first call to m. At two only Q is born among the negative assignments, since the outer handler is not called a second time. The new A is positive. This already fails injectivity on these assignments.

### Testing order separately

Change the example in two ways. Add a Boolean to the package before m. Put false in e and true in every private repackaging. On false skip the call of m, taking a′=a. On true do what was done before. Also use

    m₀[A][R] k = k[A] id id.

These changes leave the desired successive heads available. At every later opening a′ again reduces to a. The false package gives true packages on the next step. In particular for the purpose of (1) of [the coalgebra calculation](global-recurrence.md) the result of d e now uses the constructor e₁ with true in place of false. Both constructors give the same observation by d, since the supplied m₀ has the two identities. Equivalently d e = d e₁ = Z(e₁ ∘ d), so on the base argument there are still reconstructions. The two closed constructors are distinct.

In the ordinary traversal keep only assignments visited at both odd and strictly positive even distances. These visits stay at positive distance in the shift by the terminal walk. In particular the zero and one distances at the Boolean binder cannot qualify it. At zero there is the one negative X. At each clock 2i for i≥1 there are births of a positive Aᵢ and a negative Qᵢ. They all have operand W. On these assignments the counts and signs allow X to go to Q₁ and thereafter each A and Q to go to its successor. Indeed this is forced, since each needs both parities and there is exactly one such birth of the required sign at the target clock. Nothing is assumed about other slots such as the Boolean.

Write + for an even visit and − for an odd visit. The filtered words are

    0    X+ X−
    2    X+ A₁+ Q₁+ Q₁− A₁− X−
    4    X+ A₁+ Q₁+ Q₁− A₁− A₂+ Q₂+ Q₂− A₂− X−.

These follow by the composition of the steps in order of birth. Older pairs take the outputs of younger pairs, so a call by name uses the older functions first. In going from count two to four one needs both Q₂ visits between the Q₁ visits. They are later instead. This refutes the required word inclusion on the displayed restriction alone. A bare assignment at Q is a genuine ordinary activation and need not be an additional private case. This is a reason to use the ordinary traversal in this test.

## All the ordered words can survive

Use N without the Boolean and m₀[A][R] k = k[A] id id. Define d on n by opening at W with handler

    ΛX.λm a x.Z(b_X(m,a)) (a x)
    b_X(m,a) y = (m[X][W] (ΛQ.λu l.pure (pack_Q(m,λq.Z(u)(a(l q)),u y))))[N] id.

Use the original definition of e with this d. The difference is to **change the hidden state type at each repackaging**. On the supplied m₀ the result b_X(m₀,a) y reduces to pack_X(m₀,a,y) by the structural identity equation for Z. Thus the same one-step and n-layer computations hold. There is no βη identity at the final argument for n>0.

Index the outer Z levels of the branch by i starting at zero. At count zero write B₀,X₀ for the two original choices W. At count 2i for i≥1, write Aᵢ,Rᵢ for the choices at m and Qᵢ for the binder introduced at the callback. They all receive W. Let Lᵢ be the binder of the Z result at the original step. It receives the fresh exterior type. Set

    V₀ = B₀                       Vᵢ = Rᵢ for i>0
    Cᵢ = X₀ A₁ Q₁ … Aᵢ Qᵢ.

The **whole** word at count 2i, without filtering, is

    Vᵢ+ Vᵢ− Lᵢ+ Cᵢ+ reverse(Cᵢ)−.

The word at 2i+1 is Lᵢ−. A sign on a list applies to each member.

To check this in the unshared traversal, the first package uses the two visits at B₀ and then calls the original step. Its argument of type X₀ is forced, obtaining the original supplied state. The first pair of state visits has distances two and one. The original step supplies its answer to the current continuation at L₀. The next package and its state are needed only under that exterior head. At each later opening of a package the call to m with its callback produces the two visits at Rᵢ. The package itself is formed and opened on D, receiving the previous m, the new step and the new state. All further private lifting under Z preserves the bare answer and leaves the new state argument delayed.

More explicitly, writing a₀ for the original step, after i renewals the D step has the successive form

    aᵢ q = Z(uᵢ) (aᵢ₋₁ (lᵢ q)).

The use at the current result therefore calls a₀ with l₁(…(lᵢ q)…) after passing the current answer through the lifts. This gives Lᵢ+. Forcing the input to a₀ gives X₀+. Each lⱼ call and the entry to its argument give Aⱼ+,Qⱼ+, in order of increasing j. The state q was formed on the preceding return. Its actual argument is uᵢ applied to the state of the preceding lifted step, which itself is uᵢ₋₁ applied to the preceding one, down to the state supplied by the original step. Thus the u calls and entries to their arguments produce Qⱼ−,Aⱼ−, in reverse order, and finally X₀−. In the original argument it is the supplied state. Later it is the new one at the third input distance under X₀. The remaining argument through the original Z continuation has terminal Lᵢ, giving Lᵢ− after the exterior state head. The next operations are again private until the new call of m. The extra wrappers at deeper E,D layers operate privately on their respective sides, as in the [first coalgebra](global-recurrence.md#check-of-the-fixed-choice). No other use of the public root, handler or M occurs.

Now send B₀ to R₁ and X₀ to Q₁. Send each of A,R,Q,L to its successor. Signs, ordinary type operands and all the displayed words agree under the ordered injection, shifting the exterior type variables too. The state subword skips the first two positive and last two negative visits when necessary. This even gives a fixed map on the written type slots as suggested in review. Thus the ordered comparison is a strict improvement on the counting test in the preceding example, but it is insufficient.

## Where the chosen operand came from

The first-edge injection preserves more than type equality. Number the copies of the two programs in the iterates from the outside, starting at one. Decorate each arrow and universal in an ordinary type application operand with the number of its copy. When doing type substitution carry these marks on the inserted syntax unchanged. A freshly introduced type variable has its own exterior name. Ignore all annotations when checking typings and conversions. The extra application of a type in a displayed wrapper is at a variable. Keep fixed auxiliary defaults as part of their original programs.

Under the shift, **each constructor of a type operand in the image comes from a copy one farther in**. The exterior type names shift as well. Indeed redo the [ordinary head comparison](global-composition.md#replaying-one-pass-inside-the-next-iterate) with the annotations on actual type arguments. An old inner private substitution has the same input types, with decorations shifted, and retains the shifted decorations of its own syntax. At an intervening pass take the incoming decorated operand for the fresh external variable. Its outgoing type occurrence is the variable itself, with the very same actual substitution. More explicitly, along the transfer path each public instance to the next vertex is bare. It can introduce no new node in this type. A parameter of a case identified by its marked execution has the same actual operand, including the annotations. Thus the **first edge** receives the entire decorated operand and the reference awaiting the other end also receives it. The remaining inner substitutions proceed as before. This is simultaneous induction on the visits up to each finite prefix. It is made in the delayed traversal, without normalizing type annotations by any operation that could replace an operand by an independently written equal type. The decorations on the *ground* copies of a written public type in term annotations do not enter the argument. Only actual type application operands are tracked.

The nested example now fails. The negative X₀ receives W from the first encoder. Its image must be a negative assignment born at count two at the W of the second encoder. The only negative choice there is Q₁. But A₁ receives the earlier X₀, and Q₁ receives that A₁, so its W is the first one. In fact every Aᵢ and Qᵢ has that very origin. The script uses different bound names on the literal state choices to see which assignment was passed, comparing types up to α for the ordinary words. It also verifies distinct fresh result names. Marking the origins does not license discriminating on them in System F.

Consequently the simultaneous count in a genuine split requires arbitrarily many distinct **copy numbers** of each constructor node in the ordinary pattern used for the comparison, even with the written slot fixed. The starting persistent assignment has a compound operand so there is such a node. This argument constrains supplied operands, not all realisations with some other labeling scheme.

### Checks

On 47f3212 plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/simultaneous.py` (SHA-256 `92050923c3b15bed97b50cbf7df46f6f328c388164aba30ecf41d6d33fd7b6f8`) passed 26 open checks including Joint and Binary, with 3,138 cached contractions. These cover the first reconstruction equation, base failure and change on dropping the state for n=1,…,4. The additional delayed traversals use n=1,2,3,4,7,12,20 and verify the occurrences by execution, time and distance. At 20 they take 34,393 steps. In the second example the script checks the filtered words through n=12, giving 23 assignments in 8,763 steps. The nested case checks both equations for 1 through 4 layers, with all words and their inclusions also at 9 and 16 layers. The largest of these runs used 22,417 steps. The limits were 20,000 cached contractions and 50,000 steps per traversal. The tests on specific terms are separate from the general arguments.

Independent reviews checked the simultaneous injection and positive distances, the ordinary delayed words, the equation after changing the hidden type and the decorations. For a case retain the entire decorated values of all parameters at creation, through copies. Equal undecorated types alone are inadequate. Fix long syntax before decorating and avoid η reconstruction after substitutions. One can also retain lexical positions of constructor nodes within each original program, by the same induction.

These are ordinary arguments conditional on the one-pass comparison. The original question is **open**. Can a method reach each deeper copy's own state type and return that very choice, while retaining enough of the entire hidden package for a final arbitrary open request?
