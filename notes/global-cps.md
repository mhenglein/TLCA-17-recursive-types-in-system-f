# A single continuation and the whole carrier

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7720666972) · local base 55b16b358ada5e71d9690dc33dd50a7ce6a692f5, main 5d84a80.

## Route

Use one fixed positive body Z(X) = ∀A.(X→A)→A. Seek an obstruction to a split at **any** finite closed T under the [original law](../sources/mendler.md). For a constructor E and a full recursor take the answer Z(T) and step

    ΛX. λj:X→T. λr:X→Z(T). λq:Z(X). ΛA. λf:T→A. q[A] (λx:X. f(j x)).

The full law yields a term d such that

    d (E p) [Y] f =βη p[Y] f

for independent p:Z(T), Y and f:T→Y. The first map supplies identity. No law just on p of the form ΛA.λk.k z suffices. For example T=∀B.B, E p=p[T] id and d z=ΛA.λk.k z work on all those inputs and lose p on an arbitrary open input.

By [isolation](global-projection.md#isolating-a-single-use-of-the-encoder), an application list Ω on T with a single use of f recovers p[Y] f on the actual E p. There is no need to preserve an index or reader in the handler. Test the following possible route before inferring a strict decrease. Use η-long derivations, isolate also the single occurrence of the *term input* t:T to the handler, and separate the part in which a term can use the structure of a private argument from the part in which only its variable name is available. Can a whole arbitrary T return through the chosen occurrence under the restrictions this puts on its typing? A proof has to include private instantiations of arbitrary size, overapplication past the original result variable and re-use of the terms supplied at earlier calls.

Try to falsify any restriction first on a private operand carrying a whole closed type, on finite layers into a common carrier and on the earlier Joint and Binary open equations. Use the [predicate bound](global-dependence.md) to detect which binders actually matter. Stop the approach on the exploration limit if the same private-operand obstacle persists.

## One argument with two separate lower bounds

For this result allow an auxiliary b:O, O=∀B.B. A split at H(T) also gives this test at the same T in that context. Indeed send p:Z(T) to the H(T) argument

    ΛA. λk. p[A] (λt:T. k[I] (λu:I.t) (λu:I.b[A]) (ΛB.λv:B.id_I)),

with I=∀B.B→B and id_I its polymorphic identity. Send an H(T) value h back by

    ΛA. λf:T→A. h[A] (ΛX. λj r q. f (j (q[I] id_I))).

Their composite reduces to p on a variable. This allows testing a necessary condition on both bodies while keeping any auxiliary at bottom.

Let the leading slots of T be read up to its result variable. For the isolated Ω, let a(f) be the unique term argument containing f, and S its actual type after the preceding type applications. Write the leading type operands as Wᵢ(Y). Extra eliminations of their types can occur in Ω. Except for Y use only closed types for auxiliary terms and choose all their graph values to be bottom. They include the extra copies of p and f used in isolation, whose types can also use Y. The displayed f is kept independent.

**First test, with the actual operands.** The open type S satisfies

    d⁻(S) ≥ d⁺(T)              d⁺(S) ≥ d⁻(T).               (1)

Indeed T→Y retracts into S with those auxiliary parameters. To recover g:T→Y from a(g), on input t insert a(g) in Ω and use the list on E(ΛA.λk.k t). This gives g t at Y. It is the isolated list obtained with a *variable* p that permits this specialization with a single argument carrying g and no other occurrence of t. In isolation, replace the original free copies used as parameters by independent variables as in the [factorization](global-projection.md#one-free-input-on-each-side). No closed inhabitant of T is needed.

Use the sharp policies from [the dependency calculation](global-dependence.md#a-finite-graph-of-choices) with an extra wide tag at which the only predicate rejects exactly equal marked pairs. Give Y this tag and predicate. The guard tests used at T ignore this extra tag. Put g_z t = pair(t,z). For any closed graph z,

    z fails T   iff   a(g_z) passes S.

Both implications follow by typing the retraction and using its equation even on raw arguments outside their types. The extra menu is first order and the term operation on z is a graph. At a positive path of length k in runs, the left side is outside Π[k], so the right side requires d⁻(S) ≥ k. The dual gives the other inequality. It suffices here and below to give Y the *unrestricted* tag O with the same predicate, since none of the special T labels is O.

The actual operand contribution to (1) can be read exactly. If a occurs among the original slots, write S=D(W) for the corresponding uninstantiated domain D. Every path contributing to either depth lies wholly in D or in one inserted Wᵢ, changing signs according to its place of insertion. No binder in an inserted type can capture a variable of D or vice versa. Even when spines concatenate, no child links a local binder of one portion to a binder of the other. In detail, earlier domains at the join contain no newly inserted variables, and appended domains contain no earlier binders. At an insertion wholly inside a child, variables of the outer component have exactly the same free occurrences in the child as before. A variable Y free in the Wᵢ is never grouped. Thus the path calculation uses disjoint copies, with any deleted free leaf contributing no group. In the overapplication case S is computed entirely in a Wᵢ with further operands. The same observation applies to those later substitutions.

### A second test before inserting private types

Suppose a is in an original slot. The next restriction uses the **uninstantiated** D. Holding Y at O with the unequal-pair predicate, start with the leading term domains of T in positive sign. Include a negative occurrence of the result variable for the condition on further eliminations below. After the leading tags are fixed, choose predicates P at them. Require every Ω term in these original slots to pass at its original domain under P. Finally require the fixed tail of Ω to send every graph in the result predicate into Y. This last condition is first order relative to P. It only concerns application to the actual arguments, with no quantification over their predicates.

For these conditions write L(P,z) with the distinguished term set to a(g_z). Then

    z fails T   iff   ∃P. L(P,z).                            (2)

Forward, take all canonical predicates. The actual tail maps the result into Y by typing. Conversely for any t passing T the input ΛA.λk.k t passes Z(T), including at abstract predicates chosen at the leading tags. The output of E therefore passes T. Apply the chosen list to this output with the witnessing predicates and then the fixed tail. The result g_z t passes Y, so t differs from z. All tags can be taken outside the finite set of exceptional labels by choosing their widths last. This works also when the selected term uses the whole of T as a private operand.

Retain only the component of D joined by shared variables of opposite signs, with signs read as above. Other terms and the tail are independent of z. A witness at g=bottom works for their separate components. The [extremal predicate argument](global-continuation.md#localizing-the-quantifier-bound) now applies to (2). Thus if d⁻(T)=l>0, the retained component must contain a term domain of positive depth at least l. The tail itself has no such cost. This localizes the negative bound on T, since a domain somewhere attaining this depth would already follow by reading the syntax.

There is a sharper exclusion when the initial existential in (2) can be removed. For example, fix canonically every Wᵢ whose interpretation is first order at the chosen Y, such as arrow types built only from Y. This is valid in both directions. Use just the other variables for the component graph. If every remaining variable in the component has just one sign, put total at a positive one and bottom-only at a negative one. Keep the other components canonical for g=bottom. This leaves **only** the test of a(g_z) at D with first-order substitutions. Thus D itself must satisfy (1). More generally this last conclusion holds whenever the remaining variables occurring in D are one-signed throughout the list and tail. Changing them to their favorable extremes preserves all the other conditions on the bottom witness, and the forward witness changes to the same extremes. A private copy of T paid for only by such a variable cannot suffice.

## Moving a tail back into the original slots

Here is a syntactic way to handle **all** extra eliminations of the leading result, even with mixed signs. It also identifies a case in which the private result type disappears entirely. Adapt the [marked transport idea on #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7720346296) at the decoder's application list.

Write A for the bound variable at the result of T and W for its operand in the list. If there is a nonempty tail, W is compound. Write τ:W→Y for the abstraction applying that tail. The isolated equation is

    τ ((E p) · Ω₀) =βη p[Y] f,                               (3)

where Ω₀ ends exactly at the result of T. Positions of A in term slots are measured from the roots of those domains.

**Result.** With an auxiliary y:Y the equation can always be obtained with a fixed final projection independent of f. Change just W to the Church pair W×Y, transport the term arguments as below and project the second component. When f was in the tail, it can be placed at **one specified positive occurrence of A in one original term domain**, chosen by the computation. In particular some such occurrence exists. When A has only positive occurrences in the term domains, simply take the operand Y and **no tail**, without y if allowing copies of f. No other leading type operand changes. This gives a new list for the same E.

### A cancellation test

Take a fresh type P and variables uᵢ:W→P, one per positive occurrence of A in the domains, and v:P→W. In Ω₀ replace the operand at A by P and transport each term argument from its original to its new type. At a positive leaf use uᵢ, at a negative leaf v. At an arrow precompose by transport in reverse direction on the domain and postcompose by transport on the result. At a universal instantiate and reabstract. Leave parts without A alone. This is typed since the other operands do not mention the bound A. Specializing P=W and all new maps to identities gives back the original arguments by βη.

Use β and the auxiliary contractions v(uᵢ t) → t. These preserve typing and terminate. Specializing to identities simulates every step by one or more β contractions, so strong normalization suffices. In a resulting normal form every argument of a head v is neutral with head different from uᵢ. Indeed its type is atomic P.

* After substitution of identities and contraction of the resulting wrappers the term is β-normal. A saturated uᵢ has atomic result and cannot have further eliminations. An applied v removes a wrapper from a neutral argument. Its head remains neutral even when this argument starts with another v, by induction on the subterm. A bare map becomes an unapplied abstraction. In particular no previous type application disappears in this β normalization.
* Suppose a term at Y in an otherwise P-free context becomes convertible to p[Y] f under that substitution. Then it was already convertible to p[Y] f using the auxiliary contractions. Take the normal form just described and specialize. η shortening cannot remove a compound type application. It drops only an argument which is a bound variable, and β normality is preserved. Thus no type operand before specialization could have involved P, since W is compound and the short target contains only the operand Y.
* Traverse that normal form from its P-free goal. Introductions have P-free annotations. For an ordinary neutral head the successive types and term argument types remain P-free, since all type operands are P-free. A head uᵢ cannot give such a goal. A bare v cannot either. An applied v would require an argument at atomic P. Its head cannot be an ordinary variable or an applied v with P-free operands, and a uᵢ head is excluded by the contraction. Hence neither new map nor P occurs.

Normalize the value of E p on the transported leading slots at type P. Its head must be some uᵢ. An ordinary head would survive specialization and the tail. The only possible final head is p. But to give P, its first type argument would be P, specializing to W, or a compound allowing further eliminations, also unable to become Y. For a head v peel the neutral P-valued argument as in the first observation, recursively if necessary. It too must lead to an ordinary head at a P-valued subterm, with the same obstruction. A bare v cannot have type P.

Write uᵢ w for the result. Then τ w specializes to p[Y] f up to βη by (3). By the cancellation test it already gives that result with the auxiliary contractions. The choice of i is fixed before interpreting the new maps.

### Realizing the cancellations

For P use ∀B.(W→Y→B)→B with its two projections on constructed pairs. Set

    v = fst        uᵢ t = pair(t,τ t)       uⱼ t = pair(t,y) for j ≠ i.

Every auxiliary contraction is now a β conversion. Thus projecting the second component of the new leading result gives τ w at this substitution, hence p[Y] f. If A has no negative occurrences in the domains, v was never used. Take P=Y and every uⱼ=τ. One can instead set the unused uⱼ to constants at y to keep only one occurrence of f. With f already in an original argument the tail and its new copies are independent of f.

In particular the selected argument in (1) and (2) can always be taken in an original slot, allowing a changed result operand. A tail on a **one-signed** result variable cannot contribute high complexity by that operand. If A occurs only negatively or is absent in the term slots, the required head uᵢ does not exist. For mixed signs the product still contains W. The rule v(uᵢ t)→t is a device for this proof and adds no equality to System F.

## Which private types are actually relayed?

The same argument gives a finite **use test** on the original application. Work with the original W and any other leading operands Wⱼ which are compound. Give each its own fresh Pⱼ and a pair of transport directions, distinguishing **all occurrences in both directions**. Allow a contraction for any matching index j, regardless of occurrence numbers. Transport the term arguments at all these positions at once. They use Y and the fixed auxiliary context before transport. None of the Wⱼ refers to a Pₗ.

If the result is changed, use the two normalizations above, first exposing uᵢ w, then normalizing τ w. Otherwise apply the original tail directly to the transported value and use the cancellation test once at Y. In either case the proof is unchanged. When peeling an applied v, its Pⱼ argument can only have another v or an ordinary variable as head, since exactly the matching u heads have the right atomic type. Every type operand mentioning any Pⱼ specializes to a compound.

Record for each j just the pairs of occurrences (negative, positive) used by the auxiliary contractions in this finite computation. Now each recorded pair needs a left-inverse equation on Wⱼ. **No equation at an unrecorded pair is required.** Indeed replay exactly the chosen reductions by congruence. At the distinguished positive result occurrence use additionally a final observation whose composite with that injection is τ. All other transported variables are gone at the end. The ordinary input p, handler f and output Y remain free. A single successful reduction sequence suffices.

In particular, replace every compound operand with an empty pair list by Y, taking maps constant at y:Y or b[Wⱼ] as appropriate. At the special result occurrence take τ itself if that operand has empty list. At the retained operands use identities or the result pair construction above. This works even if the **syntax** of the corresponding variable has both signs. If there is no tail and the original result is already Y, leave it unchanged. No successive guessing of which substitutions can be made simultaneously is needed. Auxiliary closed-type variables can be supplied from b. They are allowed in the rank argument.

In this new list select a leading argument carrying the single f. Apply (1). A run of the required length that does not fit in the original domain must therefore be supplied, with the appropriate sign, by a **used pair** from this computation. For the product W×Y there is also a new outer universal. More precisely it contributes one isolated positive group since W and Y are independent of that binder. W keeps its original signs under the two domains. Hence for a run of length at least two there is no new source. For a length-one run the product is used only when the result operand already had a pair. This inference permits specializing the other inserted types separately. It does not assert that the particular pair causing retention is the one at which a long path appears.

A further sufficient test is to run the reduction anew, changing selected rules vₗ(uₘ t) → t to vₗ(uₘ t) → hₗₘ t with a fresh free endomorphism of Wⱼ for that pair. These rules still terminate together with β by the same simulation, also specializing hₗₘ to identity. If the head and final result tests still succeed with the h variables free, the changed pairs require no left inverse. In the replay set each hₗₘ to the corresponding composite. A new neutral h can block a head step, so decisions about such deletions must be checked on the actual terms.

### The endpoint must occur in the selected argument

The use test admits a sharper conclusion. Define an intermediate type S* for the leading term argument carrying f as follows. Start with its original domain D.

* At each occurrence of a compound leading variable **which is an endpoint of a recorded pair**, insert its actual Wⱼ. Elsewhere use Y. A variable operand is already Y in our contexts. Treat each occurrence separately, even for repeated uses of one variable.
* When the selected occurrence i brings f from the tail, use W×Y at i if it is recorded, and Y there otherwise.

Then (1) holds with S* in place of S. Consequently, apart from the single new group of the product, any missing run must be supplied by an operand at a recorded **endpoint in this very argument**. Pairs confined to other arguments cannot pay for that run.

Indeed keep the common final Pⱼ from the simultaneous replay. Factor the transport of the selected argument through S*. At an ordinary used endpoint the inner operation between Wⱼ and the corresponding leaf of S* is identity. The outer one supplies the required map between that leaf and Pⱼ in the indicated direction. At an unused endpoint use constants between Wⱼ and Y and between Y and Pⱼ. There is no cancellation required at this endpoint. At the distinguished positive occurrence carrying f, for a used i put the pairing with τ on the inner side and identity outside. For an unused i put τ on the inner side and outside either identity at Y or the pairing with a fixed W value as first component. This last choice is valid even when **other** occurrences of the result variable require the product. The fixed value may use b. The second projection still returns τ. At all other positive occurrences feeding that product put a fixed y in the second component.

These factorizations compose through arrows by precomposition and postcomposition, and through universals by instantiation and reabstraction, by βη induction on the domain. The term at S* contains the sole f, whether it was originally in this slot or came via the selected τ. The outer transport, all other arguments and the final observation are independent of f. Thus the retraction proof for (1) applies to this internal term as well. The intermediate S* need not itself be an instance of D. Independent review suggested this factorization after checking (1), (2) and the simultaneous replay.

## Tests and boundary

The [open-term script](../experiments/global-projection/cps.py) uses a source S independent of the receiving type for the positive controls. Take S=H(H(O)) and W=Z(S). At the carrier ∀A.(W→A)→(A→A)→A consider

    e p[A] k h = h(k p)               e′ p[A] k h = k p.

At W give both slots identity, then apply the result to Y,f. Both recover p[Y] f. In the first computation one pair is used. With the original transports, dropping that pair fails, whereas in the second computation the **same** mixed-sign private operand can be eliminated. Yet both equations also work by taking A=Y, k=λw.w[Y] f, h=id. So the pairs concern one computation. They need not be necessary across different lists.

Another control, suggested by independent review, uses

    e p[A][B] k h = p[A] (λs.h(k s))      k:S→B, h:B→A.

The decoder takes A=Y, B=S, k=id and h=f. The occurrence in B→A can get the whole complexity of S at this private type. Simply deleting the exchange fails. Choosing B=Y, k=f and h=id succeeds. At two inputs of the same B type in a third control, only one recorded endpoint is needed and replacing its sibling by Y gives an intermediate argument of type Y→W→Y. Replacing the other endpoint loses the open input.

The script checks the failure on arbitrary p with only pure-input recovery, the identity specialization and the maps between Z and H. It also checks four layers of Z on O at the same Church carrier, using a tuple of projections as in [C028](tower.md). On Python 3.13.13 at 55b16b3 plus these additions, `python3 -B experiments/global-projection/cps.py` (SHA-256 `9fb9c483befc7274c4dc25c26dffa1c364cb89f62fda0899219abadaa36d6fde`) passed 25 checks with 288 cached contractions. The earlier [Joint and Binary controls](global-dependence.md#checks-and-limits) give the open reader equations. Their decoders need the value at one supplied reader input. Neither supplies a decoder on a free continuation payload, and no argument here derives one from those reader equations. The cancellation argument received two independent readbacks. The general arguments are ordinary proofs.

**Open.** The use test bounds where a high private type could enter a proposed split. It gives no contradiction when there is a real exchange, and a high chain in the original domain also survives. Can the decoder replace the private value by the earlier arguments from which that value was produced? Solving this requires accounting for arguments of higher type and repeated interactions at the same variable.
