# Review of shared arguments and the two-label test

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7711124737) · [Proof outline](../notes/child-requests.md) · [Checks](../results/child-requests/checks.md)

The [original question](https://tlca.di.unito.it/opltlca/problem17.pdf)
asks for Mendler's recursive types. Compare the
[rule](../sources/mendler.md) and [project formulation](../research/problem.md).
The occurrence of T in H(T) crosses two arrow domains.
[Required](../formal/FrontierResearch/ChildRequests/Result.lean)
starts with the C100 constructor and recursor at a closed finite
carrier and the equation at independent open variables. It calls
[Full.split](../formal/FrontierResearch/CarrierAmplification/Full.lean)
with these same hypotheses. No converse from iteration, graph equality
or a single body is used.

## Bound and counterexample

Two independent read-only readers checked the argument and limits.
The first checked [Uses](../formal/FrontierResearch/ChildRequests/Syntax.lean)
and the one-way redistribution through the Church example. Term
abstraction increments the marked index. Type abstraction keeps it
fixed. The term parameter is lifted across two term binders. The
continuation and parameters use the same bound recursively. Type
parameters carry labels only. Raw conversion uses soundness even
for intermediate expressions without a typing derivation. The call
to `norm` supplies a conversion certificate. There is no assumption
that it produces a complete normal form.

A sum of homogeneous bags splits into homogeneous parts. The
argument uses k > n. At n = 0, a read with positive k and no ports
is impossible. Taking k = n+2 avoids reliance on the meaning of
redistribution below two. A marked use costs one fixed singleton
even under binders. The proof of [replace](../formal/FrontierResearch/ChildRequests/Table.lean)
uses closure of e and counts exactly one occurrence at this cost.
The implication only goes from the first input to the second. The
exclusion needs a trace from the first at the output being compared.
We clarified this in [Input](../formal/FrontierResearch/ChildRequests/Input.lean)
and used that direct argument in noSplit. No upper bound on the
number of values supplied by an arbitrary typed program follows.

The second reader checked [Package](../formal/FrontierResearch/ChildRequests/Package.lean)
through [Recovery](../formal/FrontierResearch/ChildRequests/Recovery.lean).
The record determines its entire input multiset by slot projection.
The encoder can choose an output with no map requests. For a trace
we instead take precisely the map requests from the action on H.
The same trace need not work at both distributions. In fact
exclusivity forbids a common output when the inputs differ.
The theorem `both` uses zero, one and two copies of a selected
label. The more general `answer` covers arbitrary finite type
demands on children that ignore their handler.

## Independent check on recovery

The first reader also checked [Two](../formal/FrontierResearch/ChildRequests/Two.lean),
[Menu](../formal/FrontierResearch/ChildRequests/Menu.lean) and
[Test](../formal/FrontierResearch/ChildRequests/Test.lean) against
[C117](../research/claims/C117.md). Empty labels admit every predicate.
The two singleton tests are allowed when i and j differ. Membership
of projected values at M follows because the projection has no result
at the required combined labels. Charging one map use is important.
Ignoring that argument cannot explain a nonempty demand. Reading a
child through H works for every policy by two weakenings under the
binders and by the empty label rule. All outputs from the marked
input pass, regardless of their map requests or answer token.

The first version used the equivalence for a trace of a split.
The final proof directly transfers typing through the decoder
row and every auxiliary request at zero input. Thus even **one**
trace is impossible for the specified encoder, input and any typed
closed decoder. [The audit](../results/child-requests/Audit.lean)
pairs that failure with encoder exclusivity at this very input.
Iteration plays no role in this last argument. Other encoders at N,
programs outside the syntax bound and the unrestricted question
remain open here.
