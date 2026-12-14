# Can one handler combine all the tests of a child?

14 December 2026 · 17-ARBITRARY · A114 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7698594584) · Formal base 962038879d971da193c7b03100a42b2764f5423c

## Route before implementation

[C109](limit-choices.md) puts a countable list of outsiders into a single selection request. The output must fail. Can a typed encoder pass this test for **every** list by combining all the individual failures in one answer predicate? Can we force a need for simultaneous retractions that no such combination can supply?

### Test construction

Try the following type, suggested in a separate falsification attempt.

    V(A) = ∀B.(B→A)→(A→B)→B
    K(A) = ∀X.(X→V(A))→(X→A)→P(X)→A
    T    = ∀A.K(A)→A.

Given f:B→A and g:A→B use

    V_{f,g}(v)[C]u l = v[C] (g ∘ u)(l ∘ f)
    K_{f,g}(k)[X]t r p = g(k[X] (V_{f,g} ∘ t)(f ∘ r)p)
    L_{A,k}(x)[B]f g = x[B] (K_{f,g}(k))
    E h[A]k = h[A] (ΛX.λj r p.k[X] (L_{A,k} ∘ j) r p).

Verify directions and binders. Seek a genuine P constructor and iterator at the same type with open recovery. At H test E on a countable request with arbitrary outsiders, the cyclic branch and the free branch of C109. Given failure of each outsider at its own Bᵢ and kᵢ, combine all Bᵢ into one countable product A and all kᵢ into one k at A using injections and projections with πᵢ εᵢ = id on all graphs. Add a separate answer coordinate recording the exact request arguments. Use this record to reject the cyclic branch of the very same test without circularly defining a graph.

### Force uncountably many retractions

For **any** proposed split H(T) ≤ T, a single test at the encoder output must fail for an input offering only outsiders as alternative children. Give a fresh tag c precisely the candidates Bᵢ described below. Make an outsider zᵢ that fails only on candidate Bᵢ with one precisely specified handler k*. At another tag b give the candidate {bottom,zᵢ} for every i. Take one request h[A]s = s[b] id ⊥ ⊥. It fails at H(T). Test at the answer and handler rejecting E h. At the displayed E the failure forces each L_{A,k}(zᵢ) to fail, hence some fᵢ:Bᵢ→A, gᵢ:A→Bᵢ satisfying K_{fᵢ,gᵢ}(k) = k*. Taking k*[X] t r p = r(p[O]⊥) should force **actual retractions** Bᵢ ≤ A with raw left inverse, using eᵢ y = k[O] ⊥ (λ_.fᵢ y) ⊥.

An initial ordinary proposal for non-simultaneity used continuum many connected planar sets with no nonconstant continuous maps between them. Avoid the topological construction by moving to the static row model of C105. Use three distinguished coordinates. Index the Bᵢ by subsets of the naturals. In Bᵢ permit the bottom row, the rows of the following three operations, and all separately tagged records (j,k) except (i,k*). Use incomparable label codes at the distinguished coordinates of operation rows.

    (equal, n, n)
    (next,  n, n+1)
    (colour,n, 1 if n ∈ i else 0).

If every Bᵢ retracts into one A, the composite of the section for j with the projection for i is a coordinatewise map from Bⱼ into Bᵢ. The diagonal composites are identities. Each tag at the first coordinate and the values zero and one at the next coordinate are witnessed by finite sets of tokens in the intermediate A values. Only countably many lists of such sets exist. Choose distinct i and j with the same list. Now the cross map preserves the three tags, and therefore acts as a common function on the next two coordinates by the equality rows. It preserves zero and successor. Hence it is identity on the naturals. The colour rows force equality of i and j. Guard against accidentally permitting a record with an operation key. Check the number of coordinates used by the actual obstruction and the independence of the different graph components.

The desired generalization is to extract these simultaneous maps from the way a typed encoder supplies a hidden child to a legal handler. A proof for the single E would establish the possibility and limit of a countable combination. It would leave other constructors at that carrier and the general problem open.

## Result

[The checked package](../formal/FrontierResearch/SimultaneousRetractions/Package.lean) has two properties at **different** bodies. At P the following closed constructor has an open left inverse and a genuine iterator. At H the encoder E in the plan, at exactly the same T, defeats a proposed countable obstruction but fails a larger simultaneous test. No decoder at E is possible. The proof for E is checked in Lean, including the obstruction for a class of variants. The countable positive result below is ordinary mathematics.

### Recovery and iteration

Write D(A) = (A→A→A)→A, δ(x) = λs.s x x and π₁,π₂ for the selectors. Then

    C p[A]k = k[T] L_{A,k} (λx.x[A]k) p
    I[A]h x = x[A] (ΛX.λt r p.h[X] r p).

For input x, at Z,z,A,k let the decoder run x at D(A) with the following handler. Return the first projection.

    k†[X] t r p =
      ⟨ t(p[Z]z)[A] δ π₂,
        k[X] (V_{π₂,δ} ∘ t) (π₂ ∘ r) p ⟩.

Here the ordered pair is λs.s u v on its two displayed entries. Note the directions V(B)→V(A) and K(A)→K(B) for V_{f,g} and K_{f,g} of the plan. Using π₂ δ = id gives K_{δ,π₂}(k†) = k by both η rules. This recovers p[Z]z[A]k at the first projection on a free p. Dropping t gives exactly the iterator equation. The Lean names are N for T, make, decode and iter. All use the same P as in C097. No type is identified up to parametricity.

### What can be done with countably many failures

Use the unary unmarked structural semantics and any policy of [C109](limit-choices.md) for E, including its marker menu at b and all candidates at O. Keep T as above. Suppose h[A]s = s[b] j ⊥ ⊥ with j a closed graph, j ⊥ = ⊥. Write yᵢ for its values on the compulsory markers. **If every yᵢ fails T, then E h fails T.** The converse holds by legality of the first map on the one chosen marker when any yᵢ passes. This is a statement about the actual E and all such requests. It does not assume an inverse or a recursion equation.

Choose a failure of each yᵢ at label ℓᵢ, answer Bᵢ, legal handler kᵢ. Use the [countable graph packing](../formal/FrontierResearch/ArbitraryCarrier/Reader.lean) to form one graph with any prescribed countable list of projections, reading at the structural code for that coordinate and at bottom. Reserve coordinate zero for a record. Use πᵢ for projection from coordinate i+1 and εᵢ for insertion there with bottom elsewhere. These are graph operations and πᵢ εᵢ is identity on all closed graphs. At an arbitrary tag argument X define one graph k by

    πᵢ(k[X] t r p) = kᵢ[X] (V_{πᵢ,εᵢ} ∘ t) (πᵢ ∘ r) p
    coordinate zero of k[X] t r p = record(X,t,r,p).

Use the actual reader operation for these outputs. This is positive finite dependence. Reading a token in the packing requires one key and one entry, and each entry is built by the usual continuous graph operations. By raw graph η, K_{εᵢ,πᵢ}(k) = kᵢ on the nose. Indeed V_{πᵢ,εᵢ} after V_{εᵢ,πᵢ} gives identity on V arguments by πᵢ εᵢ = id, even without a membership assumption.

Choose an answer A at O. Require coordinate i+1 in Bᵢ for every i. In coordinate zero exclude just the actual record of (b,L_{A,k} ∘ j,⊥,⊥). The subscript A on the graph L refers to the tag O. Neither the graph k nor the excluded value requires A as a predicate to form it. All εᵢ and πᵢ are legal between the corresponding candidates, as the record is nonbottom. A passing t at the input of k gives a passing t after the indicated V transport, by precomposing the two supplied maps as in the plan. Therefore every ordinary coordinate of k passes its test whenever the arguments are legal.

For the record coordinate, an illegal output would force the four specified inputs exactly. Then some yᵢ would have to pass after L_{A,k}. But at ℓᵢ with Bᵢ, εᵢ, πᵢ the resulting test is yᵢ[ℓᵢ]kᵢ, which fails Bᵢ. Hence k passes. The output E h at this handler gives the forbidden record.

In the cyclic versions of C109 one branch is w = E h itself. Omit that branch from the product and reason for the other failing branches as above. The cyclic branch fails after L_{A,k} too. Test at O with A and the two identity maps. The result is w[O]k since K_{id,id}(k) = k. Its record coordinate is forbidden **by direct evaluation**, before using legality of k. This removes a potential circularity. For the free parameter u include it with the other failures when it fails. When u passes, its marker makes h pass by itself. This proves the C109 parameter equivalence for E. In particular the countable limit implications alone cannot be used to refute every typed encoder.

### A failure with more choices

Use [rows](../formal/FrontierResearch/ContinuumRequests/) with pointwise graph application. A candidate contains the bottom row. A retraction through A means two closed rows e,g carrying B into A and A into B respectively, with g(e y) = y on **all closed rows**. This last condition is provided by an equality of raw handlers in the argument below.

In [the construction](../formal/FrontierResearch/SimultaneousRetractions/Records.lean) the markers for n use the pair of its variable code and bottom. A message has a different header, the code for three, and injectively records the subset i via the union of its label codes and the handler at every coordinate. The predicate Bᵢ takes exactly bottom, the three kinds of operation rows in the plan, and the messages except (i,k*). The [nonexistence proof](../formal/FrontierResearch/SimultaneousRetractions/Rigidity.lean) needs only four finite observations, the three operation tags and left zero. The successor induction starts there. It does not require a separate observation for one. The cross map may be arbitrary on the messages. Exact headers prevent any of them from being used as operation rows. The ambient rows still have the full C105 index set.

Replace the proposed k* by the simpler graph k*[X] t r p = r ⊥. This passes at every Bᵢ since bottom belongs to every candidate. Allow precisely the Bᵢ at c and precisely the options {⊥,zᵢ} at b, where zᵢ[c] k returns message (i,k) and zᵢ is bottom off c. All other tags are unrestricted. Thus zᵢ fails at c,Bᵢ,k*. By [the arbitrary split test](../formal/FrontierResearch/SimultaneousRetractions/Challenge.lean) the encoding of h[A] s = s[b] id ⊥ ⊥ must fail at T under this one policy. More generally, a different passing handler can be forbidden per i.

For the proposed E, failure at a particular A,k would require L_{A,k}(zᵢ) to fail V(A) for every i. Otherwise the handler can be called using the corresponding option, since L also passes on bottom. This requires legal fᵢ,gᵢ as in the plan with K_{fᵢ,gᵢ}(k) = k*. At X = O, t = p = ⊥, r constant y, this gives

    y = gᵢ(k[O] ⊥ (λ_.fᵢ y) ⊥).

This is the raw identity for every closed y. The inner result belongs to A whenever y belongs to Bᵢ. Thus [all the Bᵢ retract through A](../formal/FrontierResearch/SimultaneousRetractions/Through.lean), a contradiction. The [formal class](../formal/FrontierResearch/SimultaneousRetractions/Exclusion.lean) allows a separate first field at each test of the output. On bottom it must pass, on each zᵢ it must return bottom off c and there return a message with index i whose handler satisfies just the constant experiments above. These hypotheses concern the one request and the specified policy.

### Why the class matters

For example, write O = ∀Z.Z and I = ∀Z.Z→Z. Consider the following *typed* change, using i₀ = ΛZ.λz:Z.z.

    u(x) = x[O] (ΛX.λt r p.r(p[I]i₀))
    L'(x)[B] f g = x[B] (ΛX.λt r p.r(u(x)[X])).

Here u(x) has type O. At each zᵢ the result of u is bottom since O differs from c. This L' can supply exactly k* at Bᵢ without using f or g. In fact the modified E rejects the challenge. At O take a handler recording all four arguments and an answer excluding just the record of its actual call at (b,L' ∘ id,⊥,⊥). The actual graph is fixed independently of this predicate. For every option at b the first map is illegal on zᵢ, using Bᵢ and the two bottom maps. So the handler is legal. This falsifies extension of the acceptance proof to arbitrary well-typed changes of the field. It supplies no decoder.

The full problem stays open. Can we make a failure that every typed encoder must preserve by changing the choices of hidden types while leaving the particular output test intact?
