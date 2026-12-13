# Quantified inputs in the four-copy reader argument

13 December 2026 · [issue 54](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/54) · base 31c250578c5f271b3bb72a57b706186da2488bde. Ordinary proof with a [Lean check of the transfer lemmas](../formal/FrontierResearch/UnsafeGuard/Quantified.lean). The [simple-type argument](unsafe-guard.md#arbitrary-simple-inputs-over-b---four-copies-remove-the-singleton) is unchanged.

## Result

Both ∀X.X→B and (∀X.X→B)→B are allowed as inputs, separately or together. More generally take any finite list S₁,…,Sₙ, possibly empty, from the following grammar.

    S      ::= B | S→S | ∀Y.Y→…→Y→S
    J(Z)     = ∀A.A→∀B.S₁→…→Sₙ→Z→B
    K(X,D)   = ∀Z.(Z→Z)→Z→J(Z)→X→D→Z
    N        = ∀X.X→∀D.(D→D)→K(X,D)→D.

At each family ∀Y.Y→…→Y→S choose any finite number m ≥ 0 of direct Y inputs. Y is fresh for the remaining S. These are curried arrows. All m inputs share **one** choice of tag and predicate. The grammar allows arbitrary arrow order and nested families on either side of arrows. For example it includes (∀Y.Y→Y→∀W.W→B)→(B→B).

For every closed typed c : F(N)→N the diagonal of c applied to bottom passes the large interpretation of N below. Thus **no closed typed pair satisfies the full open Mendler law at this N** for any source body F of [C031](../research/claims/C031.md). As in the [source comparison](../sources/diagonal.md), the test requires

    r : ∀D.(∀X.(X→N)→(X→D)→F(X)→D)→N→D
    r[D] g (c p) =βη g[N] id_N (r[D] g) p

on open D,g,p in explicit System F. The proof uses raw term and type βη conversion. Type applications in c and r are unrestricted. The reader grammar is a condition on the carrier only. For the constructor membership claim alone any closed constructor input type suffices.

## The two new tests

Use four positions arranged in a square. Values are closed token sets in the [filter model](../formal/FrontierResearch/Model.lean). Application acts separately in each position. Write 0 for bottom, H for the greatest value and δx for the constant tuple. Let C = {0,e₀,e₁}, where e₀ and e₁ are two distinct closed type codes. In C only eⱼ shows its [key](../formal/FrontierResearch/Diagonal/Code.lean) aⱼ. Within C⁴ write Δ for the constant tuples, Rows for tuples equal along each row, and Cols for tuples equal along each column. Rows ∩ Cols = Δ.

As in [Rows.Relation](../formal/FrontierResearch/Rows/Relation.lean), an arrow tests every passing closed input tuple. A universal tests every common closed type tag and every predicate allowed there, applying the same tag code in all positions. Predicates contain δ0. Use the following policies, where w is the raw denotation of c applied to 0 and the vᵢ are fixed semantic probes defined below.

| Tag | Large policy |
| --- | --- |
| Three private tags i₀,i₁,i₂ | Δ, Rows, Cols |
| A fourth private tag T | Δ only |
| N | Every predicate containing δw or some δvᵢ |
| All other tags | All predicates |

Small policy i deletes only Δ at i. There are two obligations for the reader inputs.

1. **Unchanged B predicate Q.** The large and small interpretations of S must agree even for an arbitrary Q unrelated to coordinate equality.
2. **Missing B test.** A tuple passing S under the large policy at Δ must pass S under the small policy at both Rows and Cols.

For ∀Y.Y→B, a missing inner test at tag i is redundant. Any Y input in Δ already belongs to Rows. Also a reply in Δ passes both enlarged B tests. The second example (∀Y.Y→B)→B needs more. Its domain is larger when B is enlarged. The following argument handles this reversal at every order.

## Unchanged B

At fixed Q the two interpretations agree by structural induction. The claim at B is immediate and equality of both subinterpretations gives equality at an arrow. At a family the induction hypothesis gives equality for S, which is independent of the predicate chosen for Y. Every small test is a large test. For the one deleted large test, keep the tag i and use Rows instead of Δ. This admits the entire original list of Y arguments together. Neither the semantic arguments nor the result test changes. This also works at m = 0. This proof is [sameBase](../formal/FrontierResearch/UnsafeGuard/Quantified.lean), using mutual containment in the sense that every available predicate is included in some available predicate on the other side.

## The missing B test

### Which pairs of Y inputs can occur?

Fix two **distinct** positions p,q. At any tag t, the following relation Rₜ describes the possible pairs at these positions in either policy.

| Tag t | Rₜ | One predicate that realizes all these pairs for p,q |
| --- | --- | --- |
| Ordinary, including N | Any pair of closed values | The total predicate, allowed even by the guard at N |
| T | Equal values in C | Δ |
| Any spare i | Any pair in C | Rows if the positions have different rows, otherwise Cols |

Every allowed tuple projects into Rₜ. Conversely, at a spare tag the chosen partition puts p and q in different blocks. Fill each block constantly with the desired value. This realizes the pair. At T use a constant tuple, and at ordinary tags fill unused positions arbitrarily. Crucially the predicate can be chosen **before** the m pairs are given. Repeating the construction for each pair supplies m tuples under that single predicate. Merely knowing that each pair has some witness would not in general suffice.

### The pair characterization

On closed values define a relation ≈ for each S.

- At B use equality in C.
- At U→V, f ≈ g if f x ≈ g y at V for every x ≈ y at U.
- At ∀Y.Y→…→Y→S, require for every tag t and m pairs xⱼ Rₜ yⱼ that f[t] x₁ … xₘ ≈ g[t] y₁ … yₘ at S.

These relations are symmetric and transitive, with no assumption that every semantic value is related to itself. Each Rₜ has these two properties. The arrow construction preserves them. For transitivity use x ≈ y to infer y ≈ y, then compare f x with g y and g y with h y. For a family iterate that construction m times at each t, then take all tag tests together.

For B assigned Δ, Rows or Cols, a tuple passes S exactly when its entries are related at every pair of distinct positions in the same block. Use one block for Δ. All blocks have at least two positions, so at B the test enforces membership in C at every position. The characterization is independent of the choice between large and small policies.

**Proof by induction.** At B this is the definition. At U→V take any two distinct linked positions p,q and any x ≈ y at U. Put x at p and y everywhere else. All entries are related within blocks by symmetry and transitivity. Thus the input tuple passes by induction. Applying a passing function tuple and inspecting p,q gives the required relation on the functions. Conversely, given related functions within blocks, each passing input tuple gives related outputs within blocks, hence a passing tuple by induction.

At a family, to compare the functions at p,q, take an arbitrary t and m pairs as in the definition. Use the table to select a single allowed predicate and fill the m inputs. The tuple test and induction on the body give the desired comparison. In the other direction, take any legal predicate at t and m passing inputs. In each linked pair of positions the inputs project to Rₜ, so the comparison gives related outputs. Induction gives membership at S. This proof works also for no direct inputs.

Full agreement implies agreement along each row and each column. Thus a large Δ input passes both smaller-policy tests. Conversely row and column agreement imply full agreement by transitivity along a path of length at most two. The exclusion needs only the forward direction.

For (∀Y.Y→B)→B in particular, take a Rows input of type ∀Y.Y→B and fix two positions in one row. Their functions are related by the family case. Repeating the second function at the other two positions yields a large Δ input with the desired two positions unchanged. Hence the two output values agree in C. Do this for each row and then each column with its own test. No single completion of the whole enlarged input is required.

## From reader transfer to the open law

These steps specify why the two lemmas suffice. They use the original structural tag evaluation and the [four-copy typing argument](unsafe-guard.md#three-copy-interpretation-and-site-check), with four entries instead of three.

1. Choose i₀,i₁,i₂,T from [Supply](../formal/FrontierResearch/Probes/Supply.lean), all distinct and wider than N, the free result tag R = other N, and all type arguments in the fixed programs. Each S has B free. Each new universal keeps that free B and its direct Y leaves are open when detached. No new proper subtree is closed on its own. The two quantified parts of J still use Z, K uses X,D and the D suffix uses X. Neither N nor any private tag has a detached closed proper subtree. If a nonvariable instance fills to such a type, any used free variable would insert a detached closed proper subtree even under binders. Thus it must be literal. Width excludes private literals. Variables have their assigned candidates. All other tags except N are free. This leaves just the actual interpretation of literal N to admit. The [typing induction](../formal/FrontierResearch/Diagonal/Typing.lean) is pointwise at terms with the same tag and predicate choices in all positions. At instantiation it uses the actual type interpretation and capture-avoiding substitution.
2. At t,x,s,h,k the local probe vᵢ returns H if t shows key(i) and k[T] 0 0 0 eⱼ 0 shows aⱼ for both j = 0,1. It returns 0 otherwise. These finite positive tests give a closed semantic function by [finAp and closedAbs](../formal/FrontierResearch/Tags/Meaning.lean). In small policy i only tag i for X can fire. The X predicate there is Rows or Cols. At T the four functions y ↦ k[T] 0 0 0 y 0 send that predicate into Δ because every other supplied argument is bottom, including the new reader. They agree on C by testing constant inputs. Firing at any one coordinate forces both colors fixed everywhere. Giving one block e₀ and the other e₁ contradicts the required constant output. Thus δvᵢ passes N. This admits literal N independently of w and types c in the small policy. Supplying δ0 gives δw there.
3. At fixed Z, test a small reader with any large inputs. For the missing A choice use Rows instead of Δ. A occurs nowhere else. If the B test is unchanged, the first lemma admits all Sⱼ inputs. If B is the missing Δ, the second lemma admits the entire list at Rows and again at Cols. The identical reply belongs to their intersection Δ. This proves small-to-large reader transfer, including when A and B use the same tag. At fixed X,D predicates a large K input therefore passes in the small policy, since every small Z choice is large and its reader passes there. For any large spine test of N choose i different from both main tags X,D. The same test passes in the small policy, giving the result in the unchanged D predicate. Thus δw passes the large interpretation of N, admitting literal N for r.
4. At X tag i with Δ and D tag R with {δ0}, give x,h bottom and k the diagonal handler returning its X argument at T and 0 elsewhere. It passes and makes vᵢ fire. On these inputs every large N member returns δ0. At result tag R choose the predicate requiring accessibility in the first position. As in the [step argument](unsafe-guard.md#separation-without-communication-between-coordinates), test the hidden tag for N and observe ground on j vᵢ at its displayed inputs for all three i. Return grow(u w) on success and 0 otherwise, ignoring the layer. Success in position one excludes all δvᵢ from the hidden predicate since j maps it into N. The guard then supplies δw and u w is accessible there. Silence is accessible too. Identity fires. At p = 0 the [raw equation](../formal/FrontierResearch/Joins/Criterion.lean) now gives an accessible first entry equal to its own growth, contradicting [noFix](../formal/FrontierResearch/Diagonal/Test.lean).

## A boundary with a functional Y argument

The unchanged-B lemma can fail when Y is used inside a function argument. Fix B at the common tag T with Δ. Write U = ∀Y.(Y→B)→B. Consider U→B as a proposed extra reader input. The following are semantic witnesses, not terms claimed to be definable.

Let d[t] h return H if t shows key(i) and h eⱼ shows aⱼ for both j, and 0 otherwise. Under small policy i, δd passes U. At tag i a passing h sends Rows or Cols into Δ. The mixed-color argument in step 2 rules out firing in even one position. At all other tags d is silent. In the large policy, Y at i can use Δ and the diagonal of identity is a passing map. Then δd returns δH, outside Δ.

For failure in the actual input direction, let f(k) return H if k[i] id shows ground, and 0 otherwise. Then δf passes U→B in the large policy because every passing k must yield a member of Δ on this test. No value in C shows ground. In the small policy the passing δd makes δf return δH. Thus even for an unchanged B test this larger grammar would break the input inclusion. This does not exclude a different policy.

## Verification

The standalone [Quantified.lean](../formal/FrontierResearch/UnsafeGuard/Quantified.lean) uses arbitrary total application, base predicate C and tag codes. Take the values to be the subtype of closed filter values, with application total by closedAp. The tag type consists of well-scoped closed types. The constructor Shape.family m body binds m direct inputs sharing a single test before the body. Projects and projects check the uniform pair witnesses. Theorems sameBase and missingBase cover the two reader-input obligations. The latter proves the needed forward implication. The full carrier application and the boundary are ordinary proofs pending independent review.

From the formal directory with Lean 4.33.1 run `lean -j1 FrontierResearch/UnsafeGuard/Quantified.lean`. Both theorem axiom readbacks gave propext and Quot.sound. No changes to shared imports or the axiom inventory.
