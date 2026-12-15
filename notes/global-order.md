# Which cycles can a type order exclude?

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7735037589) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/28a19c67598989957b48ad79bc103e62b9e7dbd0)

**Informal result.** Even after closing all the steps of the
[simultaneous test](global-families.md#the-test) under all type contexts,
a path cannot return through a negative occurrence. The order contains
a cofinal strictly increasing chain of type ω^ω. Two candidate rankings
fail on open retractions. The case needed for [TLCA-17](../research/problem.md)
is positive and remains open.

## The order

Use finite explicit System F types over countably many parameters and
open βη. Write O = ∀X.X, I = ∀X.X→X, G(A) = ∃Z.Z→A. Throughout, a list
of existentially hidden types and fields abbreviates **one** eliminator
∀Y.(∀Z₁…Zₙ.B₁→…→Bₘ→Y)→Y with fresh Y. Use the two steps

* S ≤ T if e:S→T and d:T→S satisfy d(e x)=x for free x:S.
* S ↝ ∃P.H(P) if at some private type Q we have operations hᵢ:H(Q),
  inputs iⱼ:S→Q and r:∀P.H(P)→…→H(P)→P→…→P→S with
  r[Q] h₁ … hₙ (i₁ x) … (iₘ x)=x. Both lists are finite and nonempty.
  P is fresh for S, Q and the assumptions.

All terms may use extra assumptions independent of x. Replace each
extra term of type D by b[D] for a fresh b:O. Let ≼ be the least
preorder containing both steps, closed under **both** arrow arguments
and universal quantification (including binding a free parameter).
The [cycle criterion](global-families.md) uses a cycle of the original
steps containing ↝. We use the larger order only to **exclude** cycles.

## No negative return

If a type expression F has even one negative occurrence of its hole,
then F(A) ≼ A is impossible for every A. Substitution avoids capture.
Other occurrences can have either sign. Equivalently, draw a signed
edge A to B whenever F(A) ≼ B, using the sign of a selected hole.
There is no cycle with an odd number of negative edges. Indeed compose
the contexts by closure, renaming bound variables fresh throughout.
Signs multiply since they count arrow domains modulo two.

First turn ≼ into ordinary open retractions. Use the same closed index C
and [translation](global-families.md#compile-a-cycle) throughout. Put

    X* = X       (A→D)* = (C→A*)→D*       (∀X.A)* = ∀X.X→G(C→X)→A*
    Â = C→A*.

Keep type parameters free. Substitute λ_:C.δ_O for the translation of
the source assumption b. **Separately** allow a fresh raw b₀:O in the
target context. Throughout the translated equation simultaneously
substitute p_X=b₀[X] and m_X=L(C→X) for every free parameter X.
Here L(D):G(D) packages O and λo:O.o[D]. At bound types retain the
fresh point and marker variables. Thus at any private Q over the
parameters, including Q atomic, `M_Q=L(C→Q*)` and both programs use
the same δ_Q.

* For ≤, send u:Ŝ to λc.eᶜ u and v:T̂ to λc.dᶜ v. Translating d(e x)=x
  gives dᶜ (λa.eᵃ x)=x c at **arbitrary** x:Ŝ, so η gives the split.
* For ↝ the proof of [equation (2)](global-families.md#compile-a-cycle)
  now gives `G(S*) ≤ (∃P.H(P))*`. The only use of closed Q in the
  calculation was its marker, handled above. We have `S* ≤ G(S*)` by
  packaging at I with constant field and reading `j:Z→S*` by j (b₀[Z]).
  Compose and lift through C→.

Replace Â by the isomorphic type B(A) defined by

    B(X)=C→X   B(A→D)=B(A)→B(D)   B(∀X.A)=∀X.X→G(C→X)→B(A).

For arrows, swap the C and Â inputs. For ∀ move C past the binder
and its two inputs. The inverse swaps back, with both equations by
βη on free terms. Apply induction to the subtypes. Ordinary splits
lift through arrows by using the reverse map at the domain, and
through ∀ by abstracting the parameter since b₀:O is independent of it.
Hence S ≼ T implies B(S) ≤ B(T). The chosen occurrence gives a path of
the same sign to W=B(A) inside B(F(A)).

Here is a direct obstruction to any split V ≤ W with a negative path
from V to W. Choose fresh R and free s:∀Z.R→Z, t:∀Z.Z→R. Along any
path build p:L→V, n:V→J→R, with (L,J)=(W,W→R) for positive paths
and (W→R,W) for negative ones. Then n(p x) k or respectively n(p k) x
reduces to k x surrounded by one t[D](s[D] · ) per domain crossing.

* At W take p=id and n x k=k x.
* At an arrow result ignore the extra input in p and supply b at
  its type in n. At ∀Z abstract Z in p and use the child reader at
  Z=I on the input instantiated at I. Z is fresh for W,R.
* At the domain of V=D→E use the child pair p₀,n₀ with swapped roles.
  Put p u z=s[E](n₀ z u) and n g v=t[E](g (p₀ v)).

Now take a negative path, so J=W. For c:V→W and d:W→V with d(c z)=z,
set K w=n (d w) w and q=c(p K).
Then K q = n(p K) q = chain(K q). A negative path crosses at least
one domain. All wrappers have free heads. At atomic R the normal form
on the right contains the normal form of K q as a strict subterm,
impossible by normalization and confluence. No property of closed
values or semantic function spaces enters this argument.

## How large an order is forced?

The [bounded chain](global-families.md#a-failed-way-to-rule-out-cycles)
rules out natural number ranks. Here is a tower of **strict** limits.
Enumerate all finite types D₀,D₁,… over the parameters. For a finite
template F and fixed D, let L(F,D)(X) have hidden P and six fields

    p:P    i:X→P    d:P→X    h:F(P)→P    g:P→F(P)    a:D.

Put F₀(X)=G(X→X) and Fₖ₊₁(X)=L(Fₖ,Dₖ)(X). Dₖ is constant in the hole.
Each X ≤ Fₖ(X). For k=0 use X ≤ X→X by constant and evaluation
at b[X], then insert G. At higher levels use P=X, p=x, i=d=id
and b at the other fields. Read d p. Also Dₖ ≤ Fₖ₊₁(O) by reading a.

For every n≥0 we have Fⁿ(X) ≤ L(F,D)(X) if X ≤ F(X).
Indeed any finite F transports a **pair** of maps i,d in opposite
directions to a pair F⁺(i,d), F⁻(i,d). Use i at positive occurrences,
d at negative ones for the forward map and swap them for the reverse.
This preserves identities and composition of pairs by induction using η,
with reverse components composed in reverse order. In particular,
transporting a split gives a split, even for mixed F.

Write Aⱼ=Fʲ(X), choose c₀:X→F(X), d₀ back with d₀ c₀=id,
and obtain cⱼ₊₁,dⱼ₊₁ by transporting the preceding pair.
Encode x:Aₙ at P=Aₙ with p=x, i=cₙ₋₁…c₀, d=d₀…dₙ₋₁,
h=dₙ, g=cₙ and a=b[D]. Empty composites are identities.
In the handler start with u₀=i,v₀=d and use

    uⱼ₊₁ = h ∘ F⁺(uⱼ,vⱼ)       vⱼ₊₁ = F⁻(uⱼ,vⱼ) ∘ g.

Return vₙ p. At actual fields uⱼ=cₙ₋₁…cⱼ, vⱼ=dⱼ…dₙ₋₁
for j≤n. Transport increments every index and the adjacent dₙ cₙ
cancels on each side. Thus both maps become identities at n.
This checks recovery of free x. It gives no identity on free packages.

Represent α<ω^ω by its finite nonincreasing list of exponents in
a sum of powers of ω, including repetitions. From O apply Fₖ for
each letter k in order, obtaining Wα. For α<β we have

    Wα ≤ (Wα→Wα) ↝ F₀(Wα) ≤ Wβ,      and      (Wα→Wα) ≤ Wβ.

Indeed S ↝ G(S) with Q=S and both maps identity, and S ≤ G(S).
After the common prefix let k be the next letter of β. For k=0
the first list has ended so appending 0 gives a prefix of β. Otherwise all remaining letters of α,
even with a final 0 appended, are < k. Replace each by k−1 using
the bound at n=1 successively and preservation of splits. The whole
finite iterate is bounded by one Fₖ. Remaining letters of β only
increase the type. A return Wβ ≼ Wα would force (Wα→Wα) ≼ Wα,
excluded above. The chain is cofinal by the Dₖ fields.

Consequently any ordinal rank monotone on ≤ and strict on ↝ needs
at least this order type. No existence of such a rank is assumed.
The extra arrow in F₀ matters. In G(A) itself the occurrence of A
crosses **two** domains. We cannot use the negative return argument
to exclude G(A) ≤ A.

## Falsification before choosing a rank

Try a lexicographic rank using the [groups of binders](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/99c982be825bfd85910a06ad70e61b8badb5d85b/notes/global-dependence.md#a-finite-graph-of-choices).
Read arrows through their results and universals through their bodies.
The domains are children. Group local binders by co-occurrence free
in a child, transitively. Draw an edge from an ancestor group to
a group here when a child mentions variables of both. Give each group
the maximum number of groups on a directed path starting there.
Along any descent into children, record that height whenever entering
a child mentioning a local group. Sort in decreasing order and take the
lexicographic maximum over descents. Also try repeating each entry
once per binder in that group. Both variants fail.

For n≥1, m≥0 use the following types with N the Church naturals.

    S(n,m) = ∃P W₁…Wₙ. P→G(P), P→Gᵐ(O), (P→Wᵢ)ᵢ
    T      = ∃P Q. P→G(P), P→Q, N→(∃W.P→W), Q→O, Q→G(Q).

In fact S(n,m) ≤ T. Forward the free source at the requested answer
type. Keep P, take Q=Gᵐ(O) and keep the first two fields. Store the
last n fields with their individual hidden types in the table at
numerals 0 through n−1. A numeral iterates cyclic successor on the
n Church projections from the first projection, then selects a cell.
Use the [bounded chain](global-families.md#a-failed-way-to-rule-out-cycles)
for the last two fields a,g. At abstract Q set r₀=a, rⱼ₊₁=G(rⱼ) ∘ g,
so rₘ:Q→Gᵐ(O) specializes to identity. Postcompose the second field
with rₘ, open each table cell at the same answer type and forward
the recovered types and maps in order. The source handler reduces
to the original by η, hence so does the free source.

Already for (2,2) the first ranks are (2,1,1,1,1,1) and (2,1,1,1).
Counting binders repeats the initial 2 three times versus twice.
One fixed T accepts unboundedly many names joined to P and unbounded
nesting in another field. This refutes the two proposed rankings only.

## Checks and next question

* Run `python3.12 -B experiments/global-feedback/order.py` (3.12.5,
  deterministic). The [probe](../experiments/global-feedback/order.py)
  checks types and open equations for (2,2), (4,4), (7,8). Rotating
  cell addresses breaks each equation. It also checks both maps at
  the first two limits (X=I, D=O, n=0…3 and 0…2), arrow exchange,
  three universal exchanges and 350 positive and 343 negative paths
  through size seven over X, counting every variable, arrow and ∀.
  At Q=S=X free, the operation returns its last input among one to
  three. The test checks recovery of free G(X) and X, using a separate
  raw b₀ for the latter. Rotation fails for two and three inputs.
* Can C move past a binder with a marker depending on the bound type?
  In `formal/`, `lake env lean --stdin` (4.33.1) checked both typings
  and both open composites in Has and Conv for C a parameter and
  body X, marker G(C→X). These tests do not certify the inductions.

Can a return G(A) ≤ A force a negative return at **another** type
by choosing private representations? A mere path through G preserves
the sign and cannot do so.
