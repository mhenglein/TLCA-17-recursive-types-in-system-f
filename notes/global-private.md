# One carrier for all simple payloads, defeated by one type name

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7728294250) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/95fc2c816ba091e9c7966b17246332846aa2cb9b)

Write U ≤ V for typed maps whose composite is the identity on a
free u:U under [open βη](../research/problem.md). Unless parameters
are stated, the types and maps are closed. Put

    G(U) = ∀A.(∀Z.(Z→U)→A)→A        L = ∀A.(∀Z.A)→A
    B = ∀R.R→R→R                     I = ∀R.R→R.

**Informal result.** One fixed T admits G(U) ≤ T for **every** finite
arrow tree U over B. Yet no such U containing an arrow retracts into
any proper type subtree of T with its parameters open. This disproves
the direct generalization of [one-index cancellation](global-variable.md).
Thus testing all these orders of functions is insufficient for the
self-split.

The test G(L) fails for T and a whole class with arbitrarily many
private types. This separates private type instantiation from the
ability to return a new type name under a second package. Every
hypothetical solution G(D) ≤ D must pass G(L) ≤ D.

## Break descent first

For U = B→B the small example is

    ∀A.(∀Z C.(Z→C→C)→(Z→B→C)→(Z→C→B)→A)→A.

Encode by opening the incoming package at A. Pass its Z, choose C=B,
send its j unchanged and give the two identity conversions. Decode
by passing Z and λz b.r z (j z (i z b)) for the three fields j,i,r.
At the composite this gives j by η, hence a free package is returned.
The private C is fixed by the encoder. In a uniform subtree retraction
a free C must still work at I.

## Fix the public type once

Use these four operations, with a separate leading Z input for each.

    in : B→C     out : C→B     app : C→C→C     abs : (C→C)→C
    T = ∀A.(∀Z C.(Z→C)→(Z→B→C)→(Z→C→B)→
                 (Z→C→C→C)→(Z→(C→C)→C)→A)→A.

Set E₀=B and Eᵢ₊₁=Eᵢ→Eᵢ. For fixed n choose C the Church tuple of
E₀,…,Eₙ. Write πᵢ for projection, putᵢ for insertion with all other
slots defaulted. Use true at zero and identity at higher levels.
Define in = put₀, out = π₀. Build two new tuples by these slots for
0 ≤ i < n, defaulting the remaining slot in each case.

    slot i   of app f a = (πᵢ₊₁ f) (πᵢ a)
    slot i+1 of abs h   = λx:Eᵢ.πᵢ(h (putᵢ x)).

With C and the operations abstract, define Pᵢ:Eᵢ→C and Qᵢ:C→Eᵢ.

    P₀ = in                      Q₀ = out
    Pᵢ₊₁ f = abs (λa.Pᵢ (f (Qᵢ a)))
    Qᵢ₊₁ a = λx:Eᵢ.Qᵢ (app a (Pᵢ x)).

With the actual operations, πᵢ(Pᵢ x)=x and Qᵢ a=πᵢ a on free x,a.
At i+1 the first left side reduces to λy.f (πᵢ(putᵢ y)), the second
to λx.(πᵢ₊₁ a) (πᵢ(Pᵢ x)). Both use η only at function types. We
never identify a free Church tuple with a tuple of its projections.

Take w:G(Eₙ). The encoder at A,k calls w[A], sending Z,j on to k
with this private C, the field λz.putₙ(j z), and the four operations
constant in z. The decoder at Y,s opens its input at Y. On receiving
Z,C,g and the four fields, it returns s[Z] (λz.Qₙ(g z)), computing
Qₙ with those fields applied to z. The composite is

    ΛY.λs.w[Y] (ΛZ.λj.s[Z] (λz.Qₙ(putₙ(j z)))) = w.

This works even for n=0. The programs and the private C can grow
with n. T stays fixed.

An arrow tree of height ≤ n over B retracts into Eₙ. At a leaf pad
to the next level by a constant function, reading it at the default.
For an arrow use the two child splits at n−1, precomposing with
the input projection and postcomposing with the output embedding.
Reverse both choices going back. Lift a map f through G by sending
Z,j to Z,f ∘ j. This preserves identity and composition by open βη.
Hence G(U) ≤ T for all the stated U.

## Why every proper subtree fails

Specialize the free type variables of a proper subtree to I and any
ambient points to polymorphic identity. Count classes under a logical
relation. Counting normal forms fails since I→I admits arbitrarily
long iterates of its input operation.

Here is the relation used for this count. On closed terms of each
closed type modulo βη use partial equivalence relations (symmetric
and transitive, possibly relating only part of the set). A variable
takes its assigned relation. Related functions take related arguments
to related outputs. At ∀ compare the two instances at each closed type
with **each** partial equivalence relation assigned there. These clauses
preserve symmetry and transitivity. In the arrow transitivity proof
use that an argument related to another is related to itself. Type
substitution commutes with interpretation by induction. Related
substitutions thus yield related terms by typing induction, using
the arrow clause for abstraction and application, the universal
clause for type abstraction, and the substituted relation for type
application. In particular all closed maps preserve these relations.
A split therefore injects the classes of related-to-self terms.

I has one class and B has two, by the closed normal forms. To separate
true and false instantiate at B with equality on the two normal forms
and feed them as arguments. An arrow from at most p classes to at
most q has at most q^p classes since related-to-self functions induce
functions of classes and equal actions imply relatedness. Inspect T.
Every proper universal other than B ends in the fixed singleton A
after its arguments, so all related-to-self terms there are related
to one another. All arrow suffixes outside B end in singleton types
or are C→B or Z→C→B with singleton inputs. Hence the bound is two.

Every arrow tree over B contains B as a retract, by using constant
functions and evaluating at chosen inhabitants recursively. Any tree
with an arrow therefore admits B→B as a retract. True and false
constants, identity and negation give four actions there. This rules
out all the uniform subtree splits at once.

## A test that defeats all these private operations

For m,n ≥ 1 let

    K(A) = ∀Z₁…Zₘ.(Zₜ₁→V₁)→…→(Zₜₙ→Vₙ)→A
    D = ∀A.K(A)→A.

Each tᵢ is any index from 1 to m. Vᵢ is any arrow tree over A,
the Z's and **closed prenex types**, meaning a prefix of universal
binders followed by a simple arrow tree on their variables. This
includes B and Church numerals. There is no bound on the hidden
instantiations, the order or size of the fields, or either program.

**Claim.** G(L) does not retract into D. In particular G(D) cannot
retract into D. Indeed a self-split gives a closed d₀:D by encoding
a package at O=∀R.R with map λo.o[D]. Then L ≤ G(D) by

    l ↦ ΛA.λs.l[A] (ΛZ.s[Z] (λz.d₀))
    w ↦ ΛA.λh.w[A] (ΛZ.λj.h[Z]).

Thus L ≤ D, so G(L) ≤ G(D) ≤ D by lifting.

### Extract the decoder before specializing its fields

Suppose e:G(L)→D and d:D→G(L) split. Apply the
[single call argument](global-cancellation.md#what-happens-to-large-type-arguments)
with a free w:G(L), fresh Y and s:∀X.(X→L)→Y. This yields

    (e w)[P] h·ρ = w[Y] s

with P,h,ρ depending only on Y,s. In h[Z₁…Zₘ] g₁…gₙ·ρ the normal
head is s. No Zᵢ is available. Otherwise set every Z to O, supply
abort maps for all g, take Y=I and s constantly identity, obtaining
a closed O. Thus the head of e w[A] k is w since a k head would
still expose s. Its first operand must become Y, so it is A, P=Y
and ρ is empty.

Now take fresh X,j:X→L, and put c[X] j=e (ΛR.λl.l[X] j). In normal
form at A,k the only possible head is k. A j head needs an X,
ruled out by setting X=O, A=I, j to abort and k constantly identity.
Consequently we have

    c[X] j[A] k = k[J₁…Jₘ] f₁…fₙ
    h[Z₁…Zₘ] g₁…gₙ = s[E] q.

Comparison after substitution forces E=Zᵣ and Jᵣ=X for some r.
The Jᵢ use only X,A. With A=Y, k=h and Zᵢ=Jᵢ, gᵢ=fᵢ, the term q
must become j by open βη. Crucially, before substitution q is typed
using only Y,s, the abstract Z's and g's. It does not know the Jᵢ.

### Omit one literal type

Work with terms in the fixed context Δ consisting of fresh types b,R
and a single variable u:∀H.R. Each variable of an interpreted type is
assigned any type over b,R **except literal b**, together with any
subset of Δ-terms at that type modulo βη. Test arrows by application
on the assigned sets, and ∀ at every allowed type and every subset
there.

More precisely, take a typing judgment in a source context disjoint
from Δ. Substitute allowed types and passing Δ-terms for its variables.
The substituted term passes the interpretation of its original type.
Indeed a variable type operand retains its assignment, and a compound
remains compound so is allowed with the
subset determined by its interpretation. This includes compounds
containing b. These two cases give type application by the usual
type-substitution induction. Abstractions test all allowed extensions,
and term application uses the arrow clause. The lemma does not assign
b to a source variable. It makes no assertion that an arbitrary term
already in Δ passes at its written type.

Two facts now differ.

* Every Δ-term at a closed prenex type passes. Normalize and expand
  along its prefix and arrow result to fresh atoms. The head at such
  an atom must be an argument of simple type, since u always ends
  in R. Recursively the same holds at each argument of the head.
  The expanded form therefore uses neither u nor b and passes by
  typing. Arrows over full sets are full as well.
* The term tagᵦ = ΛA.λv.v[b] at L fails. Use R with the subset of
  classes u[J] for J other than literal b. The variable u passes
  ∀H.R, yet tagᵦ[R] u = u[b] lies outside this set.

In the recovered equation specialize X=Y=I, s constantly identity
and j constantly tagᵦ. All Jᵢ now denote closed types. Interpret q
with **full** subsets at Y and at the Zᵢ assigned those types. These
are legal assignments even for very large Jᵢ. The constant s passes,
and every specialized fᵢ passes as a gᵢ by the first fact, even if
it mentions b. This uses fullness at the **variables** of q. It
does not assert fullness of the interpretation of an arbitrary Jᵢ
as a compound expression.

Hence the specialized q, applied to identity at I, must pass L.
But its value is tagᵦ. This proves the claim.

## Controls and boundary

Run `python3.12 -B experiments/global-feedback/private.py`.
The [checks](../experiments/global-feedback/private.py) cover levels
0–4 on a free tuple, package and map. Removing the last application
slot breaks all four nonzero cases. All nine trees through three
arrows pass, and all 47 proper subtree occurrences have bound ≤2.
The probe checks the free split L ≤ G(T), five permitted operands
including compounds containing b, and the excluded literal.

If a field can contain L itself, it can already send tagᵦ, as the
last control shows. Indeed D=G(L) then passes by identity. And if a
field supplies its input, the head argument above can fail. A global
obstruction still needs to handle these possibilities together for
arbitrary finite carriers. The unbounded arguments are informal.
