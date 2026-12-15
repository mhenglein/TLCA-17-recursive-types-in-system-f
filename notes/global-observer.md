# What a decoder must recover through its local variables

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7731219421) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/958f328cb01f802610042678cb818c3328f742ac)

**Informal necessary test for any proposed decoder.** Look at a call
`s[Z] q` in its code. Some such site must return the free map from the
[one-map equation](global-one-map.md). Of the local variables used by
q, one must carry that whole map at its actual type. Even before knowing
the encoder, we can test whether the **same** variable can receive the
input and both signs of quantification through the abstract types in
scope. This tests arbitrary private types and any number of operations.
It leaves open whether any finite carrier admits the two programs.

## Try to split recovery

Put U = ∀R.(∀B.R)→R. To return j:X→U, give a client an abstract P
and two fields h:X→P, k:P→U. The client returns λx.k(h x).

* P=X, h=id, k=j works.
* P=U, h=j, k=id also works.

These even give full splits of G(U)=∃X.X→U into ∃X P.X→P,P→U.
Use one Church eliminator per package. Forward the incoming handler
arguments through the indicated fields. The composite on a free
package is identity by both η rules.

Now reverse **just** the last arrow to k:U→P. At P=U we can still
send exactly j,id. Nevertheless **no client at all** recovers j, for
any choice of P and fields. Having the right actual type loses the
fact that both fields now produce P. We prove this below.

## An exact observation on open terms

Use [System F βη](../research/problem.md). Let J have a default j₀
in the public context. For a fresh j:J take fresh eliminations π
through J to a variable r, introducing fresh variables at ∀ and arrows.
Fix the enlarged context Δ including j and π. A stack at V is any
typed list of eliminations from V to r in Δ.
A candidate at a raw type V consists of a set of testing stacks S
and the terms passing them, i.e. t:V with t·σ ≠ j·π for every σ∈S.
Allow **every** S. Given an assignment to the type variables, define
the tests of a type expression structurally.

* A variable uses just its assigned tests.
* A→C uses u·σ with u passing A and σ a test of C.
* ∀Z.C uses [M]·σ for every raw Δ-type M, every candidate at M
  assigned to Z, and every resulting test σ of C.

Each interpreted type is eligible at ∀. The ordinary substitution
induction on types and typing induction on terms therefore give typing
under **passing** substitutions. All Δ variables except j pass at every
matching interpretation, since they keep their own head under any stack.

For (1) assign each free **atom** to itself with all its stacks as
tests. Test compounds only by the structural clauses above. For every
V over these atoms and t:V in Δ,

    t fails a structural test of V  iff
    some j-free stack gives t·σ = j·π.                         (1)

Right to left, the j-free operands pass by typing, using the structural
interpretation of each type operand. The empty stack rejects the target
at r. In the other direction a failing test gives a stack which may use
j. Rename j only in t to j′. The short normal answer must be j·π or
j′·π. Identifying free names preserves normal form, since it introduces
no abstraction and changes no bound occurrence. The former is impossible.
Replacing j′ by j₀ would give a passing term hit by that same test. So
default j in the stack instead, preserving j′·π. Rename j′ back.

The structural interpretation at a compound is important. Testing
λu:J.u at J→J with **all** stacks would reject it by supplying j.
The structural test admits no such argument, since π rejects j.
For t using only the original context and j, (1) exactly detects a
decoder recovering j from t.
Abstract π around the stack to decode. Conversely a decoder applied
to a passing t would make j pass, contradicted by π.

## One source with several simultaneous constraints

Allow public type parameters a,… and private parameters P, Q, etc. A
client takes fields of types Fᵢ(a,P) and returns J(a). The supplier
chooses arbitrary types M for P over the public parameters and gives
terms tᵢ(j):Fᵢ(a,M). Neither side needs to be linear. Additional
public assumptions independent of j are allowed.

Suppose substituting these types and fields returns the free j by
open conversion. Give j a different name jᵢ in each field. The short
normal answer is j_d for one d by identification. With a default for
J replace all other jᵢ by it. Thus J retracts into F_d(a,M) in the
public context, and (1) gives a single stack. This does not by itself
allow changing M or discarding the other operations in the abstract
client. The next test on the **same d** needs no default.

Count sign by reversing at arrow domains. For each public a used
negatively in J, make a directed graph with a start, a vertex per
field and a vertex per occurrence of a in each private M. Share this
last vertex across every use of the corresponding P.

1. Go from the start to i for a negative **explicit** a in Fᵢ.
2. For each occurrence of P in Fᵢ and a in its M, multiply their
   signs. For + go from i to the private occurrence, for − go back.

Then d must be reachable. For a positive a in J start at positive
explicit occurrences and reverse the edges in step 2. If both signs
occur, require both tests. Equal-sign leaves in the same M have the
same neighbors and can be combined.

### Proof by changing names

Use two rigid type names L ≤ H. For this proof only, allow subsumption
by this comparison extended structurally, reversing at arrow domains
and comparing ∀ bodies under the same binder. All other atoms compare
only to themselves. The comparison is transitive by induction.

For a negative test set the client a to H. Set **all** of supplier i's
a to H if i is reached and L otherwise. Independently replace each a
in the client's private witness M by H at reached leaves and L elsewhere.
Use one resulting type M* at every occurrence of P. For example with
M=a→a and fields a→P,P the common witness can be L→H. There is no
need to compare L→L directly with H→H.

Each supplied type is below its required type. At an explicit positive
leaf the requirement is H, at an explicit negative leaf the supplier
is reached. At a private leaf of positive product sign a high supplier
forces a high requirement. At negative sign a high requirement forces a
high supplier. All are exactly the indicated edges. For the positive
test interchange high and low and reverse the private edges. Duplicate
any extra public assumptions with their respective types.

The retyped composite still normalizes to j_d. Collapsing L,H changes
only type labels and preserves and reflects redexes with bound names
fresh. The same reductions therefore work. They preserve typing with
subsumption. For β use ordinary substitution, noting that comparison
is stable under common type substitution as L,H are rigid. For term η,
if f x has type B with fresh x:A, inversion gives f:C→D, A ≤ C
and D ≤ B. Hence f:A→B by weakening removal and subsumption. For
type η, inversion gives f:∀W.C and C[Z/W] ≤ B at fresh Z, hence
f:∀Z.B. Thus in the negative test an unreached d would require
J(L) ≤ J(H) by variable inversion, impossible at the chosen negative
occurrence. The positive test would require J(H) ≤ J(L).

### Check quantifiers in the same graph

[Insert](global-one-map.md#carry-an-extra-argument-through-1) a raw
argument of fresh type B after every ∀. Use a free b:B for compounds
and all free type operands, and forward the bound extra argument for a
bound variable. This preserves conversion by simultaneous substitution
and η. Marking the already separated equation still gives **j_d**.
Marking the private witnesses separately gives exactly the same term,
since all their free operands also use b. A positive ∀ gives a negative
B and vice versa. Therefore run the two sign tests also for B on the
marked types, including the marked M.

In particular any full split G(T) into T forces both signs of ∀ in T.
Take J=G(T) with a single field of type T and no private variables.
The outer and hidden quantifiers in G(T) have opposite signs.

The weaker [constructed-package equation](global-one-map.md) already
forces this at its **original** closed T. There is a positive ∀ binding
the final result atom. For the other sign, mark c,d. The marked
equation first holds at a fresh type X and free m:B. Now substitute
O=∀A.A for X and λo:O.o[Tᵐ] for j, keeping m free. At Y=B supply b and the
handler returning its marker argument. The composite gives m.
Thus B retracts into Tᵐ in context B,b and the positive B test forces
a negative ∀ in T. No closed inhabitant of B is assumed.

## Apply the test to arbitrary code

Use the decoder body d t[Y] s at fresh Y and free t:T. Take β-normal
forms with s fully applied, using η expansion. Reduce on the head after
inserting c[X] j for t. At answer Y the result must reach s[X] q′
with q′ = j. This head occurrence of s comes from a particular written
`s[Z] q` in the decoder. Its type operand had to be a locally bound
variable Z. A compound cannot become X, and Y is distinct.

Specifically, head β steps copy a subterm with substitutions for its
surrounding binders. They never go under a binder or reduce an operand
before it is needed. Since each s occurrence already has its two
arguments and Y is atomic, both arguments come with that very occurrence.
Hence q′ is q with those substitutions, even when earlier arguments
have been copied. Take Z as the public X, Y,s as public assumptions,
the remaining local type binders as P and the free local term variables
of q as fields, including t if used. These are precisely the hypotheses
above for J=X→T. The default is constant at c[O] (λo:O.o[T]).

Consequently one field at that site must be reached from **negative Z,
positive ∀ and negative ∀**. For a test before knowing any instantiations,
allow both signs in every M. Each graph then links two fields in both
directions only through **opposite** signs of the same P. One connected
component must have all three explicit sources. If no site passes, no
encoder works. With actual substitutions keep the directions and require
the retraction on the selected field too.

In the first example U has both signs of ∀. With P=X only k can be
selected, with P=U only h can. The reversed arrow leaves the Z source
and both quantifier sources in different components for **every** P.
This explains why forgetting signs or looking just at the actual
field types misses the obstruction.

## Checks and remaining gap

Run `python3.12 -B experiments/global-feedback/observer.py`. The
[probe](../experiments/global-feedback/observer.py) compares both graph
directions to exhaustive two-color assignments on 9,126 pairs of fields
and witnesses. It builds explicit System F transports for the negative
test and checks their specialization at identity. It also checks both
free-package equations, the marked field selections, two independent
inputs and a reversed private direction.

The site check takes β-normal bodies with fully applied s and distinct
binder names. Both choices in the working example survive. At
T=∃Z P.Z→P,G(I)→P with I=∀A.A→A, it rejects the decoder opening
Z,P,h,k and calling s[Z] (λx.pack Z P (λ_.h x) k). This decoder can
return the right label while rebuilding a package around the result.
No encoder can repair that site. The finite tests do not prove the
universal claims.

In `formal/`, Lean 4.33.1 via `lake env lean --stdin` checked stability
of the structural comparison under common type substitution and the
de Bruijn calculation for type η on F17.Ty. L,H are adjacent indices
above the binders. Both checks reported only propext, Classical.choice
and Quot.sound. This does not check term subject reduction or the graph
proof. [Route discussion and Lean input](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117).

The test allows an operation table when it actually connects the three
sources. A path alone supplies neither the required decoder nor its
open equation. The remaining question is whether the selected field
can carry X→T **itself** while its private operations are supplied by
one fixed encoder at T.
