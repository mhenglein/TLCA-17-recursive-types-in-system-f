# Where does the step get its type argument?

14 December 2026 · 17-FEEDBACK · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117) · Exploration sketch at `0a3fe98`

Fix P(X) = ∀B.B→X. For any finite closed T and closed C, R as in
[the source](../sources/icfp99.md), write h = R[Y] s. The target is

    h (C p) =βη s[T] id h p                  (Y, s, p independent).

A single use of s can produce the outer step **and** a matching use
inside its returned call, with the identity and input intact, yet fail
on a fresh child. A stronger test follows the source of the actual
type argument through repeated calls. It leaves a constructor case open.

## Try to break it first

Use [C097](../research/claims/C097.md)'s actual Joint.N, C, D, I.
The following calculation works for any common decoder and iterator
with D(C p) = p and I[A] k (C p) = k[T] (I[A] k) p. Use

    S Y = ∀X.(X→T)→(X→Y)→P(X)→Y
    δ_X(q) = q[P(X)] q
    E = ∀A.A→A
    d t = I[E] (ΛX.λu q.ΛA.λa:A.a) t
    s_t = (d t)[S Y] (ΛU.λj:U→T. s[U] ((d t)[U→T] j))
    k[X] u q t = s_t[T] id (u (δ_X(q))) (D t)
    F = I[T→Y] k                 r t = F t t
    c z = C (ΛB.λb:B.z).

On a variable t, the gate d t in this example is neutral. In the short
normal form of r the only s occurs at the bound U. At C p the gate
becomes polymorphic identity and s_t becomes s. Direct substitution gives

    F (c z) (C p) = s[T] id (F z) p
    r (C p)       = s[T] id (F (δ_T(p))) p.

The first equality works at every finite depth by starting with cⁿ z
and using an arbitrary new p at each round. The second returns the
correct answer at the selected child δ_T(p). The returned call on
fresh x is F (δ_T(p)) x, with head p at Joint.N, while r x has head x.
The supply of steps changes in the first test and the child changes in
the second. The identity, payload, occurrence count and bound U all miss it.

## A necessary condition across carriers

Take β-normal, η-short h and v = C p. Mark **each occurrence of a compound
type argument of an application** in these terms with a distinct label.
Leave type annotations alone. When substituting a type for a variable
operand, forward the supplied label if the replacement is compound.
Substitution inside a compound leaves its outer label alone.

Use one fixed β normalization then η shortening of h v. By the open law
its unmarked output is s[T] id h p, up to bound names. See the
[normal form justification](diagonal-argument.md#normal-forms) for raw
conversion. No mark affects a redex. For the outer [T] and each marked
position in returned h record which input position supplied the mark.
This is a function **from outputs to inputs**. A source may have zero or
many copies. Each surviving operand is an instance of its source operand
by capture-free type substitution, allowing renaming under binders.

Apply the returned h to v again. Reuse the same reduction and transfer
function, since the unmarked inputs are the same. To find the origin of
the nth outer [T], start with the one-step outer source and follow the
function backwards through returned h positions for n−1 more steps,
stopping at v. This walk on finitely many positions either

1. hits one fixed position of v after a fixed delay, or
2. enters a cycle of positions in h.

**In case 2 every position on the cycle must be a proper pattern for T.**
Each operand can be filled to T by following its substitutions forward to
the head. If one is literally T then its instances are T, so the whole
cycle is literal. The following argument rules this out. In particular,
if T has no proper detached closed subtree, only case 1 is possible.
A nonliteral compound filled to closed T would insert a closed subtree
strictly inside T, since no surrounding binder captures the filling.

## Why the literal cycle is impossible

In System F itself translate types by preserving variables and arrows and
sending ∀X.B to ∀X.X→B*. Add a witness x_X:X after each type binder in
terms. A type application at X supplies x_X. At a compound A supply
b[A*] for a fresh free label b:∀Z.Z. For literal T sites in the cycle
instead supply a common free variable a:T*. Fix different labels for v.

This is a typed simulation of the marked reduction. For a type β step,
substitution for X also substitutes the supplied witness for x_X. A
variable operand X then uses that witness. A compound operand keeps its
label applied to the substituted type, and literal T stays closed.
Ordinary β just copies or erases witnesses. Term η still contracts since
labels are fresh. Type η translates to ΛX.λx_X.f*[X] x_X and uses both
η rules. Work with fresh binders, including a witness for free Y.
No arbitrary choice of witnesses is assumed to respect conversion between
two differently labelled terms. Only this fixed reduction is simulated.

Once on the cycle, every exposed [T] receives a. Let w = v* with its
own labels. It contains neither a nor s. Substitute w for a and replace
the translated step everywhere by

    ΛX.λu:X.λj:X→T*.λb:X→Y.λq:(P X)*. l (b u)      (l:Y→Y fresh).

Writing H_i for the resulting translated call at round i gives
H_i w =βη l (H_{i+1} w) for every subsequent i. This is impossible.
The normal form at the first such round would have arbitrarily many
leading occurrences of the free head l. The argument also works without
the identity input, so it cannot by itself separate recursion from iteration.

## Limits and replay

The [probe](../experiments/global-feedback/probe.py) uses the existing
[explicit normalizer](../experiments/positive_encoding/check.py).
Run `python3.12 -B experiments/global-feedback/probe.py` from the root.
The two-colour check distinguishes an actual constructor origin in I
from an observer origin in r. It tests concrete terms only. The general
argument above is informal.

At a constructor site assigning its witness w = v* would be circular.
At a nonliteral pattern a:T* need not have the open operand type.
The next test must use the fact that the first map is identity even
after witness insertion. Can it recover the actual input at a constructor
site without requiring the input itself as its own witness?
