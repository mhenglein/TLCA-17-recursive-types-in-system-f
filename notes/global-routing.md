# One call must return both the type and the map

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7726812560) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/1a14036c63fb9653d97dff69ec863dbc771753fa)

**Informal result.** In the [one-map problem](global-one-map.md) it is
enough to consider decoders of the form

    d t = ΛY.λs.t·σ(Y,s).

The entire use of the encoded value is one head occurrence. The list
σ may mix arbitrary type and term arguments, including eliminations
past the last binder of T. No argument contains t. This works for
**every finite closed T**, without changing the encoder. Even given
several different encodings, one of them must suffice by itself.
This removes repeated reads and feedback through t from the search.
It does not bound the types in σ or assume any argument is linear.

## First try to separate the fields

Let O = ∀Z.Z, L = ∀A.(∀Z.A)→A and tag X = ΛA.λk.k[X].
The [ten-node example](global-guard.md#all-cases-up-through-ten)
uses the [closed reader](global-map-test.md#a-label-and-one-reader)
at its T. Its encoder is

    E[X] (ΛZ.λz:Z.λo:O.j (o[X])).

A decoder can recover both tag X and the polymorphic reader.
Can it open the tag and use the resulting type to call the reader,
perhaps many times? This particular encoder factors through two
separate values. Given l:L and p:∀Z.Z→O→T, rebuild it by

    l[T] (ΛW.E[W] p).

The tag alone cannot return a free j. A single head call to the
reader at answer Y would require an argument of type O. We will show
that **no** decoder works, even one that ignores both supplied
projections and uses the original encoder in some other way.

## The general statement

Fix any finite closed types V and D₁,…,Dₙ. Write

    S(Y) = ∀Z.(Z→V)→Y            G(V) = ∀Y.S(Y)→Y
    a = λo:O.o[V]                p[X] j = ΛY.λs:S(Y).s[X] j.

Suppose closed encoders eᵢ : ∀X.(X→V)→Dᵢ and a closed decoder
d : D₁→…→Dₙ→G(V) satisfy

    d (e₁[X] j) … (eₙ[X] j) [Y] s =βη s[X] j                 (1)

at fresh X,Y with free j:X→V and s:S(Y). Then for **some** i
there is a well-typed list σ in Y,s alone with

    t:Dᵢ ⊢ t·σ : Y        and       (eᵢ[X] j)·σ =βη s[X] j.    (2)

Here the judgment also has Y,s in scope. The converse ignores the
other fields. There is no need for V to be inhabited. At n = 1 and
D₁ = V = T this is the [full target reduction](global-one-map.md).
Follow the open conversion throughout, including both η rules.

## Test the dynamic copies separately

Start at d t₁ … tₙ [Y] s with distinct free tᵢ:Dᵢ. Reduce only at the
head, leaving arguments untouched. When the head is tᵢ replace **just
that occurrence** by eᵢ[Xᵣ] jᵣ for a new type Xᵣ and variable
jᵣ:Xᵣ→V. Number the calls by r. Two calls copied from one syntactic
occurrence still receive different names.

A replacement is a new typed expression, **not** a proposed System F
conversion. We use two different specializations below to obtain actual
conversions. All terms on this path have atomic type Y. No surrounding binder
needs to be opened. A head jᵣ would need an argument of type Xᵣ.
There is no such term in the current context. Substitute eᵢ[O] a
for each tᵢ, O and a for each Xᵣ and jᵣ, and the polymorphic identity
type I = ∀A.A→A for Y. For s take the constant handler returning the
identity at I. This would give a closed inhabitant of O, impossible
by System F normalization and canonical forms.

Head evaluation therefore reaches s[B] f. Indeed substituting the
original encodings for tᵢ and identifying the fresh pairs with X,j
sends every ordinary head β step to a β step and every replacement
to equality. Infinitely many β steps contradict normalization.
A replacement puts a closed encoder at the head, so two replacements
cannot be consecutive without some β step between them.

**Residual calls matter.** At s[B] f, replace all remaining tᵢ by
eᵢ[W] k for one further fresh W and k:W→V. Now take a full β-normal,
η-short form s[B] f₀. Identifying all Xᵣ,W with X and all jᵣ,k
with j preserves this normal form. These are variable renamings,
possibly many-to-one. They introduce no abstraction, and with fresh
bound names they neither create nor erase a bound occurrence. A
final argument cannot become the variable of an enclosing binder
unless it already was that variable. Thus neither kind of η redex
can appear either.

By (1) the identified form is s[X] j. The operand B was fixed before
W was introduced, so B is exactly Xᵣ for one of the earlier calls.
The only variable that can become j and has type Xᵣ→V is jᵣ. Hence

    s[B] f₀ = s[Xᵣ] jᵣ.

Immediately **before** call r the whole term was tᵢ·τ at Y. The
arguments in τ predate Xᵣ,jᵣ. Keep only that pair free. Substitute
O,a for all other pairs including W,k. In τ substitute eₗ[O] a for
every tₗ, including tᵢ. The suffix of the computation starting at
call r is still a conversion. Each later replacement now has identical
sides. Renaming Xᵣ,jᵣ gives exactly (2) with that specialized τ as σ.
This argument includes residual copies of the same field inside τ.

## One argument must carry the whole handler

Give the individual free occurrences of s in σ distinct names sₗ.
Normalize with these independent variables. The same identification
argument shows the normal form is sₗ[X] j for one l. Keep that name
as s. Replace the rest by ΛZ.λg:Z→V.y with a fresh y:Y. The resulting
equation holds for arbitrary y. The case with no extra variable follows
by using s[O] a for y. Only in the version **with** y do we assert a
single occurrence of s.

Thus for some **term** argument v of type B(Y) we have

    σ = τ · v(y,s) · ρ                     τ,ρ use only Y,y
    F(y,b) = ΛX.λj:X→V.(eᵢ[X] j)·τ b·ρ     b:B(Y)
    F(y,v(y,s)) =βη s                       at S(Y).

This is a retraction on the entire free handler by the two η rules.
In particular B must contain a **positive** occurrence of Y. If all
occurrences are negative or absent, any f:Z→Y gives a map
B(f):B(Y)→B(Z) by reversing direction at arrow domains and mapping
under fresh universals. At variables use f or identity as appropriate.
Induction on the type with both signs gives B(id) = id by βη.

Now take distinct fresh Y,Z, variables s:S(Y), y:Y, z:Z and f:Z→Y.
The following term of type Z must normalize to z.

    F_Z(z, B(f) (v_Y(y,s))) [O] a

Indeed only z can head a normal form ending in Z. The heads f and
s end in Y. But setting Z = Y, z = y and f = id gives s[O] a by
the retraction. This contradicts distinct normal forms.

At V = D₁ = T we can also take the encoder to use j once. Start
from (2). Rename the individual j occurrences of e₁[X] j before
composition. The identified normal form forces s[X] jₘ for one m.
Replace the rest by λx:X.e₁[O] a and abstract X,jₘ. This last
simplification may change the encoder. It works together with the
single active s above. No restriction on duplication of bound
variables during reduction follows.

## Where the reduction stops

For the ten-node encoder, the tag has no j and a head call to the
reader needs O. In Y,s alone there is no term of type O, by the same
closed substitution used above. Thus neither field satisfies (2).

The exact right side matters. Put V = O→I. Take the two fields
tag X and b = λo:O.j (o[X]) o of type V. Together they give

    (tag X)[Y] (ΛW.s[W] (λw:W.b)) = s[X] (λx:X.b).

The type label is right and the free j survives. Neither field alone
can yield this answer. The tag has no j. With b as the only field,
a head call would require O. Without one, the first head s has a
type operand independent of X. The example loses the input x.

## Checks and gap

Run `python3.12 -B experiments/global-feedback/routing.py`.
The [probe](../experiments/global-feedback/routing.py) checks the
two examples above and isolates the call on 201 closed payload types
of size at most seven. The positive controls store two copies of the
map at a larger type. A separate handler receives both. The decoder
copies a field during β reduction, reads another field after choosing
the label and leaves a call under the returned function. The probe
compares the open answers with [the graph test](global-reuse.md#one-finite-graph-observation)
and checks the isolated call and the sign of its selected argument.
It also checks 40 handler retractions at I and Bool with up to 23 head
calls before s. These are controls for the reasoning. The encodings
used in those successes have Dᵢ different from V.

Does any finite T admit a single list σ as in (2) at V = D₁ = T?
A positive occurrence inside B(Y) can come from an arbitrarily large
type supplied by the decoder. The argument does not place B in the
original syntax tree of T or give a descent on the size of T.
