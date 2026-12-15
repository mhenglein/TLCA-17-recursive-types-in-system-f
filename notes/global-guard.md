# Nine or ten nodes

15 December 2026 · [Route A, #117](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7726435375) · 17-FEEDBACK · [base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/d5f9ea7d94d8df5bc5865d89435b6a0b7304655a)

**Informal result.** The [Mendler question](../research/problem.md) in
the working convention reduces to one integer. Minimize the second
answer size below over **all** finite closed carriers and closed typed
programs whose answer size changes. The minimum is 9 or 10. A solution
exists iff it is 9. A known reader attains 10. At 10 there are just two
possible open answers up to the indicated type operand. One of them
would already give a solution on a changed carrier.

## First try a loop

A rule returning just one fixed closed w at a type match can already
loop. With O = ∀Z.Z, T = O→O, w z = z[T] z and a new p:O satisfying
p[T] → w, the call w p repeats. The [cast test](cast.md) asks for the
identity as well. Put K(S) = ∀X.(X→S)→X, T = K(S)→O. If e:T→S,
d:S→T split on a variable, take

    w z = (z[T] e) z             p : ∀X.(X→T)→X
    v[X] i = p[X] (d ∘ i).

A new rule p[T] id → w again makes w v repeat. The body K(S)→O is
positive in S, so a full solution would supply such a split. But no
closed System F term p can have that type. Indeed p[O]
(λo.o[T]) would inhabit O. Normalization in the extension is unproved.
Drop the extra rule. Count what survives in ordinary normal forms.

## The two lengths

Use the [closed tests](global-reuse.md#two-closed-inputs). For arbitrary
closed finite T and closed System F programs

    G(T) = ∀Y.(∀Z.(Z→T)→Y)→Y
    c : ∀X.(X→T)→T             d : T→G(T)

let aₙ x = x[O]⋯[O][T] for x:O, with n copies of [O] before [T].
Let Lₙ be the size of the β-normal η-short form of d(c[O] aₙ).
Count one node per term variable, abstraction or application, including
type abstractions and type applications. Ignore the contents of types.

**For these programs** the open law d(c[X] j)[Y] s =βη s[X] j at
fresh X,Y, j:X→T and s:∀Z.(Z→T)→Y is equivalent to

    L₀ < L₁ ≤ 9.

Normalize d(c[X] j) in X,j. As in the [short form argument](global-reuse.md#why-the-first-test-leaves-only-two-possibilities),
the result U is ΛY.λs.s[B] f with f:B→T. The outer introductions
cannot shorten since s is the head and there is no argument of type
X to start a call to j. Let m count occurrences of j and b count the
ones with no arguments, including a bare j in argument position.
Then for all n ≥ 0

    Lₙ = size(U) + 3b + (n−1)m.                                 (1)

A bare j grows from one node to n+3. An applied j replaces j r by
r′[O]⋯[O][T], a change of n−1 in addition to changes in r. The
short form proof applies unchanged. All inserted type operands are
closed. Each r:X was neutral, no replacement makes a bare variable,
and no bound occurrence is lost. Thus no further β or η step is hidden
in the count. In particular L₁−L₀ is exactly m.

## All cases up through ten

Assume m ≥ 1. The context ΛY.λs.s[B] (·) costs five nodes. The only neutral
f possible is j. A head s would end in Y, and the partial application
s[C] has codomain Y, distinct from closed T. A head j cannot take
a first argument here. For f = j we get B = X and (L₀,L₁) = (8,9).

Otherwise f = λx:B.v. If L₁ ≤ 10 then size(f)+3b ≤ 5. A bare occurrence
would force f = λx.j and T = X→T, impossible. Thus v contains an
applied j and has size at most four. The smallest such call j x would
make f an η redex. With one more node the complete list is as follows.

* An extra term abstraction or type abstraction around a three-node
  call would give T with T as a proper subtree.
* For (j x)[C] we need T = ∀Z.D with D[C/Z] = T. Counting type nodes
  forces Z to occur once and C to have size two. Since T is closed,
  inserted C is closed by capture avoidance, hence C = O. Write
  D as k leading universals followed by a non-universal. To match
  the k+1 leading universals of T, that last part must be Z. In
  D[O/Z] the final variable now refers to the innermost binder. In
  ∀Z.D it refers to the outermost. Hence k = 0 and T = O, impossible
  since c[O] a₀ inhabits T.
* In j r the two-node r:X must be x[C]. A λ or Λ cannot have atomic
  type and s[C] has arrow type. Thus B = ∀Z.D and D[C/Z] = X.
  D must be a variable, either Z with C = X, or X with arbitrary C.

This proves the threshold and leaves exactly these two ten-node
possibilities in the open context, suppressing the outer ΛY.λs.

    s[O]     (λx:O.j (x[X]))                                    (2)
    s[∀Z.X]  (λx:∀Z.X.j (x[C]))                                (3)

Both give (9,10). In particular, if TLCA 17 has a negative answer,
every minimizing pair has exactly (2). To see the upper bound, use
[the typed reader](global-map-test.md#a-label-and-one-reader) with
type T and operations E, read satisfying read(E[X] p) = p for every
p:∀Z.Z→O→T. Write I = ∀A.A→A and i = ΛA.λx:A.x. Take

    c[X] j = E[X] (ΛZ.λz:Z.λo:O.j (o[X]))
    d t[Y] s = s[O] (read t[I] i).

These are closed and give (2) by conversion. A constant answer can
achieve (9,9) by hardcoding the second package. The strict comparison
matters.

## Returning a map after extra arguments

Here is why (3) would suffice. More generally suppose the open
answer has the form

    s[B] (λx:B.j (x·σ))                                         (4)

where following arrow results and universal bodies in B ends at
the **free** variable X. The eliminations σ are arbitrary well-typed
ones giving X. They may use x, j, s or Y. For example B can be
∀Z.Z→X with x applied at Y to s[X] j. We give new closed programs for
the [exact one-map law](global-one-map.md). That law suffices for
the whole recursor under the working convention.

Use the [extra argument translation](global-one-map.md#carry-an-extra-argument-through-1)
with M(A) = G(A). At ΛA introduce m_A:G(A). Write U = Tᵐ for the
translated T. As before, translate arrows structurally and ∀A.D as
∀A.G(A)→Dᵐ. The change is how to supply a marker μ(B):G(Bᵐ) at an
application to a compound type.

Write pack[A] i = ΛY.λh.h[A] i. For p:G(A), f:A→D put

    G(f) p = ΛY.λh.p[Y] (ΛZ.λi:Z→A.h[Z] (f ∘ i)).

This preserves identity and composition by βη on open terms. Go down
the result path of Bᵐ through every arrow and universal to a variable V.
Write intro(e) for all the corresponding introductions with body e
at that variable, in the resulting scope.

* For free V use μ(B) = G(λv:V.intro(v)) m_V. At a variable alone
  use m_V directly.
* For bound V use μ(B) = pack[O] (λo:O.intro(o[V])). The final [V]
  is in the scope of its binder. These are raw terms. In particular
  O in this formula receives no extra argument.

These markers commute with type substitution up to βη, substituting
Aᵐ for the type variable and μ(A) for its marker together. If the path
does not end in that free variable, substitution changes only the
types along the path. Otherwise the two lists of introductions
concatenate. For A ending free use composition of G. For A ending
bound, mapping the pack wraps exactly the outer introductions around
the inner body o[V]. Fresh binders prevent capture. Using o[Bᵐ]
instead would break this calculation. This establishes the additional
case needed for type β. The typing and term substitution inductions
are structural. Type η still passes the bound variable's own marker.

Translate the open equality (4). On the input side use m_X = pack[X] id
and m_Y = pack[Y] id. At the translated handler use

    H[W] m k = m[Y] (ΛZ.λi:Z→W.s[Z] (k ∘ i)).

Equivalently use the closed programs

    c′[X] j = cᵐ[X] (pack[X] id) j
    d′ t[Y] s = dᵐ t[Y] (pack[Y] id) H.

On the right of (4) the marker for B is pack[X] L with L v = intro(v).
The translated child map k at L v is j v. Indeed x·σ consumes precisely
the original result path, since no earlier result on it is a variable
and its endpoint stays X. The translated eliminations consume every
added binder too. The constant introductions discard all these arguments.
Thus H returns s[X] j by βη. No assumption that C is closed is needed
in (3). In (2) the terminal variable is **bound**. Its marker instead
returns the same failed reader answer.

## Checks and remaining question

Run [guard.py](../experiments/global-feedback/guard.py) with
`python3.12 -B`. It checks the closed reader and counts three short
forms for each of 1,471 variants over 201 types and 1,446 Boolean trees.
There are 202 variants at (9,10). One is the inadmissible T = O example
(j x)[O]. Another 603 vacuous examples have (9,10). The marker test
checks 630 substitutions. It rejects the unexpanded abort and checks
recovery on seven right sides of (4). Translating the actual closed
reader programs still yields (2), also checked directly. These are
finite controls for the informal proofs. No successful c,d are assumed
in checking the translated right sides.

Can every pair with L₀ < L₁ be forced to have L₁ ≥ 10, or can the
free endpoint in (3) or (4) be realized? The bounds concern normal
answers only. Neither the size of T nor that of c,d is bounded.
