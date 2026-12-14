# A late request cannot return the fresh handler

14 December 2026 · 17-AV · [Issue 97](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/97) · [Base](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/ec6dfde25f0393e6ac88ab7b8ea01675f7a50dc5)

**Lean theorem.** A reply typed with four independent types cannot
become a fresh variable k*:H D by substituting arbitrary open arguments
of the prescribed types if A is independent of D and the child and
payload are still variables. Even B and Z may depend on D.

This extracts a test on open terms from the [earlier semantic inequality](all-predicates.md).
The new test assumes no recursion law or constructor. Its application
to a larger class of constructors at the end is an ordinary proof.

## Exact statement

Use [Joint](../formal/FrontierResearch/FiniteSpecialisation/Joint.lean)
and the actual [ΓD](../formal/FrontierResearch/Layered/Environment.lean).
In particular P X = ∀Z.Z→X and

    K B = ∀X.(X→B)→P X→B             L B = P B→(K B→B)→B
    Q A = ∀B.(B→A)→(A→B)→L B→A      H A = Q A→A
    T = ∀A.H A→A.

Take any m:H D in types A,B,Z,D with these free term variables,
in order of increasing de Bruijn index.

    l':L D, b:A→D, a:D→A, z:Z, n:T, k:K B, l:L B,
    g:A→B, f:B→A, h:H A, p:P T

In the target context take a fresh type variable D and terms

    k*:H D, p:P T, n:T, Δ.

The extra assumptions Δ may mention D. Send source D to this D, A to
any old type without D, and B and Z to any types. Substitute for the
term variables simultaneously, keeping p and n as indicated above.
Every other input may be any term of its substituted type, using any
target variables including k*. Call the substituted term m′. Then

    m′ ≠βη k*.

[Inputs and miss](../formal/FrontierResearch/SubstitutedReply/Handler.lean)
state the typing of every supplied argument and prove the nonconversion.
The result is about raw conversion with both kinds of η. The theorem
does not require separate well-formedness hypotheses for type
substitutions or a separate typing derivation for m′. We apply it to
well-typed substitutions. The [simultaneous substitution](../formal/FrontierResearch/SubstitutedReply/Substitution.lean)
lifts term variables under a term binder and lifts both type images
and the types inside term images under a type binder.

## Proof

Use the tagged graph model with every tag allowed. Give every target
type variable the bottom tag. This is tag zero. Give every target
term variable bottom except k*, which gets the graph W =
[ReplyFinite.handler](../formal/FrontierResearch/ReplyFinite/Handler.lean).
All are closed graphs. Vary only the predicate assigned to D.

1. Take the predicate S for functions from the interpretation of
   I = ∀X.X→X to accessible trees. This is name (large I) in the
   formal development. W passes H D by ReplyFinite.allowed.
2. Take All, the predicate containing every graph. W passes H D
   immediately since the result type is D.

Leave every older type variable at the tree predicate. Each assignment
admits all target term variables, since all predicates contain bottom.
The [fundamental lemma](../formal/FrontierResearch/Tags/Typing.lean)
therefore applies twice to each substituted argument, with identical
term and tag valuations. The two tests give precisely the following
inputs for [Refine.misses](../formal/FrontierResearch/AllPredicates/Miss.lean).

* Under S the substituted arguments give a passing environment for
  the original ΓD. Interpret each source variable by the interpretation
  of its type image at S. The lemma `applied` identifies the predicate
  of each substituted type. No agreement between S and All at B or Z
  is needed.
* Under All the argument for a sends every closed graph into the
  interpretation of A. This is the same predicate as in the first
  test because A is weakened across D. The value of a is also the
  same. This proves the required total map condition.
* The payload and child entries are exactly bottom by construction.

The cited inequality now says that the value of m at this environment
differs from W. The evaluation lemma `evaluate` identifies that value
with the value of m′. Its proof is induction on syntax, with separate
equations for the two environment extensions. [Conversion soundness](../formal/FrontierResearch/Tags/Conversion.lean)
would identify it with W if m′ converted to k*. This is the contradiction.

## Why A must be old

Use the actual [live reply](../formal/FrontierResearch/LivePackage/Term.lean)

    m q = b (h (M(a,b) q)).

Set B and Z both to D→D. With A = I the theorem applies to the
[inhabited substitution example](../formal/FrontierResearch/SubstitutedReply/Controls.lean).
Now set A = D, take both maps a,b to be identity and h to be k*.
The transport M becomes the identity by the two η rules. The whole
reply converts to k*. The file checks the argument types in both
substitutions and the opposite outcomes. The contexts are open.
No inhabitant of the closed type T is assumed.

## Use with a later observation

Here is an additional permitted operation in the [test of issue 96](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/96).
Use an opaque x:R(A). Supply any B,Z,D and nine arguments of the types
in ΓD other than n,p. Take any fixed ordinary m as above as a label
of the operation. Translate the result of type D to

    x[D] m′

where m′ uses the translated arguments, the translated x for n and
the original p for p. Translation of this display is understood on
the types and x too. The label has only its listed formal parameters.
It is not a free expression in the surrounding context. In particular
it may instantiate at T in its own code. The nine arguments are
ordinary auxiliary subterms subject to the same restrictions as before.

There is one detail about unused parameters. To preserve strict
simulation of ordinary β steps in the auxiliary syntax, translate
the label using **explicit applications**. Abstract m over its four
types and eleven arguments in source order, instantiate at the
four translated types and apply to all eleven inputs. This converts
to m′. Even an unused supplied input thus occurs in the translation
before contraction. Translation still commutes with substitution
by freshness of the internal binders.

This operation is inert, so the same termination test works. Its
translation adds two eliminations to a neutral head, with the new
redexes wholly inside the second argument. In the test of a proposed
identity take a fresh x:R(A), then fresh D,k*:H D. All old parameters
remain available. If the first operation at x is this one, the
required spine x[D] k* forces the observed argument to be x itself.
Indeed the initial head must be x with no preceding eliminations,
and only the variable x has that translation in normal head position.
Thus the parameter n in the label is the variable x. The original p
also remains a variable. The argument A predates the fresh D, while
B and Z may even depend on D. All nine inputs are terms in the
allowed context, after renaming x to n and moving k*,p,n to the front.
The theorem contradicts m′ =βη k*.

Consequently the full law still fails for any constructor described
by the syntax of issue 96 with this operation added. This extension
allows repeated uses under new binders with arbitrary replies. It
does not cover a free choice of the handler itself, nor establish
that every constructor has such a description. The use of an opaque
type and the descent are ordinary arguments outside Lean.
