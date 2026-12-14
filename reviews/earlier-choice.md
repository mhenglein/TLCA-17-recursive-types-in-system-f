# Review of choices one world earlier

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7712073102) · [Argument](../notes/earlier-choice.md) · [Checks](../results/earlier-choice/checks.md)

The [question](https://tlca.di.unito.it/opltlca/problem17.pdf)
asks for Mendler's recursive types. We used the [source rule](../sources/mendler.md)
and the [project interpretation](../research/problem.md).
Both H and F are positive in their argument. For H the occurrence
crosses two arrow domains. For F the recursive argument is the
second input of a handler in an arrow domain. The reductions
[C100](../research/claims/C100.md) and [C125](../research/claims/C125.md)
use the given constructor, a closed finite carrier, a typed recursor
and its full law on open terms. They give the respective splits.
We use these implications in that direction only.

## Quantifiers and substitutions

The extra world admits a smaller choice at each nonempty label,
so each early choice must also be legal later. This is the purpose
of `remains`. The empty set of labels admits the interpretation of
every compound type with its actual early and later parts. A
variable may keep nonempty labels. The tests for arrows and
universals retain their later requirements even if the early
antecedent or set of choices is empty. The trace argument uses
typing in both directions and typing of the extra encoder rows
with empty input. It only needs one trace at the specified input.
[C117](../research/claims/C117.md) supplies it independently of all
policy pairs when there is an open split.

In [Support](../formal/FrontierResearch/EarlierChoice/Support.lean),
a certificate is relative to p. Its conclusion is required on
unions with matching q. In [Diagonal](../formal/FrontierResearch/EarlierChoice/Diagonal.lean)
the code stores the selected views too. Otherwise equality of two
records could compare answers to different questions. Countability
applies to addresses, including worlds and tokens. It does not apply
to the set of views.

[Core](../formal/FrontierResearch/EarlierChoice/Core.lean) defines
K by certificates of pointwise inclusion in each admissible Y.
The joint inclusion uses countably many such conclusions. The
step argument then proves that K itself meets the step premises.
For M the choice of X is fixed before applying the certificate for
that instance. The argument also covers the old star implications.
[Small](../formal/FrontierResearch/EarlierChoice/Small.lean) requires
coherence of the later step when the initial assignment changes.
Both J and M have it by definition. Its fixed false answer case
uses the separate demand with Y fixed, since the unrestricted case
does not give that conclusion. The hypothesis of success on the
star for every policy is essential to rebuilding the outer arrow.

## Inputs and controls

The initial approach to constructing a star observation at M
directly did not establish the reverse implication. Instead
[Retract](../formal/FrontierResearch/EarlierChoice/Retract.lean)
types both maps and checks the composite on an open J variable.
It uses a bounded conversion certificate followed by explicit η
steps. It needs no completeness of normalization. The C124 signal
transfers from J to M. Using label 1 twice in the package makes
the test depend only on this later signal.

The quantified input in [storage](../formal/FrontierResearch/EarlierChoice/Result.lean)
precedes every r and decoder. The separate assertion about private
outputs is existential for each web and input. It provides no
decoder. [Obstruction](../formal/FrontierResearch/EarlierChoice/Obstruction.lean)
allows any finite bag of requests supplied individually by typed
maps, with the stated singleton payload. Its fixed X contains just
the selected token at every world. Requests with even one other
argument impose no early condition at X. For the remaining requests
typing at the star gives the uniform later hypothesis, and typing
at the predecessor on a disjoint pair gives the premise to certify.
This argument cannot be applied to arbitrary output shapes.

For F, [challenge](../formal/FrontierResearch/EarlierChoice/Necessary.lean)
uses one pair of programs. The second input may depend on the first
trace, but both traces are chosen before the policies. The gate
with inner label 2 fails for the initial answer L. Its later success
comes from the independent choice admitting just y. The H version
needs the separate star signal hypothesis. Two F layers, or a
package around J or M, can already pass the new necessary test.
The review establishes no exclusion for all finite carriers, no
general exclusion for arbitrary constructors at the package and
no converse from a semantic test to a System F program.
