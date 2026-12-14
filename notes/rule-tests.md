# Rule systems at one positive body

14 December 2026 · [Issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106#issuecomment-7705360433) · Main `ba6946c62218a08819a0ed4b24407d47b4afc8ae`

## Route before formalization

Use H(U) = ∀A.(∀X.(X→U)→(X→A)→(∀Z.Z→X)→A)→A.
Assume the full open computation of [C100](../research/claims/C100.md)
at an arbitrary closed finite N. Make a family of graph inputs that is fixed
before any choice of rules or of predicates at one fresh type label b.

One rule has a conclusion s, a set of child states and a set of external
values. States and values are closed graphs. At b allow one candidate per
rule. Besides bottom it has the header of its conclusion and one message
for each premise. An input at s uses the request of C100 with a reader
constantly sending the header of s. Its first map sends a child t to
the encoded state g(t), and a value v to v. The other map is bottom.
Solve g(s) = C(request at s) by the graph limit construction. Supply a
graph recovering s from g(s) using the exact open step.

Check whether g(s) passes N exactly for the least set of states closed
under all the rules whose external values pass N. One direction follows
from typing C. For the other, take all states outside any proposed closed
set at once. A single [C070](../research/claims/C070.md) omission should
give a rule whose children are in the set and whose external values pass.
The latter uses the identity, even when there is just one external value.
No scheduling, finiteness, syntax or computability condition on rules.

Test arbitrary monotone operators, cycles with no seed, and a genuine
iterator on inputs with and without external premises. Investigate whether
the identity requirement forces a contradiction for a finite type. Report
which steps use an input tested at its actual type, which use arbitrary
closed graph inputs, and what the proof establishes beyond the
[countable test](../research/claims/C109.md).
