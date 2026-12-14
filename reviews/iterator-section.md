# Review of the iterator simulation

14 December 2026 · 17-ARBITRARY · [C102](../research/claims/C102.md) · [Checks](../results/arbitrary-carrier/checks.md)

I read the statements and dependencies against the two open Joint equations. A second reader checked the section, encoder, simulation and two-choice obstruction and then the singleton example and final exports on parent 3053802 with the working-tree additions. That review used no builds. No external review. No outstanding defect identified.

* The reordering of runI, the open section equation on a variable, and the typing of both maps are essential. This is the iterator used with the actual recovery package. Its original constructor is distinct from the new encoder.
* For the union test the policy must cover the operands of e and π. The encoder contains η. The reverse direction uses strictness derived from πη and monotonicity, followed by the **same** iterator at both levels. No extra hypothesis that a menu has a member, or that the two tags differ, occurs.
* For decoder exclusion the width may also depend on d. For the two simultaneous failures it suffices to choose one width large enough for the simulation. The menus differ, and so do the two semantic first maps. The two-choice counterexample uses different choices at different answers.
* The singleton example works for arbitrary answer predicates, including those that are not upward closed. A ground hit at the least call makes that call greatest, forcing equality by monotonicity. Otherwise the projected first map is constantly bottom, again giving equality by graph η. Separately, a greatest handler passes at O for the predicate consisting of bottom and greatest, yet the observed code lies outside this predicate.
* All these statements quantify over closed graphs where required. Neither counterexample requires a definable System F witness for its test input. Neither excludes another encoder. The Boolean iterator has a different functor.

The proof does not modify C097, C100 or C101. It isolates a limitation of using the union observation alone.
