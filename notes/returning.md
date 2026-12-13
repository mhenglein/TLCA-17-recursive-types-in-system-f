# When a universal returns its own variable

13 December 2026 · 17-J · base 4c54d46 · ordinary proof

Follow arrow results and universal bodies to the result variable. For each binder ∀X.U, check whether U ends in this occurrence of X. Count spine binders for which the answer is no. In de Bruijn syntax a binder intervening on the path increases the target index by one. P(T) adds one to the count because its binder is fresh.

Use the four-coordinate model, admitting every relation at the default tag and only the total relation at private tags. If the answer to the test above is yes, every private instance succeeds automatically. Indeed the result variable has the total relation regardless of intervening arguments and choices for other binders.

Shrink the set of private tags. Prove simultaneously that membership persists for types with only returning negative binders, and reflects for types with only returning positive binders. The condition refers to binders of the specified sign. Arrows interchange the signs in a domain. A missing positive test in the reflection direction succeeds automatically by the result observation.

Assume that each positive binder off the spine of T returns its own variable. Any full failure at T persists with at most the counted number of private tags. At an arrow use the same failed input and the variance lemma. At a returning binder a failure necessarily used the default tag. Otherwise retain the actual tag.

On the spine of P(T) ask for a distinct private tag at each counted binder and ignore all other arguments. End with the ground token. Failure requires all those tags. It occurs with the default candidates at the final variable restricted to bottom, using the default tag at every returning binder and total at each private instance. The encoder then passes over all smaller sets and hence over all tags. The decoder contradicts failure. The input is semantic and need not be a term.
