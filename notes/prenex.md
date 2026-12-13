# An arbitrary prefix on the input

13 December 2026 · 17-Q · A017 · base 4db9e49 · proof outline

Keep the target of [the six-input argument](six.md), now with an arbitrary closed prenex N. All quantifiers of N precede a simple type made from its variables and arrows. At every tag admit equality in the five protected positions in addition to total. Keep all candidates at zero and the optional balance test at 3. The earlier single-binder calculation used the fact that smaller tests on N were unchanged. A direct extension is false.

For instance take N = ∀B. ∀C. C → B. Guard on the omitted private tag at C, then return the constant ground value. In the reduced test this is always bottom. In the full test choose B at zero with the all-bottom candidate. Use total at the private tag for C and apply to bottom. The result fails. Occurrence of both quantified variables does not prevent this example.

Instead, start with a full test on N. It still holds after deleting any tag choices because every binder is in the prefix and no binder remains inside the matrix. Prove this by following the same prefix of allowed pairs. For arbitrary input assignments use agreement at the indices bound so far. Closedness makes the initial agreement condition vacuous. The reduced relation on N may be larger. Hence a function passing the reduced test on the retained tags passes on those tags for the original N arguments. The omission argument gives a callback on those inputs, hence one on all functions passing the reduced test. The same direction handles removal of the balance choice.

To copy a protected component, fix the entire tuple of tags. Give all prefix variables the protected equality test. The matrix then requires equality of the protected values by arrow extensionality. Therefore after copying, every test at this tag tuple sees the same matrix inputs, whatever its candidate choices. Tag choices and candidate choices may be repeated or shadow earlier variables. This proof uses no bound on the number of rows.

Use the unchanged [comparison](six.md) at the full group of arguments. The exceptional input remains legal at the extra equality choices, including on ordinary private tags. The full exposing callback still evaluates at bottom. Check the reader's counterexample, a numeral argument and the interpretation of captured indices. No arbitrary nested arrow-domain quantification is inferred.
