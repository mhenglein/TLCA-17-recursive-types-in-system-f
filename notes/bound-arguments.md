# Type arguments inside a constructor

14 December 2026 · 17-RIGID · [issue 106](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/106) · base fb6385c68fda855f55f106c39b45576b3e530153

## Route before implementation

[C032](../research/claims/C032.md) found a mixed binder where restricting one unused tag at a time fails to preserve a constructor test. Keep the original large test for every external input. Use a different test on the syntax of the constructor. Given a constructor in long normal form, mark exactly the type variables bound after descending into a term argument of a neutral term. Can the full computation force one of these marked variables to appear by itself as an instantiation operand? Look for a positive occurrence of the instantiated variable in the body being used. Allow proper matches in the constructor. Retain the separate proper-match alternative of [C031](../research/claims/C031.md) in the recursor.

Choose the private label i after testing the constructor's outer sequence of lambdas. In arguments of neutral terms use the large menu at positive binders and the menu restricted at i at negative binders. Use the opposite signs for the neutral heads. Prove that the two readings bound the ordinary reading from opposite sides. An actual type operand should admit a single predicate between its two readings. For a compound matching the carrier use the weaker reading, which accepts the spike at i. A variable can name i only if bound inside an argument. Check whether a purely negative use permits substituting total there. At a variable result the readings coincide, so a neutral head can return a normal answer.

Test the exact place where C032's example uses its new variable. Change just that part of the constructor and test the exclusion on the same mixed type with a real typed recursor. No assumption of automatic normalization or generation of long forms belongs in the formal statement.
