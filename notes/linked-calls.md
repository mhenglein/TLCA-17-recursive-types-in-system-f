# Linking a carrier match to a later argument

## Plan before implementation

Start with a failed test of the value of the constructor applied to bottom.
Use an arbitrary closed carrier and the full open Mendler equation.
Follow a neutral function until an unsafe type application prevents the
ordinary typing argument. Pick a fresh test type after fixing the assignments
at a later application. Test just its argument with the two interpretations
from BoundArguments. In this way a polymorphic call in a sibling argument
cannot repair the failure.

For a closed result, follow arrows and quantifiers down to the binder of
the result variable. Put the single-tag test at that binder. A compound
operand ending in its own bound variable should inherit this test after
substitution. Account separately for an operand ending in a free variable,
and for proper matches in the recursor.

Check the new condition on the C032 example and on separated calls. Then
test whether the argument can be repeated on a smaller term. Keep that
question separate from the necessary condition. Use the existing checked
Form premise throughout.
