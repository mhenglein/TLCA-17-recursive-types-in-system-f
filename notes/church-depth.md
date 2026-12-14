# Can the same two programs carry every finite package test?

17-RIGID · 14 December 2026 · [Issue 108](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/108#issuecomment-7715588046) · [C151](../research/claims/C151.md) · Base 367243f983145fd9d78825b05d7e5f169290a350

## Plan before implementation

For D(X) = F(N(X)), suppose an open split D(R) ≤ R. Choose
the actual encoder and decoder and one trace for every observation.
Start at the F sample, which ignores N(R). Read it at R, form a new
N(R) fork with that result in each of its two maps, put the F
observation around it, then use the same trace selection again.
This produces every depth required by C151. Can fixed typed programs
already realize this family even if a split is not assumed?

Try R = ∀Y.(D(Y)→Y)→Y with its Church constructor and the decoder
folding with D of the constructor. Check actual typing. The decoder
after the encoder should act like D of the reverse composite on
the inputs. Test the sample first. In the next fork count both
calls and the total inherited demands, checking the exact singleton
requests in both directions. Stop if these add unintended demands,
if the maps do not carry the sample, or if they fail at a later
level. Reuse the [finite tree method](family-prices.md), checking
the changed variance and carrier.

For a positive result prove by induction that the same two closed
programs send every such input to a token at R with the exact
inverse trace. Verify rigidity, the empty result path and all
depth verdicts using those traces on those inputs. Compare to
the analogous requirement on a hypothetical actual split and
isolate the extra use a general impossibility proof would need.
In particular, equality on this family alone gives no equation on
an arbitrary free variable. Recheck the source rule, ask for an
independent read, audit all declarations, replay and reproduce.

## Stronger test before inverting the encoder

The selected sequence has a second input at every fork. A split
could try a different output. Test the [same constructor with any
decoder](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/108#issuecomment-7715996123).
There is a free choice of the last return address. Indeed `putAt`
already works at every address. The part that should be determined
is the *rest* of the output.

Invert the action with one event for each child. Charge the original
child itself, then read its type demand and term demand separately
and add these over the finite bag. The child fixes the result of
extracting it. Codomains and binders keep the direction of this
property. Each domain reverses the direction after lifting the
property to bags. Check all four reversals. For the outermost
application, one input should force exactly one argument request.
Stop if an additional demand or another choice survives that calculation.
If it succeeds, vary the input while preserving both totals and keeping
the last return address fixed. Check whether every trace sequence fails
uniqueness, including those with different decoders. This test depends
on the actual encoder syntax. It leaves arbitrary constructors open.
