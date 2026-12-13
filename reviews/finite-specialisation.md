# Reader and schedule review

13 December 2026, #62, proof revision 4874bcf.

An independent read-only code reviewer inspected Check and Reader against
SystemF. No defect found. The checker proves Has directly, both flags use
the same carrier in both directions, and the variable is open. The proof
expands arrow arguments as well as results. Both sorts of η are justified
by the existing constructors. This checks conversion, not normalization
or a finite interpretation. See the [axiom and replay record](../results/finite-specialisation/README.md).

Author cross-check of the other conclusions. The finite enumeration
in noPair needs coverage and no duplicates. The additional point is
outside the fixed row by the first projection. Row injectivity uses
the second. The obstruction theorem needs recovery only on the selected
inputs. noSchedule assumes the edge for each retained entry. The proof
of that premise for direct projection comes from the first head call
and is outside Lean. In particular a single trace is not an infinite
reduction. Separation uses FiniteSelectors.noRule with unconstrained
constructor input and step body. Algebra.Law really passes the recursive
call and an identity cast to the open step. The two-map equation alone
does not supply this call.

## Follow-up on the joint constructor

Two independent read-only reviews of the follow-up considered the
fixed-constructor argument. They did not certify a fully formal theorem.
The first confirmed the joint terms, the changed constructor and the
scope of noPrefix. Both asked for the precise simulation, freshness
and η tests. The author addressed these in the ordinary proof and
the checks below. The strengthened presentation has not had a second
independent sign-off.

1. Each opening extends a well-formed outer type context by Xᵢ and
   the term context by eᵢ:Xᵢ→N and bᵢ:P Xᵢ. Thus n:Xᵢ gives
   (eᵢ n)[A] h:A, then g (...) : B, exactly the domain required
   at k[Xᵢ]. The two simultaneous substitutions preserve typing
   since id_N and λo:O.o[N] have the required specialized map types
   and p and ΛZ.λz:Z.w have the required payload types. The latter
   reading substitutes ΛZ.λz:Z.w[N] for the original p. In particular
   the input of cold is w:O. Only the initial whole term needs to be
   the cold application. Later calls may have different functions.
2. An opening takes place at the head of a complete expression in
   an eigenvariable context, meaning that its free variables are
   fixed parameters. This is not normalization under a binder that
   may subsequently receive an argument. A later type β step replaces
   only a bound variable of a redex. By renaming that variable away
   from the current context it fixes every free type in Aᵢ. Copies
   made by substitution are weakened without capture. An inspection
   under fresh probes is local to that branch and never exports a new
   free variable back into the recursive argument. Thus Aᵢ can depend
   on earlier parameters, never on the later D. Replacing Xᵢ by the
   closed N cannot introduce D either.
3. The two readings do not generally have matching heads. For example
   bᵢ[Z] z becomes p[Z] z in one and w in the other. The proof uses
   only the forced heads s, x and the fresh variables of the η tree
   of d. A bᵢ or p base would give p with a neutral spine in reading
   one, contradicting each of those comparisons. The other reading
   may change the discarded payload arbitrarily. No claim about its
   head is used.
4. At U=N the η test on d is a separate induction in the note.
   At each node the entire neutral prefix in the long identity tree
   uses types over the fresh variables alone. Even a boundary opened
   inside the test would need a prefix of type Xᵢ. Its first-reading
   image N is closed, whereas every such prefix in the H D tree has
   a free parameter. Equivalently compare the actual symbolic types
   using the rigidity of fresh variable arguments. Marked expressions
   erased while reducing that test need no corresponding η expansion.
   This proves identity in reading two by fresh introductions, not by
   reflecting equality through a specialization.
5. The simulation section makes the direction explicit. Arbitrary raw
   η steps are used only through first-reading untyped equality. There
   is no assertion of identical reduction sequences after changing a
   payload. The probe calculation uses the literal map, the entire
   recursive argument and a fresh constructor at each stage.

The relative equation was checked separately at free U. It supplies
no witness for the extra retraction. In particular interpreting d as
a decoder just for reader inputs would change the type of its domain.

## Target carrier review

Independent read-only review of the target argument agreed on the
mutual-retract criterion and the separate iterated examples. Two
corrections to the review sketch are important. For f:B→C the action
is T(B)→T(C), since the supplied step consumes maps to C. It is the
handler transformation that runs backwards. Also the two initial
carriers differ. Neither reader theorem alone gives both retracts at
a common carrier. The proof in the note uses separate towers.

Author readback at a68bc5d. The run wrapper uses d only, with y:U.
The new make applies e to a package that instantiates k at U and
passes the actual R, not an independent function variable. law uses
Conv.replace on the inverse at the package and checks the exact
Algebra.Law syntax. The closed typing proofs justify weakening and
substitution under the two fresh assumptions. The Lean applications
exclude the C045 class and both local carriers. The mutual closure and
iteration proof are ordinary arguments. No arbitrary-carrier conclusion
follows from inspecting these examples.
