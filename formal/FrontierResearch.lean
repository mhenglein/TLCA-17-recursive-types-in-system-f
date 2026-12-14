import FrontierResearch.KeyChanges.Greatest
import FrontierResearch.LocalCharges.Results
import FrontierResearch.MarkerChanges.Results
import FrontierResearch.ProperArguments.Results
import FrontierResearch.ChildChoices.Results
import FrontierResearch.TraceSubsets.Results
import FrontierResearch.SuccessorStep.Results
import FrontierResearch.FiniteExceptions.Controls
import FrontierResearch.EmptyPath.Results
import FrontierResearch.NestedChoices.Controls
import FrontierResearch.ChoiceUnions.Results
import FrontierResearch.BinderPrices.Results
import FrontierResearch.PairedTraces.Survive
import FrontierResearch.AddressPrices.Results
import FrontierResearch.TraceRelabeling.Result
import FrontierResearch.ChargedTests.Result
import FrontierResearch.MarkedObservations.Result
import FrontierResearch.ExactResources.Results
import FrontierResearch.FiniteObservations.Controls
import FrontierResearch.ReplacementValues.Result
import FrontierResearch.CapturedIdentity.Result
import FrontierResearch.ErasedArguments.Controls
import FrontierResearch.SwappedModels.Readers
import FrontierResearch.HiddenRefinement.Controls
import FrontierResearch.SimultaneousRetractions.Exclusion
import FrontierResearch.LimitChoices.Readers
import FrontierResearch.PredicateChoices.Controls
import FrontierResearch.MenuDiagonal.Gap
import FrontierResearch.HiddenChoices.Escape
import FrontierResearch.ContinuumRequests.Field
import FrontierResearch.IteratorSection.Controls
import FrontierResearch.LayerRecovery.Signal
import FrontierResearch.StagedRequests.Controls
import FrontierResearch.PositiveRequests.Controls
import FrontierResearch.CarrierAmplification.Controls
import FrontierResearch.ArbitraryCarrier.Limit
import FrontierResearch.PairedRange.Controls
import FrontierResearch.PairLaw.Control
import FrontierResearch.FilteredPairs.Admission
import FrontierResearch.SubstitutedReply.Controls
import FrontierResearch.OpenPayload.Controls
import FrontierResearch.DelayedInput.Controls
import FrontierResearch.RestrictedStep.Controls
import FrontierResearch.ActualAnswers.Controls
import FrontierResearch.SelectedAnswers.Controls
import FrontierResearch.LiteralTest.Control
import FrontierResearch.CombinedCalls.Admission
import FrontierResearch.AllPredicates.Control
import FrontierResearch.BottomChild.Control
import FrontierResearch.PairedProbes.Control
import FrontierResearch.FixedPrefix.Separation
import FrontierResearch.Cofinal.Control
import FrontierResearch.ReplyArguments.Necessary
import FrontierResearch.ReplyFinite.Combined
import FrontierResearch.ReplyFunctions.Examples
import FrontierResearch.ReplyRange.Boundary
import FrontierResearch.Layered.Exclusion
import FrontierResearch.ExactStep.Samples
import FrontierResearch.FreshField.Calls
import FrontierResearch.LivePackage.Samples
import FrontierResearch.HandlerProbes.Exclusion
import FrontierResearch.SharedIteration.Quantified
import FrontierResearch.SharedIteration.Probes
import FrontierResearch.OffSpine.Plans
import FrontierResearch.BooleanPairing.Head.Law
import FrontierResearch.ChildTransform.ReaderFamily
import FrontierResearch.FiniteSpecialisation.AtTarget
import FrontierResearch.FiniteSpecialisation.Descent
import FrontierResearch.OffSpine.ArityLaw
import FrontierResearch.OffSpine.Majority
import FrontierResearch.OpenResidual.Shadow
import FrontierResearch.PolymorphicMatching.MixedBoundary
import FrontierResearch.UnsafeGuard.Endo
import FrontierResearch.SelectorReader.Control
import FrontierResearch.SharedIteration.Towers
import FrontierResearch.BooleanPairing.Unroll
import FrontierResearch.PolymorphicMatching.Orbit
import FrontierResearch.OpenResidual.Height
import FrontierResearch.OpenResidual.Observed
import FrontierResearch.SelectorArrows.Control
import FrontierResearch.OffSpine.Rebuild
import FrontierResearch.OffSpine.TwoEnds
import FrontierResearch.UnsafeGuard.Blocks
import FrontierResearch.UnsafeGuard.Shared
import FrontierResearch.UnsafeGuard.Functional
import FrontierResearch.UnsafeGuard.Quantified
import FrontierResearch.Mutual.Consequences
import FrontierResearch.Mutual.Readers
import FrontierResearch.FiniteSelectors.Control
import FrontierResearch.ChildTransform.DirectCall
import FrontierResearch.MixedSelectors.Inhabited
import FrontierResearch.ChildTransform.Head
import FrontierResearch.NegChoices.Control
import FrontierResearch.SelectorUnions.Control
import FrontierResearch.ProperSubtree.Control
import FrontierResearch.PositiveEncoding.Relay
import FrontierResearch.Arrays.Control
import FrontierResearch.Growth.Control
import FrontierResearch.Rows.Unary
import FrontierResearch.Finite.Exclusion
import FrontierResearch.Joins.Failure
import FrontierResearch.Probes.Control
import FrontierResearch.Diagonal.Pattern
import FrontierResearch.Interaction.Control
import FrontierResearch.Hidden.Control
import FrontierResearch.Tower.Control
import FrontierResearch.Packing.Control
import FrontierResearch.Axes.Example
import FrontierResearch.Scott.Control
import FrontierResearch.Continuation.Example
import FrontierResearch.Markers.Example
import FrontierResearch.Positions.Bound
import FrontierResearch.Stream.Church
import FrontierResearch.MIterator.Example
import FrontierResearch.Height.Head
import FrontierResearch.Halving.Bound
import FrontierResearch.Rectangles.Bound
import FrontierResearch.Algebra.Typing
import FrontierResearch.Algebra.Controls
import FrontierResearch.Instances.Controls
import FrontierResearch.Six.Missing
import FrontierResearch.Fibre.Bound
import FrontierResearch.Truth.Recursor
import FrontierResearch.Chain.Compose
import FrontierResearch.Tuples.Bound
import FrontierResearch.Returning.Bound
import FrontierResearch.Binder.Bound
import FrontierResearch.Worlds.Callback
import FrontierResearch.Tags.Boundary
import FrontierResearch.Mendler
import FrontierResearch.Tags.Bound
import FrontierResearch.Split
import FrontierResearch.Model
import FrontierResearch.Erase

/-! Named results and controls. The final section supplies closed witnesses
to the local tests and separates these from the full recursion rule. -/
namespace FrontierResearch
open F17 F17.Tm

theorem separation : ¬ Pure.Conv (.var 0) (.var 1) := Pure.Model.distinct

theorem constant_test_fails (t : Ty) : ¬ LeftInv (K t) (E t) :=
  fun h => separation (collision (collapse h))

theorem proper_split {n t c d} (h : Embeds n (P t) t c d) :
    Embeds n t t (S t c) (L t d) ∧ ¬ LeftInv (S t c) (L t d) :=
  ⟨selfEmbedding h, fun e => constant_test_fails t (cancelOuter h e)⟩

theorem reverse_control {n t} (h : Ty.ok n t) :
    Embeds n t (P t) (K t) (E t) := reverseEmbedding h

theorem identity_control {n t} (h : Ty.ok n t) :
    Embeds n t t (lam t (var 0)) (lam t (var 0)) := by
  have m : Has n [] (lam t (var 0)) (.arr t t) := .lam h (.var rfl)
  exact ⟨h,h,m,m,(Conv.beta t (var 0) _).trans (Conv.beta t (var 0) (var 0))⟩

/-- Substituting a free type below a quantifier must avoid capture. -/
theorem capture_control :
    Ty.put 0 (.var 0) (.all (.arr (.var 1) (.var 0))) =
      .all (.arr (.var 1) (.var 0)) := rfl

theorem negative_control : ¬ Conv (var 0) (var 1) :=
  fun h => separation (erase_conv h)

/-- The off-spine restriction is on the carrier alone. -/
theorem carrier_bound {n t c d} (p : Tags.eligible t) : ¬ Embeds n (P t) t c d :=
  Tags.noEmbedding p

theorem boundary_controls :
    Tags.eligible (.all (.arr I (.var 0))) ∧
    ¬ Tags.eligible (.arr (.arr I (.var 0)) (.var 0)) :=
  ⟨Tags.negativeArgument, Tags.nestedBoundary⟩

/-- A single open instance of the Mendler equation. The right side
    contains the genuine identity and recursive call, not the input alone. -/
theorem mendler_bound {n t r c} (ht : Ty.ok n t)
    (hr : Has n [] r (RType t)) (hc : Has n [] c (.arr (P t) t))
    (law : Conv
      (app (app (inst r (P t)) (mendlerStep t)) (app c (var 0)))
      (app (app (app (inst (mendlerStep t) t) (inst ident t))
        (app (inst r (P t)) (mendlerStep t))) (var 0))) :
    ¬ Tags.eligible t ∧
      ∃ s l, Embeds n t t s l ∧ ¬ LeftInv s l := by
  have h := mendler_embedding ht hr hc law
  exact ⟨fun p => carrier_bound p h, _, _, proper_split h⟩

open Tags Tags.Boundary

theorem support_counterexample :
    count carrier = 0 ∧ Pure.Model.Closed (absD feed) ∧
    holds codes onlyZero carrier initial (absD feed) ∧
    ¬ holds codes allTags carrier initial (absD feed) := counterexample

theorem callback_bound {n k c d} (negative : Stages.polarity false 0 k) :
    ¬ Embeds n (P (Stages.box k)) (Stages.box k) c d :=
  Stages.exclude negative

theorem callback_controls :
    (∀ n c d, ¬ Embeds n (P carrier) carrier c d) ∧
    ¬ Stages.polarity false 0 (P (.var 0)) :=
  ⟨fun _ _ _ => Stages.noCallback,Stages.limit⟩

theorem square_bound {n c d} :
    ¬ Embeds n (P (Stages.box (P (.var 0)))) (Stages.box (P (.var 0))) c d :=
  Square.exclude

theorem square_controls :
    (∀ i, Square.holds (Square.anyAt (Square.part i)) (P Square.carrier) Square.answers Square.witness) ∧
    ¬ Square.holds (Square.anyAt Square.full) (P Square.carrier) Square.answers Square.witness :=
  ⟨Square.little,Square.fails⟩

theorem bound_callback {n c d} :
    ¬ Embeds n (P (.all (Stages.box (P (.var 0))))) (.all (Stages.box (P (.var 0)))) c d :=
  Square.noBoundBox

theorem bound_controls :
    Square.holds (Square.tests Square.three False) (P Square.boundBox) Square.answers Square.probe ∧
    ¬ Square.holds (Square.tests Square.three True) (P Square.boundBox) Square.answers Square.probe :=
  ⟨Square.safe (fun _ e => False.elim e),Square.unsafeFull⟩

theorem returning_bound {n t c d} (p : Returning.eligible t) :
    ¬ Embeds n (P t) t c d :=
  Returning.exclude p

theorem returning_controls :
    Returning.eligible (.all (Stages.box I)) ∧
    ¬ Returning.eligible Square.boundBox ∧
    Returning.endsAt 0 (.all (.var 1)) = true ∧
    Returning.endsAt 0 (.all (.var 0)) = false ∧
    Returning.cost (.all (Stages.box I)) = 0 ∧
    Returning.cost (P (.all (Stages.box I))) = 1 := by
  simp [Returning.eligible,Returning.vary,Returning.endsAt,Returning.cost,
    Square.boundBox,Square.carrier,Square.A,Stages.box,I,P,Ty.liftAt]

theorem tuple_bound {m n c d} :
    ¬ Embeds m (P (Words.carrier n)) (Words.carrier n) c d :=
  Words.exclude

theorem tuple_controls (n) :
    Square.holds (Square.tests Words.all False) (P (Words.carrier n)) Square.answers (Words.probe n) ∧
    ¬ Square.holds (Square.tests Words.all True) (P (Words.carrier n)) Square.answers (Words.probe n) ∧
    Words.carrier 1 = Square.boundBox ∧ Words.below [0,4,4] [5,4,4] ∧
    ¬ Words.below [4,5] [5,4] :=
  ⟨Words.safe (fun _ e => False.elim e),Words.unsafeFull n,rfl,
    by simp [Words.below],by simp [Words.below]⟩

theorem mendler_restrictions {m t r c} (ht : Ty.ok m t)
    (hr : Has m [] r (RType t)) (hc : Has m [] c (.arr (P t) t))
    (law : Conv
      (app (app (inst r (P t)) (mendlerStep t)) (app c (var 0)))
      (app (app (app (inst (mendlerStep t) t) (inst ident t))
        (app (inst r (P t)) (mendlerStep t))) (var 0))) :
    ¬ Returning.eligible t ∧ (∀ n, t ≠ Words.carrier n) ∧
    (∀ k, Stages.polarity false 0 k → t ≠ Stages.box k) ∧ t ≠ Square.carrier := by
  have h := mendler_embedding ht hr hc law
  refine ⟨fun p => returning_bound p h,?_,?_,?_⟩
  · intro n e; subst t; exact tuple_bound h
  · intro k p e; subst t; exact callback_bound p h
  · intro e; subst t; exact Square.exclude h

theorem composition_obstruction (is : List Nat) :
    Square.good (F17.Chain.chain is) ∧
    F17.Chain.passes Tags.allTags (F17.Chain.chain is) ∧
    ∀ W, F17.Chain.passes W (F17.Chain.chain is) → ∀ n, n+1 ∈ is → W (n+1) :=
  ⟨F17.Chain.valid is,F17.Chain.full is,fun _ h _ m => F17.Chain.requiresAll h m⟩

theorem recursor_false {n t r} (hr : Has n [] r (RType t)) :
    ∀ σ, ¬ Truth.means t σ := Truth.impossible hr

theorem recursor_uninhabited {n t r m a} (hr : Has n [] r (RType t)) :
    ¬ Has m [] a t := Truth.uninhabited hr

theorem truth_controls {n r} :
    (∀ σ, Truth.means Truth.functionBox σ) ∧
    (∀ i σ, ¬ Truth.means (Words.carrier i) σ) ∧
    ¬ Has n [] r (RType Truth.functionBox) :=
  ⟨Truth.functionTrue,Truth.wordsFalse,fun h =>
    recursor_false h (fun _ => True) (Truth.functionTrue _)⟩

/-- Any order of arrows and P, with free type parameters allowed. -/
theorem finite_body {n t c d} (p : Fibre.Body t) :
    ¬ Embeds n (P t) t c d := Fibre.bodyBound p

/-- A single answer binder around such a body. -/
theorem finite_answer {n t c d} (p : Fibre.Body t) (r : Returning.endsAt 0 t = true) :
    ¬ Embeds n (P (.all t)) (.all t) c d := Fibre.allBound p r

theorem finite_controls {n c d} :
    ¬ Embeds n (P Truth.functionBox) Truth.functionBox c d ∧
    ¬ Embeds n (P (Fibre.callback Fibre.inner)) (Fibre.callback Fibre.inner) c d ∧
    (∀ σ, ¬ Truth.means (Fibre.callback Fibre.inner) σ) ∧
    ¬ Returning.eligible (Fibre.callback Fibre.inner) := by
  refine ⟨Fibre.callbackBound (.arr (.var 0) (.var 0)),
    Fibre.callbackBound (.arr (.arr (.var 0) (.var 0)) (.var 0)),?_,?_⟩
  · intro σ h
    apply h False
    intro p
    exact (Truth.poly _ _).mp p id
  · simp [Returning.eligible,Returning.vary,Returning.endsAt,Fibre.callback,Fibre.inner,P,Ty.liftAt]

/-- The input may have an arbitrary closed prefix of quantifiers before its arrows. -/
theorem independent_argument {n s c d} (p : Six.Prenex s) (ok : s.ok 0) :
    ¬ Embeds n (P (Six.carrier s)) (Six.carrier s) c d :=
  Six.exclude p ok

theorem independent_controls {n c d} :
    (Six.carrier Six.natural).ok 0 ∧
    ¬ Embeds n (P (Six.carrier Six.natural)) (Six.carrier Six.natural) c d ∧
    ¬ Six.holds (Six.tests Square.three True) (P (Six.carrier Six.natural)) Six.env Six.probe ∧
    (∀ q, q ≤ 1 → Six.holds (Six.tests (Six.without q) True)
      (P (Six.carrier Six.natural)) Six.env Six.probe) :=
  ⟨Six.closedType Six.naturalOK,independent_argument Six.prenexNat Six.naturalOK,Six.fails _,
    fun _ _ => Six.safe _ (by unfold Six.without; omega)⟩

theorem numeral_rows :
    (∀ n, Pure.Model.Closed (Numerals.numeral n)) ∧
    (∀ i j, Numerals.R (Numerals.numeral i) (Numerals.numeral j) ↔ i = j) ∧
    ¬ Fibre.Few Numerals.R :=
  ⟨Numerals.countClosed,fun _ _ => ⟨Numerals.distinguish,fun e => e ▸ Numerals.self _⟩,
    Numerals.infiniteRows⟩

theorem strict_restriction {n c d} :
    (Six.carrier Six.exampleType).ok 0 ∧
    ¬ Embeds n (P (Six.carrier Six.exampleType)) (Six.carrier Six.exampleType) c d ∧
    Pure.Model.Closed Six.remote ∧
    Six.holds (Six.tests (Six.without 0) True) Six.exampleType Six.env (Six.diag Six.remote) ∧
    ¬ Six.holds (Six.tests Square.three True) Six.exampleType Six.env (Six.diag Six.remote) :=
  ⟨Six.closedType Six.exampleClosed,independent_argument Six.examplePrefix Six.exampleClosed,
    Six.remoteClosed,Six.passesLess,Six.failsMore⟩

/-- Every finite carrier is covered. The condition is on type applications
inside the two programs only. Each instantiation is a variable or a fixed
type from us with each bound variable used at a single polarity. -/
theorem instance_bound {n t c d us} (hc : Instances.uses us 0 c) (hd : Instances.uses us 0 d) :
    ¬ Embeds n (P t) t c d :=
  Instances.exclude hc hd

theorem instance_controls {n t} (h : Ty.ok n t) (us : List Ty) :
    (Embeds n t (P t) (K t) (Instances.readAt t) ∧
      Instances.uses [Instances.unitTest] 0 (K t) ∧
      Instances.uses [Instances.unitTest] 0 (Instances.readAt t)) ∧
    Instances.accepts us 2 (.var 1) ∧
    Instances.accepts [P (.var 0)] 1 (P (.var 1)) ∧
    ¬ Instances.accepts us 1 (.arr (.var 0) (.var 0)) ∧
    ¬ Instances.accepts us 0 I :=
  ⟨Instances.reverse h,Instances.scope us⟩

theorem mixed_binder_changes :
    Square.good Instances.probe ∧
    Square.holds (Instances.table Instances.first) I Instances.start Instances.probe ∧
    ¬ Square.holds (Instances.table (Instances.tests [Instances.endo])) I
      Instances.start Instances.probe :=
  ⟨Fibre.goodTwo (Instances.askClosed _) (Instances.askClosed _),
    Instances.before,Instances.after⟩

/-- No finite list is assumed. A compound instantiation in one of
the terms must use a local type parameter or a mixed-sign binder. -/
theorem map_instance_required {n t c d} (h : Embeds n (P t) t c d) :
    Algebra.exception 0 c ∨ Algebra.exception 0 d :=
  Algebra.maps h

/-- The same conclusion on the two original programs. Here Y, g and x
are free in the open law, even when the type T is closed. -/
theorem recursor_instance_required {n t c r}
    (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t))
    (h : Algebra.Law t c r) :
    Algebra.exception 0 c ∨ Algebra.exception 0 r :=
  Algebra.programs hc hr h

theorem recursor_instance_control :
    Has 0 [] (Instances.readAt Instances.voidType) (.arr (P Instances.voidType) Instances.voidType) ∧
    Has 0 [] Algebra.trivialR (RType Instances.voidType) ∧
    Instances.uses [Instances.unitTest] 0 (Instances.readAt Instances.voidType) ∧
    Instances.uses [Instances.unitTest] 0 Algebra.trivialR ∧
    ¬ Algebra.Law Instances.voidType (Instances.readAt Instances.voidType) Algebra.trivialR :=
  Algebra.control

/-- Both sides of the rule in a fresh result context, with x at
term index zero and the step at index one. -/
theorem open_rule_typed {t c r n} (ht : Ty.ok n t)
    (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t)) :
    let u := t.liftAt 0
    Has (n+1) (Algebra.context u)
      (app (Algebra.foldAt r) (app (Algebra.under c) (var 0))) (.var 0) ∧
    Has (n+1) (Algebra.context u)
      (app (app (app (inst (var 1) u) (inst ident u)) (Algebra.foldAt r)) (var 0)) (.var 0) :=
  Algebra.bothTyped ht hc hr

/-- For every carrier there must be an application where both the
actual argument and the receiving binder fail the tests of C017. -/
theorem map_site_required {n t c d} (h : Embeds n (P t) t c d) :
    Rectangles.bad 0 n [] c ∨ Rectangles.bad 0 n [] d :=
  Rectangles.maps h

theorem recursor_site_required {n t c r}
    (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t))
    (h : Algebra.Law t c r) :
    Rectangles.bad 0 n [] c ∨ Rectangles.bad 0 n [] r :=
  Rectangles.programs hc hr h

theorem receiver_controls :
    (Has 0 [] Rectangles.localArrow (.all (.arr I (.arr Instances.endo Instances.endo))) ∧
      Algebra.exception 0 Rectangles.localArrow ∧ ¬ Rectangles.bad 0 0 [] Rectangles.localArrow) ∧
    Rectangles.receiver 2 (.arr (.var 0) (.arr (.var 0) (.var 0))) ∧
    Rectangles.receiver 1 (.all (.arr (.var 1) (.arr (.arr (.var 1) (.var 0)) (.var 1)))) ∧
    (∀ m, ¬ Rectangles.receiver m Six.numeral) ∧
    ¬ Square.holds (Rectangles.allow 1 Instances.first) I Instances.start Instances.probe :=
  ⟨Rectangles.localControl, Rectangles.twoInputs, Rectangles.inside, Rectangles.church,
    Rectangles.detects⟩

/-- The number of extra pairs is bounded. The choices of their
values range independently over the entire model. -/
theorem pair_family_finite {l} (ok : Instances.TableOK l) (m : Nat) (t : Ty) :
    Instances.ready (Square.interp (Rectangles.allow m l) t Instances.start) :=
  Rectangles.complete ok t (fun _ => Instances.readyLeast)

/-- A single closed type application. It passes in a policy admitting
all relations at the default tag. -/
theorem halving_controls :
    Has 0 [] Halving.test Halving.testType ∧
    Halving.TagsOK (Fibre.policy True) ∧
    Instances.Passes (Fibre.policy True) Halving.testType Halving.test :=
  ⟨Halving.typed,Halving.positive⟩

theorem halving_exact {W} (w : Halving.TagsOK W)
    (p : Instances.Passes W Halving.testType Halving.test) (i j : Nat) :
    Halving.pairRel W (Numerals.numeral i) (Numerals.numeral j) ↔ i = j :=
  Halving.exactOnCounts w p i j

theorem halving_infinite {W} (w : Halving.TagsOK W)
    (p : Instances.Passes W Halving.testType Halving.test) :
    ¬ Fibre.Few (Halving.pairRel W) :=
  Halving.infinite w p

theorem halving_fails {l} (ok : Instances.TableOK l) (m : Nat) :
    ¬ Instances.Passes (Rectangles.allow m l) Halving.testType Halving.test :=
  Halving.fails ok m

/-- No restriction on instantiation. Accessibility uses all semantic
predecessors, including those outside the typing predicate. -/
theorem constructor_descent {n t c r ξ ρ W z σ y}
    (hr : Has n [] r (RType t)) (law : Algebra.Law t c r)
    (g : Pure.Model.Valid ξ) (q : Pure.Model.Valid ρ)
    (w : W 0) (l : Tags.Allowed z W ξ)
    (hy : Pure.Model.Closed y) (ok : Tags.holds z W t σ y) :
    Acc (Height.below z W (Tags.val c ξ ρ)) y :=
  Height.accessible hr law g q w l hy ok

theorem constructor_chain {n t c r ξ ρ W z}
    (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t))
    (law : Algebra.Law t c r) (g : Pure.Model.Valid ξ) (q : Pure.Model.Valid ρ)
    (w : W 0) (l : Tags.Allowed z W ξ) (σ : Tags.Assignment) :
    let C := Tags.val c ξ ρ
    (∀ i, Pure.Model.Closed (Height.chain C i) ∧ Tags.holds z W t σ (Height.chain C i) ∧
      Height.sub (Height.chain C i) (Height.chain C (i+1)) ∧
      ¬ Height.sub (Height.chain C (i+1)) (Height.chain C i)) ∧
    ¬ ∃ y, Pure.Model.Closed y ∧ Tags.holds z W t σ y ∧ ∀ i, Height.sub (Height.chain C i) y :=
  Height.obstruction hc hr law g q w l σ

theorem constructor_live {n t c r ξ ρ} (hr : Has n [] r (RType t))
    (law : Algebra.Law t c r) (g : Pure.Model.Valid ξ) (q : Pure.Model.Valid ρ) :
    Tags.ap (Tags.val c ξ ρ) Tags.bot ≠ Tags.bot :=
  Height.live hr law g q

open Height.Iterator in
theorem iterator_descent_control :
    Has 0 [] introT (.arr (P T) T) ∧
    (∀ d, ¬ Embeds 0 (P T) T introT d) ∧
    (∀ z W, W 0 → ∀ σ y, Pure.Model.Closed y → Tags.holds z W T σ y →
      Acc (Height.below z W (Fibre.run introT Tags.bot)) y) :=
  Height.Iterator.control

open Height.Iterator in
theorem head_control :
    Has 0 [] introT (.arr (P T) T) ∧ Has 0 [] trial (RType T) ∧
    Conv (app (Algebra.foldAt trial) (app (Algebra.under introT) (var 0)))
      (callG (var 1) lastArg) ∧ ¬ Algebra.Law T introT trial :=
  ⟨Height.Iterator.typed,trialTyped,head,notLaw⟩

/-- Negative occurrences of ∀X.(X→B)→V with X negative in V.
Any number of uses are permitted, even under other qualifying binders. -/
theorem negative_step_bound {t n c d} (h : MIterator.Shape true t)
    (e : Returning.endsAt 0 t = true) : ¬ Embeds n (P (.all t)) (.all t) c d :=
  MIterator.exclude h e

/-- The first two type indices of f are the abstract type X and
the answer A. The embedding would still have to store P(T). -/
theorem mendler_iterator_bound {f n c d} (h : Fibre.Body f)
    (e : Instances.sign true 0 f) :
    ¬ Embeds n (P (MIterator.carrier f)) (MIterator.carrier f) c d :=
  MIterator.iterator h e

open MIterator in
theorem mendler_iterator_control :
    Has 0 [] wrap (.arr (P M) M) ∧
    Has 0 [] iter (.all (.arr alg (.arr M (.var 0)))) ∧
    Has 1 [P M,alg] (app use (app wrap (var 0))) (.var 0) ∧
    Has 1 [P M,alg] (app (app (inst (var 1) M) use) (var 0)) (.var 0) ∧
    Conv (app use (app wrap (var 0))) (app (app (inst (var 1) M) use) (var 0)) ∧
    (∀ n c d, ¬ Embeds n (P M) M c d) ∧
    (∀ n c d, ¬ Embeds n (P (carrier twice)) (carrier twice) c d) :=
  ⟨wrapTyped,iterTyped,sides.1,sides.2,equation,fun _ _ _ => noDecoder,fun _ _ _ => double⟩

open MIterator Square Fibre in
theorem inverse_image_limit :
    (∀ r, good r → holds MIterator.full (.var 0) free (act r (diag Tags.bot)) →
      holds MIterator.full (.var 0)
        (extendAt 0 (pre (test (.var 0) free) (r .a) (r .b)) free)
        (act (diag hi) r)) ∧
    ¬ (∀ c, holds MIterator.full badTail (extendAt 0 c free) (diag hi)) :=
  wrongTail

open MIterator Square Fibre in
theorem step_direction_limit :
    Shape false testStep ∧ good (guardAt 2 sample) ∧
    holds (policy False) testStep σ (guardAt 2 sample) ∧
    ¬ holds MIterator.full testStep σ (guardAt 2 sample) :=
  wrongDirection

open F17.Stream in
theorem case_embedding {n m z s h} (q : Case n m z s h) :
    Embeds 0 (P (box n)) (box m) (code n m z s) (decode n m h) :=
  Stream.split q

open F17.Stream in
theorem case_test {n z s h} (q : Case n n z s h) :
    Embeds 0 (P (box n)) (box n) (code n n z s) (decode n n h) ∧
    (∀ σ, ¬ Truth.means (box n) σ) :=
  ⟨Stream.split q, falseBox n⟩

open F17.Stream F17.Stream.Example in
theorem case_control :
    I ≠ M ∧ Has 0 [] ident I ∧ Case I M z s h ∧
    Has 0 [] (lam I (E O)) (Stream.seq I) ∧ Has 0 [] (lam M (E O)) (Stream.seq M) ∧
    Embeds 0 (P (box I)) (box M) (code I M z s) (decode I M h) :=
  ⟨by decide,.gen (.lam (Nat.zero_lt_succ _) (.var rfl)),caseData,constant okI,
    constant okM,Stream.split caseData⟩

open F17.Stream Pure.Model Tags in
theorem case_successor {n m z s h} (q : Case n m z s h) :
    (∀ x y, Closed x → Closed y → ap (Raw.value s) x = ap (Raw.value s) y → x = y) ∧
    ¬ Square.subsetD (ap (Raw.value s) bot) (Raw.value z) ∧
    ap (Raw.value s) bot ≠ bot :=
  ⟨fun _ _ => Raw.inject q,Raw.separate q,Raw.live q⟩

open F17.Stream.Church in
theorem church_successor_control :
    Has 0 [] next (.arr N N) ∧ ∀ z h, ¬ Stream.Case N N z next h :=
  ⟨typed,fun _ _ => impossible⟩

theorem no_body_case {t} (p : Fibre.Body t) (a : Returning.endsAt 0 t = true) :
    ∀ z s h, ¬ Stream.Case (.all t) (.all t) z s h :=
  fun _ _ _ => Positions.impossible p a

open F17.Stream.Church in
theorem no_church_case : ∀ z s h, ¬ Stream.Case N N z s h :=
  fun _ _ _ => Positions.Control.noChurch

open F17.Stream F17.Stream.Church F17.Positions.Control in
theorem case_laws_separately :
    Has 0 [] zero N ∧ Has 0 [] idN (.arr N N) ∧
    Has 0 [] left (selector N N) ∧ Has 0 [] right (selector N N) ∧
    Conv (app (app (app left (var 0)) (var 1)) zero) (var 0) ∧
    Conv (app (app (app right (var 0)) (var 2)) (app idN (var 1))) (app (var 2) (var 1)) :=
  oneAtATime

theorem no_spine_case {n} (p : Markers.Shape n) :
    ∀ z s h, ¬ Stream.Case n n z s h :=
  fun _ _ _ => Markers.impossible p

theorem no_prenex_case {n} (p : Six.Prenex n) :
    ∀ z s h, ¬ Stream.Case n n z s h :=
  no_spine_case (Markers.prenex p)

open F17.Markers F17.Markers.Example in
theorem interleaved_case_control :
    Has 0 [] keepA (.all body) ∧ ¬ Fibre.Body body ∧ Shape (.all body) ∧
    (∀ z s h, ¬ Stream.Case (.all body) (.all body) z s h) ∧
    ¬ Shape (.all (.arr Stream.Church.N (.var 0))) :=
  ⟨inhabit,outside,shape,no_spine_case shape,nested⟩

open F17.Markers.Example F17.Positions F17.Tags in
theorem marker_control :
    Has 0 [] (gen (gen (lam (.var 1) (var 0)))) vacuous ∧
    (∀ z s h, ¬ Stream.Case vacuous vacuous z s h) ∧
    checkTwo 1 2 = big ∧ checkTwo 2 1 = big ∧ checkTwo 1 1 = bot ∧ checkTwo 0 2 = bot :=
  ⟨useVac.1,no_prenex_case useVac.2,masks⟩

/-- N = ∀A.(M → A) → A for any closed M = ∀B.S(B) with S simple. -/
theorem no_continuation_case {b} (p : Six.Simple b) (o : Ty.ok 1 b) :
    ∀ z s h, ¬ Stream.Case (Continuation.wrap (.all b)) (Continuation.wrap (.all b)) z s h :=
  fun _ _ _ q => Continuation.impossible p q o

open F17.Continuation.Example in
theorem wrapped_church_control :
    N = Ty.all body ∧ Has 0 [] startAtZero N ∧ ¬ Fibre.Body body ∧ ¬ Markers.Shape N ∧
    (∀ z s h, ¬ Stream.Case N N z s h) :=
  ⟨rfl,inhabit,outside.1,outside.2,no_continuation_case simple goodBody⟩

open F17.Continuation.Example in
theorem infinite_continuation_tests :
    ¬ Fibre.Few (Continuation.R M) ∧ ¬ Fibre.Few (Continuation.R N) :=
  ⟨infiniteInner,infiniteOuter⟩

open F17.Scott in
theorem scott_from_mendler {n c r} (q : Rule n c r) :
    Embeds 0 (G n) n c (decode n r) ∧
    Stream.Case n n (zero n c) (succ n c) (choose n (decode n r)) :=
  ⟨embedding q,casesAtE (embedding q)⟩

open F17.Scott in
theorem scott_mutual {n c d} (u : Embeds 0 (G n) n c d) :
    Embeds 0 n (G n) (inSucc n) (project n (zero n c)) :=
  Scott.reverse u.target (zeroHas u)

open F17.Scott in
theorem scott_predecessor {n c d} (u : Embeds 0 (G n) n c d) :
    Embeds 0 n n (succ n c) (pred n c d) ∧
    Conv (app (pred n c d) (zero n c)) (zero n c) ∧
    (∀ t, ¬ Conv (app (succ n c) t) (zero n c)) ∧
    ¬ LeftInv (succ n c) (pred n c d) :=
  ⟨retract u,atZero u,misses u,proper u⟩

open F17.Scott F17.Stream.Raw Pure.Model in
theorem scott_reflects {n c d} (u : Embeds 0 (G n) n c d)
    {ι : Type} (e : Positions.Policy ι) {x y} (a : Closed x) (b : Closed y) :
    Positions.check e n Positions.σ (Tags.ap (value (succ n c)) x)
      (Tags.ap (value (succ n c)) y) ↔ Positions.check e n Positions.σ x y :=
  Scott.reflect u e a b

open F17.Scott in
theorem scott_controls {n} (o : Ty.ok 0 n) :
    (Has 0 [] ident I ∧ I ≠ G I ∧ Stream.Case I (G I) (inZero I) (inSucc I) Stream.Example.h) ∧
    Has 0 [] (rebuild n) (.arr (G n) (G n)) ∧
    Conv (app (rebuild n) (inZero n)) (inZero n) ∧
    Conv (app (rebuild n) (app (inSucc n) (var 0))) (app (inSucc n) (var 0)) ∧
    ¬ Conv (app (rebuild n) (var 0)) (var 0) :=
  ⟨unequal,twoForms o⟩

/-- Three classes of closed carriers ruled out for the original operator G.
The alternatives concern the carrier, with no restrictions on c or r. -/
theorem no_scott_rule {n} (p :
    Markers.Shape n ∨
    (∃ t, n = .all t ∧ Fibre.Body t ∧ Returning.endsAt 0 t = true) ∨
    (∃ b, n = Continuation.wrap (.all b) ∧ Six.Simple b ∧ Ty.ok 1 b)) :
    ∀ c r, ¬ Scott.Rule n c r := by
  intro c r q
  have h := (scott_from_mendler q).2
  rcases p with a | ⟨t,rfl,u,v⟩ | ⟨b,rfl,u,v⟩
  · exact no_spine_case a _ _ _ h
  · exact no_body_case u v _ _ _ h
  · exact no_continuation_case u v _ _ _ h

/-- With unrestricted type instances and free type parameters. -/
theorem iso_spine {n a b c d} (u : Embeds n a b c d) (v : LeftInv c d) :
    Tags.count a = Tags.count b :=
  Axes.invariant u v

open F17.Axes in
theorem iso_position (t i) : Pass t (Axes.E i) ↔ binder t i :=
  detects t i

open F17.Axes in
theorem iso_obstruction (n t) :
    (¬ Isomorphic n (P t) t) ∧
    ((Mutual n (P t) t → Isomorphic n (P t) t) ↔ ¬ ∃ c d, Embeds n (P t) t c d) :=
  ⟨fun ⟨_,_,u,h⟩ => noIso u h,localBridge n t⟩

open F17.Axes in
theorem iso_escape {n t c d} (u : Embeds n (P t) t c d) :
    ¬ Moves (P t) (act c) := escape u

open F17.Axes F17.Axes.Example F17.Markers.Example F17.Scott in
theorem iso_controls :
    (Embeds 0 vacuous other (swap vacuous) (swap other) ∧
      LeftInv (swap vacuous) (swap other)) ∧
    (Embeds 0 vacuous (G vacuous) (inSucc vacuous) (project vacuous Axes.Example.z) ∧
      Tags.count vacuous = 2 ∧ Tags.count (G vacuous) = 1 ∧
      ¬ Moves vacuous (act (inSucc vacuous))) ∧
    Pass vacuous (Axes.E 1) ∧ ¬ Pass vacuous (Axes.E 2) ∧ ¬ Pass vacuous (Axes.E 3) ∧
    Pass (.arr (G vacuous) other) (Axes.E 2) ∧ ¬ Pass (.arr (G vacuous) other) (Axes.E 0) :=
  ⟨exchange,strict,boundaries⟩

open F17.Packing in
theorem pack_words {r} (v : Ty.ok 0 r) (m) :
    Embeds 0 (word r m) (storeTy r) (enc r m) (dec r m) ∧
    total (word r m) = total r + m ∧ total (storeTy r) = 3 * total r + 2 :=
  ⟨embedding v m,Packing.count v m⟩

open F17.Packing in
/-- One fixed inhabited type has retracts with arbitrarily many
distinct binders on their result paths and arbitrarily many leaves. -/
theorem pack_unbounded (k : Nat) :
    ∃ m x, k < Tags.count (word I m) ∧ k < leaves (word I m) ∧
      direct (word I m) ∧ Has 0 [] x (word I m) ∧
      Has 0 [] (app (enc I m) x) (storeTy I) ∧
      Embeds 0 (word I m) (storeTy I) (enc I m) (dec I m) := by
  obtain ⟨x,h,a⟩ := inhabit (k+1)
  obtain ⟨b,l,w⟩ := wordStats iOk (k+1)
  exact ⟨k+1,x,by omega,by omega,w ⟨.inr ⟨_,rfl⟩,trivial,trivial⟩,h,a,embedding iOk _⟩

open F17.Packing in
theorem pack_reverse {r} (v : Ty.ok 0 r) (h : Tags.eligible r) (m c d) :
    ¬ Embeds 0 (storeTy r) (word r m) c d := noReverse v h m c d

open F17.Packing in
theorem pack_controls :
    Embeds 0 (word I 10) (storeTy I) (enc I 10) (dec I 10) ∧
    total (word I 10) = 11 ∧ total (storeTy I) = 5 ∧
    leaves (word I 10) = 12 ∧ leaves (storeTy I) = 11 ∧
    direct (word I 10) ∧ ¬ Axes.Isomorphic 0 (word I 10) (storeTy I) :=
  exampleTen

open F17.Packing F17.Stream F17.Stream.Church in
theorem pack_boundary :
    (∀ a s i, Conv (app (Packing.push O a s) (num i)) (cellAt a s i)) ∧
    ¬ Conv (app (Packing.push O (var 0) (var 2)) (app next (var 1))) (app (var 2) (var 1)) :=
  ⟨atNum oOk,openFails⟩

open F17.Tower in
theorem tower_layers {F} (s : Seed F) (m) :
    Embeds 0 (s.layer m) s.whole (s.code m) (s.decode m) ∧
    Conv (app s.rebuild (app (s.code m) (var 0))) (app (s.code m) (var 0)) :=
  s.simultaneous m

open F17.Tower in
theorem tower_rank (F : Action) (r : Ty → Nat) (h : MonotoneRank r) :
    ¬ ∀ a, Ty.ok 0 a → r a < r (F.obj a) :=
  noRank F r h

open F17.Tower in
theorem tower_scott (r : Ty → Nat) (h : MonotoneRank r) :
    ¬ ∀ a, Ty.ok 0 a → r a < r (Scott.G a) :=
  Tower.Option.noScottRank r h

open F17.Tower F17.Tower.Option in
theorem tower_example (m) :
    ¬ LeftInv exampleSeed.down exampleSeed.up ∧
    depth (exampleSeed.layer m) = 1 + 2*m ∧
    Embeds 0 (exampleSeed.layer m) exampleSeed.whole (exampleSeed.code m)
      (exampleSeed.decode m) ∧
    ∃ x, Has 0 [] x (exampleSeed.layer m) ∧
      Has 0 [] (app (exampleSeed.code m) x) exampleSeed.whole :=
  ⟨notSplit,exampleDepth m,exampleSeed.allLayers m,occupied m⟩

open F17.Tower in
theorem tower_loss {F} (s : Seed F) :
    ¬ Conv (app s.rebuild (var 0)) (var 0) :=
  notIdentity s

open F17.Tower F17.Tower.Option in
theorem tower_no_decoder {r} (v : Ty.ok 0 r) (d) :
    ¬ Embeds 0 (Scott.G (U action r)) (U action r) (node action r) d :=
  noDecoder v

open F17.Hidden in
theorem hidden_iterator {f : Ty} (v : f.ok 1) :
    Has 0 [] (wrap f) (.arr (arg f) (M f)) ∧
    Has 0 [] (iter f) (.all (.arr (step f) (.arr (M f) (.var 0)))) ∧
    Has 1 [arg f,step f] (app (use f) (app (wrap f) (var 0))) (.var 0) ∧
    Has 1 [arg f,step f] (app (app (inst (var 1) (M f)) (use f)) (var 0)) (.var 0) ∧
    Conv (app (use f) (app (wrap f) (var 0)))
      (app (app (inst (var 1) (M f)) (use f)) (var 0)) :=
  ⟨wrapHas v,iterHas v,(sides v).1,(sides v).2,computation v⟩

open F17.Hidden in
theorem hidden_predecessor {f j p} (u : Has 0 [] j (sectionTy f))
    (t : Has 0 [] p (.arr (M f) (M f))) :
    ¬ Conv (app p (app (wrap f) (app (inst j (M f)) (var 0)))) (var 0) :=
  noPredecessor u t

open F17.Hidden in
theorem hidden_decoder {f j r} (v : Ty.ok 1 f) (u : Has 0 [] j (sectionTy f))
    (w : Embeds 0 (M f) (arg f) (inst j (M f)) r) :
    (∀ d, ¬ Embeds 0 (arg f) (M f) (wrap f) d) ∧
    (∀ c d, Embeds 0 (arg f) (M f) c d → ¬ canonical f c) ∧
    ¬ Has 0 [] (project f) (.arr (M f) (arg f)) :=
  ⟨fun _ => noDecoder u w,fun _ _ e h => conflict u w v h e,rawProjectFails v u w⟩

open F17.Hidden in
theorem hidden_raw {f : Ty} (v : f.ok 1) :
    LeftInv (project f) (wrap f) ∧
    Conv (app (tryRec f) (app (wrap f) (var 0)))
      (app (app (app (inst (var 1) (M f)) (Tower.unitFn (M f))) (tryRec f)) (var 0)) ∧
    (∀ n Γ, ¬ Has n Γ (Tower.unitFn (.var 0)) (.arr (.var 0) (M f))) :=
  ⟨rawInverse f,rawLaw v,fun _ _ => invalid⟩

open F17.Hidden F17.Stream Pure.Model in
theorem hidden_injects (f) :
    (∀ x y, Closed x → Closed y →
      Tags.ap (Raw.value (wrap f)) x = Tags.ap (Raw.value (wrap f)) y → x = y) ∧
    Tags.ap (Raw.value (wrap f)) Tags.bot ≠ Tags.bot :=
  rawTest f

open F17.Hidden in
theorem hidden_shapes :
    Has 0 [] defaultG (M g) ∧
    (∀ d, ¬ Embeds 0 (Scott.G (M g)) (M g) (wrap g) d) ∧
    (∀ c r, Scott.Rule (M g) c r → ¬ canonical g c) ∧
    (∀ d, ¬ Embeds 0 (P (M word)) (M word) (wrap word) d) :=
  ⟨defaultHas,scott,fun _ _ => changed,noP⟩

open F17.Hidden in
theorem hidden_controls {a : Ty} (v : a.ok 0) :
    Embeds 0 a (M a) (wrap a) (project a) ∧
    (∀ d, ¬ Embeds 0 (M (.var 0)) (M (.var 0)) (wrap (.var 0)) d) ∧
    Embeds 0 (M (.var 0)) (M (.var 0)) (Tower.unitFn (M (.var 0)))
      (Tower.unitFn (M (.var 0))) :=
  ⟨constant v,idExample⟩

open F17.Interaction F17.Stream in
theorem recursion_nonempty {n f c r} (h : Has 0 [] r (recursion n f))
    (w : Algebra.Law n c r) : Tags.ap (Raw.value c) Tags.bot ≠ Tags.bot :=
  live h w

open F17.Interaction F17.Scott in
theorem recursion_scott {n c r} (v : Interaction.Rule n c r) :
    let Γ := [G n,alg n (.var 0)]
    Has 1 Γ (app (Algebra.foldAt r) (app (Algebra.under c) (var 0))) (.var 0) ∧
    Has 1 Γ (app (app (app (inst (var 1) (n.liftAt 0)) (inst ident (n.liftAt 0)))
      (Algebra.foldAt r)) (var 0)) (.var 0) ∧
    Scott.Rule n c r ∧ Embeds 0 (G n) n c (decode n r) :=
  ⟨(sides v).1,(sides v).2,one v,split v⟩

open F17.Interaction in
theorem recursion_misses {n c r} (v : Rule n c r) {k Γ m} (h : Has k (n :: Γ) m M)
    (i) : ¬ Conv (app (read n c) m) (power (Scott.succ n c) i (var 0)) :=
  fail v h i

open F17.Interaction in
theorem recursion_inverses {n c r e} (v : Rule n c r) (p : Has 0 [] e (.arr n M)) :
    Has 0 [] (read n c) (.arr M n) ∧
    ¬ LeftInv (read n c) e ∧ ¬ LeftInv e (read n c) :=
  ⟨readHas v.good v.code,fail v (.app (p.append [n]) (.var rfl)) 0,noBack v.good v.code p⟩

open F17.Interaction in
theorem recursion_nonunique {n c r} (v : Rule n c r) :
    Has 0 [] (observe n r) (.arr n M) ∧
    endomorphism n c (Tower.unitFn n) ∧ endomorphism n c (round n c r) ∧
    ¬ Conv (round n c r) (Tower.unitFn n) :=
  ⟨obsHas v,idEndo v.good c,commutes v,different v⟩

open F17.Interaction in
theorem recursion_data {n c r} (v : Rule n c r) (i) :
    let x := power (Scott.succ n c) i (Scott.zero n c)
    let y := power (Scott.succ n c) i (var 0)
    (Has 0 [] x n ∧ Conv (app (round n c r) x) x) ∧
    (Has 0 [n] y n ∧ ¬ Conv (app (round n c r) y) y) :=
  ⟨numeral v.good v.good v.code v.code (commutes v) i,failsAt v i⟩

open F17.Interaction in
theorem recursion_generated {n c} (u : Ty.ok 0 n) (p : Has 0 [] c (.arr (Scott.G n) n)) (i) :
    let x := power (Scott.succ M C) i (Scott.zero M C)
    hom M n C c (read n c) ∧ Has 0 [] x M ∧
    Conv (app (read n c) x) (power (Scott.succ n c) i (Scott.zero n c)) :=
  ⟨onShape u p,generated u p i⟩

open F17.Interaction in
theorem recursion_controls :
    (Has 0 [] ident I ∧ Embeds 0 I I (Tower.unitFn I) (Tower.unitFn I) ∧
      ∀ r, Has 0 [] r (recursion I I) → ¬ Algebra.Law I (Tower.unitFn I) r) ∧
    (∀ i, let x := power (Scott.succ M C) i (Scott.zero M C)
          Has 0 [] x M ∧ Conv (app (read M C) x) x) ∧
    ¬ LeftInv (Tower.unitFn M) (read M C) ∧ ¬ LeftInv (read M C) (Tower.unitFn M) :=
  ⟨strictSplit,inhabited⟩

open F17.Diagonal in
theorem diagonal_necessary {n a f c r} (o : Ty.ok 0 n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f))
    (h : Algebra.Law n c r) :
    atSite n false c ∨ atSite n true r :=
  necessary o p v h

open F17.Diagonal in
theorem diagonal_replace {n a f c r c' r'} (o : Ty.ok 0 n)
    (p : Has 0 [] c' (.arr a n)) (v : Has 0 [] r' (Interaction.recursion n f))
    (h : Algebra.Law n c r) (e : Conv c c') (g : Conv r r') :
    atSite n false c' ∨ atSite n true r' :=
  replace o p v h e g

open F17.Diagonal in
theorem diagonal_recursor {n a f c r} (o : Ty.ok 0 n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f))
    (h : Algebra.Law n c r) (k : check true n) :
    atSite n true r :=
  forced o p v h (fromType p k)

open F17.Diagonal in
theorem diagonal_carrier {n a f c r} (o : Ty.ok 0 n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f))
    (h : Algebra.Law n c r) (b : bare n) :
    atSite n false c ∧ ¬ check true n :=
  restricted o p v h (unique b)

open F17.Diagonal in
theorem diagonal_impossible {n a f c r} (o : Ty.ok 0 n) (b : bare n) (k : check true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r :=
  noRule o b k p v

open F17.Diagonal F17.Diagonal.Example in
theorem diagonal_example :
    (∀ σ, ¬ Truth.means U σ) ∧ bare U ∧ check true U ∧
    Has 0 [] maker (.arr U U) ∧ Has 0 [] reader (Interaction.recursion U (.var 0)) ∧
    (∀ c r f, Has 0 [] c (.arr U U) → Has 0 [] r (Interaction.recursion U f) →
      ¬ Algebra.Law U c r) ∧
    (∀ c r a f, Has 0 [] c (.arr a Six.natural) →
      Has 0 [] r (Interaction.recursion Six.natural f) → ¬ Algebra.Law Six.natural c r) :=
  ⟨falseType,fits.1,fits.2,types.1,types.2,fun _ _ _ => blocked,fun _ _ _ _ => church⟩

open F17.Diagonal in
theorem diagonal_iterator :
    Has 0 [] Iter.C (.arr Iter.M Iter.M) ∧
    holds full Iter.M Tags.initial Iter.w ∧ ¬ admissible Iter.M Iter.w ∧
    atSite Iter.M false Iter.C ∧ bare Iter.M ∧ ¬ check true Iter.M :=
  ⟨Iter.typed,Iter.control⟩

open F17.Diagonal F17.Diagonal.Pattern in
theorem diagonal_pattern :
    Has 0 [] c (.arr n n) ∧ start n c = w ∧
    legal τ ∧ agrees (guard n w) τ Tags.initial ∧ fill τ a 0 = n ∧ a ≠ n ∧
    admissible n w ∧ ¬ guard n w n (interp (guard n w) a Tags.initial) ∧
    ¬ pattern vv (.all (.var 1)) :=
  ⟨typed,actual,control.1,control.2.1,control.2.2.1,control.2.2.2.1,
    passesN,control.2.2.2.2.2,mismatch⟩

open F17.Diagonal F17.Diagonal.Pattern in
theorem diagonal_application :
    Has 1 [.all B] (.inst (.var 0) a) (Ty.put 0 a B) ∧ critical n true a B ∧
    Pure.Model.Closed f ∧ Diagonal.holds (Diagonal.guard n w) (.all B) Tags.initial f ∧
    ¬ Diagonal.holds (Diagonal.guard n w) (Ty.put 0 a B) Tags.initial (Tags.ap f (Diagonal.tag a (coded τ))) :=
  ⟨site.1,site.2,cf,receiver,breaks⟩

open F17.Probes F17.Diagonal in
theorem probes_constructor {b a c} (e : Returning.endsAt 0 b)
    (g : allowed (.all b)) (p : Has 0 [] c (.arr a (.all b))) (w : Pure.Model.D) :
    Diagonal.holds (big (.all b) w (tests (.all b) c)) (.all b) Tags.initial
      (start (.all b) c) :=
  constructorPasses e g p

open F17.Probes F17.Diagonal in
theorem probes_recursor {b c r a f} (o : Ty.ok 0 (.all b)) (e : Returning.endsAt 0 b)
    (g : allowed (.all b)) (p : Has 0 [] c (.arr a (.all b)))
    (z : Has 0 [] r (Interaction.recursion (.all b) f))
    (h : Algebra.Law (.all b) c r) : atSite (.all b) true r :=
  Probes.necessary o e g p z h

open F17.Probes F17.Diagonal in
theorem probes_exclusion {b c r a f} (o : Ty.ok 0 (.all b)) (e : Returning.endsAt 0 b)
    (g : allowed (.all b)) (u : bare (.all b)) (p : Has 0 [] c (.arr a (.all b)))
    (z : Has 0 [] r (Interaction.recursion (.all b) f)) : ¬ Algebra.Law (.all b) c r :=
  Probes.noRule o e g u p z

open F17.Probes F17.Diagonal in
theorem probes_iterators :
    (∀ a f c r, Has 0 [] c (.arr a Iter.M) →
      Has 0 [] r (Interaction.recursion Iter.M f) → ¬ Algebra.Law Iter.M c r) ∧
    (∀ a f c r, let n := Hidden.M Hidden.word
      Has 0 [] c (.arr a n) → Has 0 [] r (Interaction.recursion n f) → ¬ Algebra.Law n c r) :=
  ⟨fun _ _ _ _ => iterator,fun _ _ _ _ => Probes.word⟩

open F17.Probes F17.Diagonal in
theorem probes_two :
    Has 0 [] Iter.C (.arr Iter.M Iter.M) ∧
    Has 0 [] Probes.Example.reader (Interaction.recursion Iter.M (.var 0)) ∧
    atSite Iter.M false Iter.C ∧ ¬ admissible Iter.M Iter.w ∧
    (tests Iter.M Iter.C).length = 2 ∧
    Diagonal.holds (big Iter.M Iter.w (tests Iter.M Iter.C)) Iter.M Tags.initial Iter.w ∧
    ¬ Algebra.Law Iter.M Iter.C Probes.Example.reader :=
  Probes.Example.two

open F17.Probes F17.Probes.Mixed in
theorem probes_mixed :
    (∀ σ, ¬ Truth.means N σ) ∧ Diagonal.bare N ∧ ¬ allowed N ∧
    ¬ Diagonal.check true N ∧ Returning.endsAt 0 (.arr K (.var 0)) ∧
    Has 0 [] C (.arr N N) ∧ Has 0 [] reader (Interaction.recursion N (.var 0)) ∧
    Diagonal.holds Diagonal.full N Tags.initial w ∧
    (∀ l, good l → ¬ Diagonal.holds (big N w l) N Tags.initial w) :=
  ⟨falseType,boundary.1,boundary.2.1,boundary.2.2.1,boundary.2.2.2,
    typed,readerHas,control.1,fun _ => fails⟩

open F17.Probes F17.Probes.Mixed in
theorem probes_no_transfer (m : Nat) :
    let l := supply (bound N C) m
    l.length = m+1 ∧ l.Nodup ∧ good l ∧
    (∀ i ∈ l, Diagonal.holds (Probes.small N w l i) N Tags.initial w) ∧
    ¬ Diagonal.holds (big N w l) N Tags.initial w :=
  arbitrary m

open F17.Joins F17.Diagonal in
theorem joins_criterion {W : Policy} {n c r f} (s : Observation) (o : Ty.ok 0 n)
    (y : W (other n) answer) (p : holds W n Tags.initial (start n c))
    (z : holds W (Interaction.recursion n f) Tags.initial (raw n r))
    (k : s.test Joins.identity) (a : s.separates W n (start n c)) : ¬ Algebra.Law n c r :=
  s.criterion o y p z k a

open F17.Joins in
theorem joins_constructor {u c a} {l : List Ty} (e : Returning.endsAt 1 u) (d : l.Nodup)
    (o : ∀ j ∈ l, Ty.ok 0 j) (s : check l.length true (.all u))
    (p : Has 0 [] c (.arr a (carrier u))) (r w) :
    Diagonal.holds (big u w (names u c r) l) (carrier u) Tags.initial (Diagonal.start (carrier u) c) :=
  constructorPasses e d o s p r w

open F17.Joins in
theorem joins_recursor {u c r a f m} (o : (carrier u).ok 0) (e : Returning.endsAt 1 u)
    (s : check (m+1) true (.all u)) (p : Has 0 [] c (.arr a (carrier u)))
    (z : Has 0 [] r (Interaction.recursion (carrier u) f))
    (h : Algebra.Law (carrier u) c r) : Diagonal.atSite (carrier u) true r :=
  necessary o e s p z h

open F17.Joins in
theorem joins_exclusion {u c r a f m} (o : (carrier u).ok 0) (e : Returning.endsAt 1 u)
    (s : check (m+1) true (.all u)) (b : Diagonal.bare (carrier u))
    (p : Has 0 [] c (.arr a (carrier u))) (z : Has 0 [] r (Interaction.recursion (carrier u) f)) :
    ¬ Algebra.Law (carrier u) c r :=
  noRule o e s b p z

open F17.Joins F17.Probes.Mixed in
theorem joins_mixed :
    Has 0 [] C (.arr N N) ∧ Has 0 [] reader (Interaction.recursion N (.var 0)) ∧
    (∀ l, good l → ¬ Diagonal.holds (Probes.big N w l) N Tags.initial w) ∧
    (∀ a f c r, Has 0 [] c (.arr a N) → Has 0 [] r (Interaction.recursion N f) →
      ¬ Algebra.Law N c r) :=
  ⟨typed,readerHas,fun _ => fails,fun _ _ _ _ => Joins.mixed⟩

open F17.Joins F17.Joins.Relay in
theorem joins_relay :
    (∀ σ, ¬ Truth.means N σ) ∧ Diagonal.bare N ∧ (∀ m, ¬ check m true V) ∧
    Has 0 [] C (.arr N N) ∧ Has 0 [] reader (Interaction.recursion N (.var 0)) ∧
    (∀ l, ¬ Diagonal.holds (policy l) N Tags.initial w) :=
  ⟨falseType,boundary.1,boundary.2,typed,readerHas,fails⟩

open F17.Joins F17.Joins.Relay in
theorem joins_no_transfer (m : Nat) :
    let l := Probes.supply 0 m
    l.length = m+1 ∧ l.Nodup ∧ Diagonal.holds Diagonal.full N Tags.initial w ∧
    (∀ i ∈ tags, Diagonal.holds (small (policy l) i l) N Tags.initial w) ∧
    ¬ Diagonal.holds (policy l) N Tags.initial w :=
  control m

open F17.Finite in
theorem finite_transport {n c r} (o : Ty.ok 0 n) (h : Diagonal.rigid n) (p : Algebra.Law n c r) :
    Algebra.Law n (mark n c) (mark n r) :=
  transport o h p

open F17.Finite F17.Diagonal in
theorem finite_collision :
    let n := Ty.arr vv vv
    let t := Ty.arr (.var 0) (.var 0)
    n.ok 0 ∧ Ty.put 0 vv t = n ∧ pick n (Ty.put 0 vv t) ≠ Ty.put 0 (pick n vv) (pick n t) :=
  Finite.collision

open F17.Finite in
theorem finite_typing {n W m t} (o : Ty.ok 0 n) (u : Ready n W) (p : Has 0 [] m t) :
    Diagonal.holds W t Tags.initial (Diagonal.raw n (mark n m)) :=
  typed o u p

open F17.Finite in
theorem finite_spare {W k d f} (a : Alphabet W k) (u : k.Nodup) (m : k.length = 4)
    (h : accepts W Joins.palette d f) :
    ∃ i ∈ words k (d+1), accepts W (Joins.omitOne i) d f :=
  spare a u m h

open F17.Finite in
theorem finite_replies (i d) :
    (tests d).Nodup ∧ (tests d).length = 4^(d+1) ∧
    ∀ s ∈ tests d, ask (handler d i) s = Diagonal.code s :=
  ⟨nodup (distinct d) _,size (keys d) (d+1),fun _ h => answers h i⟩

open F17.Finite in
theorem finite_exclusion {d c r a f} (p : Has 0 [] c (.arr a (N d)))
    (z : Has 0 [] r (Interaction.recursion (N d) f)) : ¬ Algebra.Law (N d) c r :=
  noRule p z

open F17.Finite in
theorem finite_relay :
    N 1 = Joins.Relay.N ∧ Has 0 [] Joins.Relay.C (.arr (N 1) (N 1)) ∧
    Has 0 [] Joins.Relay.reader (Interaction.recursion (N 1) (.var 0)) ∧
    (∀ c r, Has 0 [] c (.arr (N 1) (N 1)) → Has 0 [] r (Interaction.recursion (N 1) (.var 0)) →
      ¬ Algebra.Law (N 1) c r) :=
  relay

open F17.Rows in
theorem rows_typing {n W m t} (o : Ty.ok 0 n) (u : Ready n W) (p : Has 0 [] m t) :
    holds W t initial (diag (Diagonal.raw n (F17.Finite.mark n m))) :=
  typed o u p

open F17.Rows in
theorem rows_count {k W} (a : Alphabet W k) {p f} (h : accepts W palette p f) :
    ∃ z : List Ty, z.length ≤ k.length ^ depth p ∧ ∀ i ∉ z, Safe W p f i :=
  count a h

open F17.Rows in
theorem rows_spare {W k} {l : List Path} {fs} (a : Alphabet W k) (u : k.Nodup)
    (m : l.length < k.length) (h : All W palette l fs) :
    ∃ i ∈ F17.Finite.words k (most l + 1), All W (omitOne i) l fs :=
  spare a u m h

open F17.Rows in
theorem rows_replies (i l) :
    (tests l).Nodup ∧ (tests l).length = (keys l).length ^ (most l + 1) ∧
    ∀ s ∈ tests l, ask l (handler l i none) s = Diagonal.code s :=
  ⟨F17.Finite.nodup (distinct l) _,F17.Finite.size (keys l) _,fun _ h => answers h i⟩

open F17.Rows in
theorem rows_exclusion {l c r a f} (p : Has 0 [] c (.arr a (N l)))
    (z : Has 0 [] r (Interaction.recursion (N l) f)) : ¬ Algebra.Law (N l) c r :=
  noRule p z

open F17.Rows in
theorem rows_inhabited (l) :
    (∃ c r, Has 0 [] c (.arr (N l) (N l)) ∧ Has 0 [] r (Interaction.recursion (N l) (.var 0))) ∧
    (∀ c r, Has 0 [] c (.arr (N l) (N l)) → Has 0 [] r (Interaction.recursion (N l) (.var 0)) →
      ¬ Algebra.Law (N l) c r) :=
  inhabited l

open F17.Rows in
theorem rows_unary :
    ∃ g, Pure.Model.Closed g ∧ unary Joins.palette g ∧ ∀ i, ¬ unary (Joins.omitOne i) g :=
  noUnary

open F17.Rows in
theorem rows_higher (W) :
    let h := Ty.arr (.arr (.var 0) (.var 0)) (.var 0)
    ∃ f, good f ∧ holds W h (fun _ => palette) f ∧ ∀ i, ¬ holds W h (fun _ => omitOne i) f :=
  boundary

open F17.Growth in
theorem growth_typing {n W m t} (o : Ty.ok 0 n) (u : Ready n W) (p : Has 0 [] m t) :
    holds W t initial 0 (diag (Diagonal.raw n (F17.Finite.mark n m))) :=
  typed o u p

open F17.Growth in
theorem growth_strict {p i f} (u : Pure.Model.Closed f) (h : ∀ t, ¬ look p (some i) f t) :
    F17.Rows.Below f (peak p (some i)) :=
  strict u h

open F17.Growth in
theorem growth_comparison (p : Form) {b n x} (c : good x) :
    accepts (band b) p n x ↔ accepts full p n x ∧ limited (n+b) (extract p x) :=
  compareAt p c

open F17.Growth in
theorem growth_common {n l fs} (h : All full n l fs) :
    ∃ d, ∀ b, d ≤ b → All (band b) n l fs :=
  common h

open F17.Growth in
theorem growth_probe {W : Policy} {i l σ n} (a : ∀ t, W t top) (r : ∀ q, W i q → reduced q) :
    good (probe i) ∧ holds W (N l) σ n (probe i) ∧ ∀ d, seen i (probe i none) d :=
  ⟨probeClosed _,probePasses a r,succeeds _⟩

open F17.Growth in
theorem growth_finite {W : Policy} {i l σ n x} (o : Ty.ok 0 i) (a : W i full)
    (u : holds W (N l) σ n x) : ∃ b, ∀ d, b ≤ d → ¬ seen i (x none) d :=
  finiteSeen o a u

open F17.Growth in
theorem growth_unbounded {n c r} (o : Ty.ok 0 n) (h : Algebra.Law n c r) :
    ¬ bounded (Tags.ap (call n c r) (Diagonal.start n c)) :=
  unbounded o h

open F17.Growth in
theorem growth_exclusion {l c r a f} (p : Has 0 [] c (.arr a (N l)))
    (z : Has 0 [] r (Interaction.recursion (N l) f)) : ¬ Algebra.Law (N l) c r :=
  noRule p z

open F17.Growth in
theorem growth_inhabited (l) :
    (∃ c r, Has 0 [] c (.arr (N l) (N l)) ∧ Has 0 [] r (Interaction.recursion (N l) (.var 0))) ∧
    (∀ c r, Has 0 [] c (.arr (N l) (N l)) → Has 0 [] r (Interaction.recursion (N l) (.var 0)) →
      ¬ Algebra.Law (N l) c r) :=
  inhabited l

open F17.Growth in
theorem growth_quantified {W : Policy} (a : ∀ t, W t top) :
    good enumerate ∧ (∀ n, holds W poly (fun _ => full) n enumerate) ∧
    ∀ b n, ¬ holds W poly (fun _ => band b) n enumerate :=
  boundary a

open F17.Arrays in
theorem arrays_uniform {A : Nat → Type} {p : ∀ m, A m → Nat → Prop}
    (h : ∀ m x a b, a ≤ b → p m x a → p m x b) (d : ∀ m, A m)
    (v : ∀ f : (∀ m, A m), ∃ c, Soon (fun m => p m (f m) c)) :
    ∃ c, Soon (fun m => ∀ x, p m x c) :=
  uniform h d v

open F17.Arrays in
theorem arrays_moving :
    (∀ i : Nat, Soon (fun m => i ≠ m)) ∧ ¬ Soon (fun m => ∀ i : Nat, i ≠ m) :=
  moving

open F17.Arrays in
theorem arrays_typing {n W m t} (o : Ty.ok 0 n) (u : Ready n W) (p : Has 0 [] m t) :
    holds W t initial start (diag (Diagonal.raw n (F17.Finite.mark n m))) :=
  typed o u p

open F17.Arrays in
theorem arrays_comparison (p : F17.Growth.Form) {b n x} (c : good x) :
    accepts (band b) p n x ↔ accepts full p n x ∧ limits (plus b n.sets) (extract p x) :=
  compareAt p c

open F17.Arrays in
theorem arrays_budget {W k p n f} (a : Alphabet W k) (h : passes W full p n f) :
    ∃ b, Rate (depth p) b ∧ fits k b p f :=
  budget a h

open F17.Arrays in
theorem arrays_common {k W U n l fs} (a : Alphabet W k) (d : Alphabet U k)
    (h : All W full n l fs) :
    ∃ b : Lists, Rate (most l) b ∧ ∀ t : Lists, (∀ m, b m ⊆ t m) → All U (band t) n l fs :=
  common a d h

open F17.Arrays in
theorem arrays_missing {W k l σ n b f} (a : Alphabet W k) (v : ∀ m, (k m).Nodup)
    (e : Rate (most l) b)
    (h : holds W (.all (body l)) (extendAt 0 (band b) σ) n f) :
    Soon (fun m => ∃ s ∈ requests l k m, ¬ F17.Rows.ask (paths l) (f (m,none)) s (Diagonal.key s)) :=
  missing a v e h

open F17.Arrays in
theorem arrays_identity (l m) : (F17.Arrays.observe l m).test F17.Joins.identity :=
  success l m

open F17.Arrays in
theorem arrays_exclusion {l c r a f} (p : Has 0 [] c (.arr a (N l)))
    (z : Has 0 [] r (Interaction.recursion (N l) f)) : ¬ Algebra.Law (N l) c r :=
  noRule p z

open F17.Arrays in
theorem arrays_inhabited (l) :
    (∃ c r, Has 0 [] c (.arr (N l) (N l)) ∧ Has 0 [] r (Interaction.recursion (N l) (.var 0))) ∧
    (∀ c r, Has 0 [] c (.arr (N l) (N l)) → Has 0 [] r (Interaction.recursion (N l) (.var 0)) →
      ¬ Algebra.Law (N l) c r) :=
  inhabited l

open F17.Arrays in
theorem arrays_coverage :
    (∀ l : List F17.Growth.Form, N (l.map ofSimple) = F17.Growth.N l) ∧
    (∀ l : List F17.Rows.Path, N (l.map ofFirst) = F17.Rows.N l) :=
  ⟨extendsSimple,extendsFirst⟩

open F17.Arrays in
theorem arrays_mixed :
    N pair = .all (.arr (.all (.arr
      (.all (.arr (.arr (.arr (.var 0) (.var 0)) (.var 0))
        (.arr (.all (.arr (.var 0) (.var 1))) (.arr (.var 1) (.var 0)))))
      (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1))))) (.var 0)) ∧
    most pair = 1 :=
  mixed

section Components
open F17.ProperSubtree F17.Diagonal

theorem components_positive {L n c r a f} (k : Components L) (u : n ∉ L)
    (o : Ty.ok 0 n) (g : check true n) (z : covers (upward L) true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r :=
  positiveNoRule k u o g z p v

theorem components_empty {n c r a f} (o : Ty.ok 0 n) (g : check true n)
    (z : covers (Exact.scope vv) true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r :=
  Both.noRule o g z p v

theorem components_identity {n c r a f} (o : Ty.ok 0 n) (g : check true n)
    (z : covers (Exact.scope I) true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r :=
  Interval.noRule o g z p v

theorem components_exact {k Q n c r a f} (s : Exact.Solution k Q)
    (o : Ty.ok 0 n) (g : check true n) (z : covers (Exact.scope k) true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r :=
  Exact.noRule s o g z p v

theorem components_recognition {L τ} (k : Recognition.complete L) (v : legal τ) (a b c)
    (h : Recognition.same L (fill τ b 0) (fill τ c 0)) :
    Recognition.same L (fill τ (Ty.put 0 b a) 0) (fill τ (Ty.put 0 c a) 0) :=
  Recognition.substitute k v a b c h

theorem components_interval {f} (h : Pure.Model.Closed f) :
    Interval.U f ↔ Interval.L f :=
  Interval.coincide h

theorem components_fixed (f) :
    Interval.L f ↔ Interval.F Interval.L Interval.L f :=
  Interval.fixedPoint f

theorem components_selector {W : Policy} (h : W vv Selector.options) :
    ¬ Interval.stable (Diagonal.holds W Selector.K Tags.initial) :=
  Selector.boundary h

theorem components_example {c r a f} (p : Has 0 [] c (.arr a Example.N))
    (v : Has 0 [] r (Interaction.recursion Example.N f)) :
    ¬ Algebra.Law Example.N c r :=
  Example.exclusion p v

theorem components_mixed :
    (∀ L, ¬ covers (upward L) true Control.mixed) ∧ ¬ Returning.eligible Control.mixed ∧
    ¬ MIterator.Shape true Control.mixedBody ∧ (∀ ρ, ¬ Truth.means Control.mixed ρ) ∧
    (∀ c r a f, Has 0 [] c (.arr a Control.mixed) →
      Has 0 [] r (Interaction.recursion Control.mixed f) →
      ¬ Algebra.Law Control.mixed c r) :=
  Control.mixedTest

theorem components_inhabited :
    (Has 0 [] (lam Example.N (var 0)) (.arr Example.N Example.N) ∧
     Has 0 [] (Example.reader (.var 0)) (Interaction.recursion Example.N (.var 0)) ∧
     Has 0 [] (E Example.N) (.arr (P Example.N) Example.N) ∧
     Has 0 [] (Example.reader (P (.var 0))) (RType Example.N)) ∧
    (Has 0 [] (lam Control.mixed (var 0)) (.arr Control.mixed Control.mixed) ∧
     Has 0 [] (Control.reader (.var 0)) (Interaction.recursion Control.mixed (.var 0)) ∧
     Has 0 [] (E Control.mixed) (.arr (P Control.mixed) Control.mixed) ∧
     Has 0 [] (Control.reader (P (.var 0))) (RType Control.mixed)) :=
  ⟨Example.inhabited, Control.inhabited⟩

open F17.Diagonal.Pattern in
theorem components_repair :
    ¬ agrees Control.W τ Tags.initial ∧ agrees Control.W τ Control.σ ∧
    Control.W n (interp Control.W a Control.σ) ∧
    ∀ ρ, agrees Control.W τ ρ → ∀ g, Diagonal.holds Control.W (.all B) ρ g →
      Diagonal.holds Control.W (Ty.put 0 a B) ρ (Tags.ap g (Diagonal.tag a (coded τ))) :=
  Control.application

theorem components_collision :
    Recognition.same [Example.oo] vv I ∧
    ¬ Recognition.same [Example.oo] (Ty.put 0 vv Example.xx) (Ty.put 0 I Example.xx) ∧
    Recognition.complete [Example.oo,vv] ∧
    ¬ Recognition.same [Example.oo,vv] vv I :=
  Control.finiteControl

end Components

section Packages
open F17.PositiveEncoding

theorem packages_live_typed {e} (v : Has 0 [] e (reader W)) :
    Has 0 [] (live e) (.arr N N) :=
  liveTyped v

theorem packages_relay_typed {q : Ty} {p e} (ok : q.ok 0) (a : Has 0 [] p (builder q))
    (v : Has 0 [] e (reader q)) : Has 0 [] (relay p e) (.arr N N) :=
  relayTyped ok a v

theorem packages_separate {b p d h} (body : Fibre.Body b) (closedQ : Ty.ok 0 (.all b))
    (a : Has 0 [] p (package (.all b))) (v : Has 0 [] d (reader (.all b))) :
    ¬ Next (packed p d) h :=
  noPacked body closedQ a v

theorem packages_live {e h} (v : Has 0 [] e (reader W)) : ¬ Next (live e) h :=
  noLive v

theorem packages_case {z e h} (v : Has 0 [] e (reader W)) :
    ¬ F17.Stream.Case N N z (live e) h :=
  noCase v

theorem packages_single {s z h} (q : F17.Stream.Case N N z s h) {i j}
    (p : Tags.ap (Signal.signal s) (handler i) ≠ Tags.bot)
    (r : Tags.ap (Signal.signal s) (handler j) ≠ Tags.bot) : i = j :=
  Signal.atMostOne q p r

theorem packages_relay {t : Ty} {z p e h} (body : Fibre.Body t) (ok : Ty.ok 0 (.all t))
    (a : Has 0 [] p (builder (.all t))) (v : Has 0 [] e (reader (.all t))) :
    ¬ F17.Stream.Case N N z (relay p e) h :=
  noRelay body ok a v

end Packages

section NegativeChoices
open F17.Arrays F17.NegChoices

theorem negative_comparison {W k} (a : Alphabet W k) (p : Tree) (b : Lists) :
    (polar true p → ∀ {n x}, good x → test W full p n x →
      limits (plus b n.sets) (answer k p x) → test W (band b) p n x) ∧
    (polar false p → ∀ {n f}, good f → test W (band b) p n f →
      test W full p n f ∧ bounded k p (plus b n.sets) f) :=
  NegChoices.compare a p b

theorem negative_domains {k W U n b x} (a : Alphabet W k) (d : Alphabet U k)
    (s : Domain) (c : good x) (h : test U (band b) s.val n x) :
    test W full s.val n x ∧ bounded k s.val (plus b n.sets) x :=
  domainTransfer a d s c h

theorem negative_boundary {k W} (a : Alphabet W k) (d : ∀ m, (k m).Nodup) :
    ∃ f, good f ∧ (∀ n, holds W Boundary.double (Boundary.env full) n f) ∧
      ∀ U, Alphabet U k → ∀ b n, ¬ holds U Boundary.double (Boundary.env (band b)) n f :=
  Boundary.boundary a d

theorem negative_concrete :
    ∃ f, good f ∧ (∀ n, holds (big [] (diag Tags.bot)) Boundary.double (Boundary.env full) n f) ∧
      ∀ b n, ¬ holds (big [] (diag Tags.bot)) Boundary.double (Boundary.env (band b)) n f :=
  Boundary.concrete

theorem negative_examples :
    family NegChoices.Control.first 0 = Boundary.G ∧ family NegChoices.Control.third 0 = .arr Boundary.double (.var 0) ∧
    family (.poly NegChoices.Control.first) 0 = .all (.arr (.var 0)
      (.arr (.all (.arr (.var 0) (.var 2))) (.var 1))) ∧
    most NegChoices.Control.mixed = 1 ∧ ¬ polar false (.arr (.poly .base) .base) :=
  NegChoices.Control.examples

theorem negative_inhabited :
    let t := N NegChoices.Control.mixed
    (∃ c r, Has 0 [] c (.arr t t) ∧ Has 0 [] r (Interaction.recursion t (.var 0))) ∧
    (∀ c r, Has 0 [] c (.arr t t) → Has 0 [] r (Interaction.recursion t (.var 0)) →
      ¬ Algebra.Law t c r) :=
  NegChoices.Control.control

theorem negative_raw :
    ∃ f : Pure.Model.D, (∀ y z, ¬ Tags.ap f y z) ∧ ¬ Rows.Below f Tags.bot ∧
      ¬ Pure.Model.Closed f :=
  NegChoices.Control.raw

end NegativeChoices

section SelectorUnions
open F17.SelectorUnions F17.Diagonal F17.ProperSubtree

theorem selector_recovery (n) {f} (h : Pure.Model.Closed f) (a : Pure.Model.Tok)
    (k : sizeOf a ≤ n) (v : f a) : cut n f a :=
  recover n h a k v

theorem selector_fixed (f) : Q.holds f ↔ holds policy SelectorUnions.K Tags.initial f :=
  original f

theorem selector_both {n w} (d : n ≠ SelectorUnions.K) (e : w ≠ Fibre.hi) {f} (h : Pure.Model.Closed f) :
    (holds policy SelectorUnions.K Tags.initial f ↔ holds (add policy n w) SelectorUnions.K Tags.initial f) ∧
    (holds policy SelectorUnions.K Tags.initial f → Increasing (fun j => cut j f) ∧
      limit (fun j => cut j f) = f ∧ ∀ j, holds policy SelectorUnions.K Tags.initial (cut j f) ∧
        holds (add policy n w) SelectorUnions.K Tags.initial (cut j f)) :=
  recoveryBoth d e h

theorem selector_unions :
    Stable Q.holds ∧ Q.holds Selector.left ∧ Q.holds Selector.right ∧
    ¬ Q.holds (Square.joinD Selector.left Selector.right) ∧ ¬ Interval.stable Q.holds :=
  SelectorUnions.Control.separation

theorem selector_exclusion {n c r a f} (o : Ty.ok 0 n) (g : check true n)
    (z : covers (Exact.scope SelectorUnions.K) true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r :=
  SelectorUnions.noRule o g z p v

theorem selector_signs (s) : covers s true SelectorUnions.Control.N ↔ s false SelectorUnions.K ∧ s true SelectorUnions.K :=
  SelectorUnions.Control.signs s

theorem selector_example {c r a f} (p : Has 0 [] c (.arr a SelectorUnions.Control.N))
    (v : Has 0 [] r (Interaction.recursion SelectorUnions.Control.N f)) : ¬ Algebra.Law SelectorUnions.Control.N c r :=
  SelectorUnions.Control.exclusion p v

theorem selector_inhabited :
    Has 0 [] (.lam SelectorUnions.Control.N (.var 0)) (.arr SelectorUnions.Control.N SelectorUnions.Control.N) ∧
    Has 0 [] (SelectorUnions.Control.reader (.var 0)) (Interaction.recursion SelectorUnions.Control.N (.var 0)) ∧
    Has 0 [] (E SelectorUnions.Control.N) (.arr (P SelectorUnions.Control.N) SelectorUnions.Control.N) ∧
    Has 0 [] (SelectorUnions.Control.reader (P (.var 0))) (RType SelectorUnions.Control.N) :=
  SelectorUnions.Control.inhabited

theorem selector_guarded {c a} (p : Has 0 [] c (.arr a SelectorUnions.Control.N)) :
    let W := add policy SelectorUnions.Control.N (start SelectorUnions.Control.N c)
    agrees W SelectorUnions.Control.τ SelectorUnions.Control.σ ∧ W SelectorUnions.Control.N (interp W SelectorUnions.Control.hole SelectorUnions.Control.σ) ∧
    ∀ ρ, agrees W SelectorUnions.Control.τ ρ → ∀ v, holds W (.all Pattern.B) ρ v →
      holds W (Ty.put 0 SelectorUnions.Control.hole Pattern.B) ρ (Tags.ap v (Diagonal.tag SelectorUnions.Control.hole (coded SelectorUnions.Control.τ))) :=
  SelectorUnions.Control.guardedSite p

end SelectorUnions

section ChildTransform
open F17.PositiveEncoding F17.ChildTransform

/- The transfer to the word type is a separate mathematical argument. -/
theorem changed_typed {j t d} (hj : Has 0 [] j (builder W))
    (ht : Has 0 [] t (param handlerTy)) (hd : Has 0 [] d (param W)) :
    Has 0 [] (via j t d) (.arr N N) :=
  viaTyped hj ht hd

theorem changed_child {s h z m} (q : F17.Stream.Case N N z s h) (p : ChildHead m) :
    ¬ Conv (ChildTransform.body s) m :=
  notChild q p

theorem changed_base {s h} (q : Next s h) : ¬ Conv (ChildTransform.body s) (var 1) :=
  notBase q

theorem changed_case {Γ z s h t} (p : Fibre.Body t) (a : Returning.endsAt 0 t = true) :
    ¬ Cases Γ (.all t) z s h :=
  noCases p a

theorem changed_word {Γ z s h} : ¬ Cases Γ W z s h :=
  noWordCases

open F17.Stream in
theorem changed_zero : Has 0 [] ChildTransform.zero N ∧
    Has 0 [] (lam cell (lam (seq N) (lam N (var 2)))) (selector N N) ∧
    Conv (app (app (app (lam cell (lam (seq N) (lam N (var 2)))) (var 0)) (var 1)) ChildTransform.zero)
      (var 0) :=
  firstAlone

end ChildTransform

section MixedSelectors
open F17.MixedSelectors F17.Diagonal F17.ProperSubtree

theorem mixed_recovery (n s) : Recovers n (cut n s) :=
  MixedSelectors.recover n s

theorem mixed_fixed (s f) : L s f ↔ F L L s f :=
  MixedSelectors.fixedPoint s f

theorem mixed_both {n w} (d : MixedSelectors.free n) (e : w ≠ Fibre.hi)
    (s) {f} (h : Pure.Model.Closed f) :
    (holds policy (ty s) Tags.initial f ↔ holds (add policy n w) (ty s) Tags.initial f) ∧
    (holds policy (ty s) Tags.initial f →
      SelectorUnions.Increasing (fun m => cut m s f) ∧
      SelectorUnions.limit (fun m => cut m s f) = f ∧
      ∀ m, holds policy (ty s) Tags.initial (cut m s f) ∧
        holds (add policy n w) (ty s) Tags.initial (cut m s f)) :=
  MixedSelectors.recoveryBoth d e s h

theorem mixed_exclusion {n c r a f} (o : Ty.ok 0 n) (g : check true n) (z : covers scope true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r :=
  MixedSelectors.noRule o g z p v

theorem mixed_literal (s) : ¬ MixedSelectors.Boundary.pasted (ty s)
    (interp MixedSelectors.Boundary.pasted (ty s) Tags.initial) :=
  MixedSelectors.Boundary.literalFailure s

theorem mixed_guarded {c a} (p : Has 0 [] c (.arr a MixedSelectors.Control.N)) :
    MixedSelectors.Control.SiteAt policy ∧
      MixedSelectors.Control.SiteAt (add policy MixedSelectors.Control.N (start MixedSelectors.Control.N c)) :=
  MixedSelectors.Control.checkedSite p

theorem mixed_programs :
    Has 0 [] (.lam MixedSelectors.Control.N (.var 0)) (.arr MixedSelectors.Control.N MixedSelectors.Control.N) ∧
    Has 0 [] (MixedSelectors.Control.reader (.var 0)) (Interaction.recursion MixedSelectors.Control.N (.var 0)) ∧
    Has 0 [] (E MixedSelectors.Control.N) (.arr (P MixedSelectors.Control.N) MixedSelectors.Control.N) ∧
    Has 0 [] (MixedSelectors.Control.reader (P (.var 0))) (RType MixedSelectors.Control.N) :=
  MixedSelectors.Control.inhabited

open F17.MixedSelectors.Inhabited in
theorem mixed_signs (s) : covers s true M ↔
    s false I ∧ s false MixedSelectors.K ∧ s true I ∧ s true MixedSelectors.K :=
  MixedSelectors.Inhabited.signs s

open F17.MixedSelectors.Inhabited in
theorem mixed_inhabited : Has 0 [] seed M ∧ Has 0 [] codeM (.arr (Scott.G M) M) ∧
    Has 0 [] readM (Interaction.recursion M (Scott.G (.var 0))) :=
  MixedSelectors.Inhabited.inhabited

open F17.MixedSelectors.Inhabited in
theorem mixed_constructor : Conv (app codeM (Scott.inZero M)) seed ∧
    Conv (app codeM (app (Scott.inSucc M) (var 0))) (var 0) :=
  MixedSelectors.Inhabited.codeActs

open F17.MixedSelectors.Inhabited in
theorem mixed_option {c r} (p : Has 0 [] c (.arr (Scott.G M) M))
    (v : Has 0 [] r (Scott.recTy M)) : ¬ Algebra.Law M c r :=
  MixedSelectors.Inhabited.exclusion p v

end MixedSelectors

section DirectCall
open F17.ChildTransform F17.ChildTransform.DirectCall F17.PositiveEncoding

theorem direct_typed {q d : Tm} (hq : Has 0 [] q (param (.var 0)))
    (hd : Has 0 [] d (param W)) : Has 0 [] (step q d) (.arr N N) :=
  DirectCall.stepTyped hq hd

theorem direct_body {q d : Tm} (hq : Has 0 [] q (param (.var 0)))
    (hd : Has 0 [] d (param W)) :
    Conv (ChildTransform.body (step q d))
      (app (app (app (inst (var 0) N) (useAt q 0)) (useAt d 0)) (var 2)) :=
  DirectCall.stepBody hq hd

theorem direct_remaining {s h z} (p : F17.Stream.Case N N z s h) :
    (¬ Conv (ChildTransform.body s) (var 1)) ∧
      ∀ m, ChildHead m → ¬ Conv (ChildTransform.body s) m :=
  DirectCall.remaining p

/- The three tests are conditional on normal forms and typing transfers.
   The two binary comparisons in the application to W are proved on paper. -/
theorem direct_handler {m : Tests.Model} {sn : m.child}
    (p : m.Facts) (tr : m.Transfers sn) (outer : m.Outer sn) :
    ∃ l i, m.fresh i l ∧
      (∃ V r d y, m.applyK l V r d y = m.t) ∧ m.second i l :=
  Tests.Model.sameHandler p tr outer

theorem direct_control :
    ∃ (m : Tests.Model) (sn : m.child), m.Facts ∧ m.Transfers sn ∧ m.Outer sn :=
  Tests.Control.inhabited

end DirectCall

section FiniteSelectors
open F17.FiniteSelectors F17.Diagonal F17.ProperSubtree

theorem selectors_recovery (J n s) : MixedSelectors.Recovers n (cut J n s) :=
  FiniteSelectors.recover J n s

theorem selectors_fixed (J s f) : L J s f ↔ F J (L J) (L J) s f :=
  FiniteSelectors.fixedPoint J s f

theorem selectors_both {J n w} (d : FiniteSelectors.free J n) (e : w ≠ Fibre.hi)
    (s) {f} (h : Pure.Model.Closed f) :
    (holds (policy J) (sel s) Tags.initial f ↔ holds (add (policy J) n w) (sel s) Tags.initial f) ∧
    (holds (policy J) (sel s) Tags.initial f →
      SelectorUnions.Increasing (fun m => cut J m s f) ∧
      SelectorUnions.limit (fun m => cut J m s f) = f ∧
      ∀ m, holds (policy J) (sel s) Tags.initial (cut J m s f) ∧
        holds (add (policy J) n w) (sel s) Tags.initial (cut J m s f)) :=
  FiniteSelectors.recoveryBoth d e s h

theorem selectors_policies {J n c a} (o : Ty.ok 0 n) (d : FiniteSelectors.free J n)
    (g : check true n) (z : covers (scope J) true n) (p : Has 0 [] c (.arr a n)) :
    accepts (policy J) (policy J) ∧
    holds (add (policy J) n (start n c)) n Tags.initial (start n c) ∧
    accepts (add (policy J) n (start n c)) (add (policy J) n (start n c)) :=
  FiniteSelectors.policies o d g z p

theorem selectors_given {J n c r a f} (o : Ty.ok 0 n) (g : check true n)
    (z : covers (scope J) true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (Interaction.recursion n f)) : ¬ Algebra.Law n c r :=
  FiniteSelectors.finiteNoRule o g z p v

theorem selectors_exclusion {n c r a f} (o : Ty.ok 0 n) (g : check true n)
    (z : covers selectors true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (Interaction.recursion n f)) : ¬ Algebra.Law n c r :=
  FiniteSelectors.noRule o g z p v

open F17.FiniteSelectors.Carrier in
theorem selectors_signs (J) (s : Scope) : covers s true (M J) ↔
    (∀ j ∈ J, s true (sel j)) ∧ (∀ j ∈ J, s false (sel j)) :=
  FiniteSelectors.Carrier.signs J s

open F17.FiniteSelectors.Carrier F17.FiniteSelectors.Programs in
theorem selectors_inhabited (J) :
    Has 0 [] (seed J) (M J) ∧ Has 0 [] (codeM J) (.arr (Scott.G (M J)) (M J)) ∧
    Has 0 [] (readM J) (Interaction.recursion (M J) (Scott.G (.var 0))) :=
  FiniteSelectors.Programs.inhabited J

open F17.FiniteSelectors.Carrier F17.FiniteSelectors.Programs in
theorem selectors_constructor (J) :
    Conv (app (codeM J) (Scott.inZero (M J))) (seed J) ∧
    Conv (app (codeM J) (app (Scott.inSucc (M J)) (var 0))) (var 0) :=
  FiniteSelectors.Programs.codeActs J

open F17.FiniteSelectors.Carrier in
theorem selectors_option (J) {c r} (p : Has 0 [] c (.arr (Scott.G (M J)) (M J)))
    (v : Has 0 [] r (Scott.recTy (M J))) : ¬ Algebra.Law (M J) c r :=
  FiniteSelectors.Programs.excluded J p v

open F17.FiniteSelectors.Carrier F17.FiniteSelectors.Control in
theorem selectors_guarded {c a} (p : Has 0 [] c (.arr a (M sample))) :
    SiteAt (policy sample) ∧ SiteAt (add (policy sample) (M sample) (start (M sample) c)) :=
  FiniteSelectors.Control.checkedSite p

open F17.FiniteSelectors.Boundary in
theorem selectors_cross (J) :
    ((Q J 0).holds pulse ↔ 3 ∈ J) ∧ ¬ ProperSubtree.Both.Q.holds pulse :=
  FiniteSelectors.Boundary.cross J

theorem selectors_stale : ¬ accepts FiniteSelectors.Control.stale FiniteSelectors.Control.stale :=
  FiniteSelectors.Control.staleFailure

end FiniteSelectors

/-! Closed witnesses to the local tests, and the boundary at the open
recursion equation. The source programs are in OpenResidual.Case and
FiniteSpecialisation.Reader. -/
namespace Retractions

section Cases
open F17.OpenResidual

theorem case_programs : Has 0 [] zero N ∧ Has 0 [] succ (.arr N N) ∧
    Has 0 [] pred (.arr N N) ∧ Has 0 [] choose (.all (caseTy (.var 0))) :=
  ⟨zeroTyped, succTyped, predTyped, chooseTyped⟩

theorem case_equations : Conv (app pred (app succ (var 0))) (var 0) ∧
    Conv (test zero) (var 2) ∧ Conv (test (app succ (var 0))) (app (var 1) (var 0)) :=
  ⟨predSucc, first, next⟩

theorem same_positions : Stream.Case N N zero succ (answer Stream.cell) :=
  samePosition

theorem proper_successor : Embeds 0 N N succ pred ∧ ¬ LeftInv succ pred :=
  proper

theorem stream_split : Embeds 0 (P T) T (Stream.code N N zero succ)
    (Stream.decode N N (answer Stream.cell)) := boxSplit

theorem stream_not_iso : Axes.Mutual 0 (P T) T ∧ ¬ Axes.Isomorphic 0 (P T) T :=
  ⟨both, different⟩

end Cases

section Readers
open F17.FiniteSpecialisation

theorem reader_programs (p) : Has 0 [] (C p) (.arr (R p (T p)) (T p)) ∧
    Has 0 [] (D p) (.arr (T p) (R p (T p))) :=
  typed p

theorem reader_equation (p) : Conv (app (D p) (app (C p) (var 0))) (var 0) :=
  recovery p

theorem reader_split (p) : Embeds 0 (R p (T p)) (T p) (C p) (D p) :=
  readerSplit p

theorem reader_inhabited (p) : Has 0 [] (seed p) (T p) := inhabited p

theorem mutual_without_iso :
    Axes.Mutual 0 (P (T true)) (T true) ∧ ¬ Axes.Isomorphic 0 (P (T true)) (T true) :=
  mutualReader

theorem open_pair : BooleanPairing.Pair 0 (T false) node left right := pairing

theorem open_trees (k) (f g : Paths.Word k → Bool) :
    Has 0 [T false, T false] (Paths.raw (T false) node k f) (T false) ∧
    (Conv (Paths.raw (T false) node k f) (Paths.raw (T false) node k g) ↔ f = g) :=
  atDepth k f g

theorem two_samples_miss : ¬ Conv (app (C false) BooleanPairing.flat)
    (app (C false) (BooleanPairing.fork (T false))) :=
  retainsFunction

theorem reader_no_rule (p) {c r b f}
    (hc : Has 0 [] c (.arr b (T p))) (hr : Has 0 [] r (Interaction.recursion (T p) f)) :
    ¬ Algebra.Law (T p) c r := noRecursor p hc hr

theorem no_finite_schedule (s : List Ty) (r : Ty) (start : r ∈ s)
    (live : ∀ a ∈ s, W a ∈ s) : False :=
  noSchedule s r start live

end Readers

open F17.BooleanPairing in
theorem binary_open {n t c r} (h : Ty.ok n t) (hc : Has n [] c (.arr (F t) t))
    (hr : Has n [] r (.all (body t))) (e : law t c r) :
    Embeds n (F t) t c (decoder t r) := fromOpen h hc hr e

open F17.BooleanPairing in
theorem tree_node_fails {d b} (hd : Has 0 [] d (.arr (tree b) (tree b))) :
    ¬ Conv (app d (node b)) (var 0) := noFirst hd

end Retractions

namespace CallTests

open F17.BooleanPairing F17.BooleanPairing.Witness in
theorem empty_pairing :
    Has 0 [] emptyMap (.arr T zero) ∧
    Pair 0 T (pack T C) (projMap 1) (projMap 0) ∧
    Embeds 0 (F T) T C D ∧
    Has 0 [] one (.all (body T)) ∧ equation T C one ∧
    (∀ c r, Has 0 [] c (.arr (F T) T) → Has 0 [] r (.all (body T)) → ¬ law T c r) :=
  BooleanPairing.Witness.separation

open F17.BooleanPairing.Witness in
theorem approximations (k) :
    Conv (app (runAt (approx (k+1))) (app C (var 0))) (rhs (approx k)) ∧
    ¬ Conv (runAt (approx (k+1))) (runAt (approx k)) :=
  finiteDepth k

open F17.FiniteSpecialisation in
theorem incomparable (b) (a : Pure.Model.Tok) (i j) :
    Pure.Model.Ent (Paths.orbit pathPair b a i) (Paths.orbit pathPair b a j) → i = j :=
  Paths.antichain pathPair b a i j

theorem positive_result {n t c r} (p : OpenResidual.PositiveResult t)
    (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t)) :
    ¬ Algebra.Law t c r := OpenResidual.noLaw p hc hr

theorem stream_no_rule {n t c r} (hc : Has n [] c (.arr (P (Stream.box t)) (Stream.box t)))
    (hr : Has n [] r (RType (Stream.box t))) :
    ¬ Algebra.Law (Stream.box t) c r := OpenResidual.noBox hc hr

open F17.OpenResidual.Observed in
theorem observation_types :
    Has 0 [] C (.arr (P T) T) ∧ Has 0 [] R rTy ∧
    Has 2 ctx lhs (.var 1) ∧ Has 2 ctx rhs (.var 1) :=
  ⟨cTyped, rTyped, leftTyped, rightTyped⟩

open F17.OpenResidual.Observed in
theorem one_observation : Conv lhs rhs := compute

open F17.SelectorArrows F17.ProperSubtree in
theorem arrow_admission (J) :
    accepts (policy J) (policy J) ↔ Nested J := SelectorArrows.admission J

open F17.SelectorArrows F17.ProperSubtree F17.Diagonal in
theorem arrow_components {n c r a f} (o : Ty.ok 0 n) (g : check true n)
    (z : covers members true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r := SelectorArrows.noRule o g z p v

open F17.OffSpine in
theorem h_zero {c r a f} (p : Has 0 [] c (.arr a N))
    (z : Has 0 [] r (Interaction.recursion N f)) :
    ¬ Algebra.Law N c r := Transfer.noRule p z

open F17.OffSpine in
theorem h_zero_control :
    Has 0 [] constructor (.arr N N) ∧ ∃ r, Has 0 [] r (Interaction.recursion N (.var 0)) :=
  Transfer.inhabited

open F17.UnsafeGuard.Shared in
theorem shared_inputs {T D : Type} (bot : D) (C : D → Prop) {W V : Policy T D}
    (zero : C bot) (color : ∃ y, C y ∧ y ≠ bot)
    (valid : ∀ t, tagOK bot C (W t) (V t)) : covers W V ∧ moves W V :=
  instances bot C zero color valid

end CallTests

end FrontierResearch

namespace FrontierResearch.StageTests
open F17 F17.Tm

/- The split on T(U) has to work on an arbitrary open t, not only on C p. -/
open FiniteSpecialisation in
theorem at_target {u e d} (h : Embeds 0 (Relative.T u) u e d) :
    ∃ c r, Has 0 [] c (.arr (P u) u) ∧ Has 0 [] r (RType u) ∧ Algebra.Law u c r :=
  ⟨_,_,AtTarget.ct h.target h.code (AtTarget.rt h.target h.decode),
    AtTarget.rt h.target h.decode,AtTarget.law h.target h.code h.decode h.left⟩

open FiniteSpecialisation in
theorem reader_targets (p : Bool) {e d} :
    ¬ Embeds 0 (Relative.T (T p)) (T p) e d :=
  fun h => AtTarget.readers p h.code h.decode h.left

open FiniteSpecialisation in
theorem mixed_targets {b e d} (line : Paths.Mixed.Line b) :
    ¬ Embeds 0 (Relative.T (.all b)) (.all b) e d := by
  intro h
  obtain ⟨_,_,hc,hr,law⟩ := at_target h
  exact Paths.Mixed.quantified line hc hr law

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem joint_reader :
    Has 0 [] Joint.make (.arr (Joint.P N) N) ∧ Has 0 [] decode (.arr N (Joint.P N)) ∧
    Has 0 [] runI (.all (.arr (Joint.K a) (.arr N a))) ∧
    Conv testD (var 0) ∧ Conv lhs rhs :=
  ⟨types.1,types.2.1,types.2.2,split,iterateLaw⟩

/- Only the last semantic contradiction. The trace is a separate premise. -/
open OpenResidual.Observed OpenResidual.Shadow in
theorem no_trace {c r} (hc : Has 0 [] c (.arr (P T) T)) (hr : Has 0 [] r (RType T))
    (v : Nat → Pure.Model.D) (h : v 0 = root c r)
    (e : ∀ i, v i = Diagonal.grow (v (i+1))) : False :=
  noTrace hc hr v h e

open Diagonal in
theorem critical_constructor {n c r a f m b} (o : Ty.ok 0 n)
    (z : ProperSubtree.covers FiniteSelectors.selectors true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (Interaction.recursion n f)) (h : Algebra.Law n c r)
    (u : Has 0 [] m (.arr b n)) (e : start n c = start n m) :
    atSite n false m ∧ ¬ check true n :=
  BooleanPairing.Unsafe.selectorsAtBottom o z p v h u e

open BooleanPairing.Unsafe.Example BooleanPairing.Head in
theorem fixed_head (k) {r f} (v : Has 0 [] r (Interaction.recursion T f)) :
    ¬ Algebra.Law T (shell (hole k)) r :=
  BooleanPairing.Head.noRule k v

open BooleanPairing BooleanPairing.Unsafe.Example BooleanPairing.Head in
theorem fixed_split :
    Embeds 0 (F T) T encoder D ∧
    ∀ r, Has 0 [] r (.all (body T)) → ¬ law T encoder r :=
  ⟨readerHead,BooleanPairing.Head.separation.2.2.2⟩

open Paths.Descent in
theorem diagonal {t c r x} (hr : Has 0 [] r (Rec t)) (law : Algebra.Law t c r)
    (h : Pure.Model.Closed x) (m : pass t x)
    (u : ∀ i, Height.sub (stage (Stream.Raw.value c) i) x) : False :=
  noBound hr law h m u

open Paths.Descent in
theorem quiet_boolean {t c r} (h : quiet t) (hc : Has 0 [] c (.arr (F t) t))
    (hr : Has 0 [] r (Rec t)) : ¬ Algebra.Law t c r :=
  noRule h hc hr

open Paths.Descent in
theorem mixed_boolean {b c r} (h : Paths.Mixed.Line b)
    (hc : Has 0 [] c (.arr (F (.all b)) (.all b))) (hr : Has 0 [] r (Rec (.all b))) :
    ¬ Algebra.Law (.all b) c r :=
  Paths.Mixed.boolean h hc hr

theorem mixed_quantified {b c r} (h : Paths.Mixed.Line b)
    (hc : Has 0 [] c (.arr (P (.all b)) (.all b))) (hr : Has 0 [] r (RType (.all b))) :
    ¬ Algebra.Law (.all b) c r :=
  Paths.Mixed.quantified h hc hr

open Paths.Mixed Paths.Mixed.Boundary in
theorem unbounded_sequence {t} (e : Paths.Descent.ends 0 t) :
    rises (seq t) ∧
    (∀ i, Pure.Model.Closed (seq t i) ∧ test (carrier t) Tags.initial (seq t i)) ∧
    ¬ ∃ y, test (carrier t) Tags.initial y ∧ ∀ i, Height.sub (seq t i) y :=
  ⟨increasingSeq t,admittedSeq e,fun ⟨_,h,u⟩ => unbounded e h u⟩

open SharedIteration Paths.Descent in
theorem iterator_bound {t c r x} {z : Tags.Codes} {W : Tags.World}
    (hc : Has 0 [] c (.arr (F t) t)) (hr : Has 0 [] r (Iter t)) (law : Law t c r)
    (w : W 0) (cx : Pure.Model.Closed x) (m : Tags.holds z W t Tags.initial x)
    (u : ∀ i, Height.sub (stage (Stream.Raw.value c) i) x) : False :=
  SharedIteration.noBound hc hr law w cx m u

open FiniteSpecialisation.Binary Paths.Descent SharedIteration in
theorem actual_stages (z : Tags.Codes) (W : Tags.World) (w : W 0) :
    BooleanPairing.Pair 0 N (BooleanPairing.pack N make)
      (BooleanPairing.proj N decode 1) (BooleanPairing.proj N decode 0) ∧
    Has 0 [] runI (Iter N) ∧ Law N make runI ∧
    (∀ i, Pure.Model.Closed (stage (Stream.Raw.value make) i) ∧
      Tags.holds z W N Tags.initial (stage (Stream.Raw.value make) i)) ∧
    ¬ ∃ x, Pure.Model.Closed x ∧ Tags.holds z W N Tags.initial x ∧
      ∀ i, Height.sub (stage (Stream.Raw.value make) i) x :=
  exampleStages z W w

open FiniteSpecialisation.Binary Paths.Descent in
theorem strict_stages (k : Nat) :
    stage (Stream.Raw.value make) (k+1) ≠ stage (Stream.Raw.value make) k :=
  SharedIteration.separated k

open FiniteSpecialisation.Binary in
theorem binary_reader :
    Embeds 0 (BooleanPairing.F N) N make decode ∧
    Has 1 [F N, K FiniteSpecialisation.a] lhs FiniteSpecialisation.a ∧
    Has 1 [F N, K FiniteSpecialisation.a] rhs FiniteSpecialisation.a :=
  ⟨reader,openTypes⟩

theorem closed_reader {n c r a f} (o : Ty.ok 0 n) (g : Diagonal.check true n)
    (z : ProperSubtree.covers SelectorReader.scope true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (Interaction.recursion n f)) : ¬ Algebra.Law n c r :=
  SelectorReader.noRule o g z p v

open SelectorReader.Carrier SelectorReader in
theorem closed_reader_control :
    Has 0 [] Programs.seed M ∧ Has 0 [] Programs.codeM (.arr (Scott.G M) M) ∧
    Has 0 [] Programs.readM (Interaction.recursion M (Scott.G (.var 0))) ∧
    ∀ c r, Has 0 [] c (.arr (Scott.G M) M) →
      Has 0 [] r (Interaction.recursion M (Scott.G (.var 0))) → ¬ Algebra.Law M c r :=
  SelectorReader.Control.newCase

theorem reader_cases {Γ t z s h} (p : ChildTransform.ReaderFamily.Reader t) :
    ¬ ChildTransform.Cases Γ (.all t) z s h :=
  ChildTransform.ReaderFamily.noReaderCases p

open OffSpine.Arity in
theorem fixed_arity (d : Nat) {c r a f} (p : Has 0 [] c (.arr a (carrier d)))
    (v : Has 0 [] r (Interaction.recursion (carrier d) f)) :
    ¬ Algebra.Law (carrier d) c r :=
  OffSpine.Arity.noRule d p v

open OffSpine.Arity in
theorem arity_control (d : Nat) :
    Has 0 [] (.lam (carrier d) (.var 0)) (.arr (carrier d) (carrier d)) ∧
    ∃ r, Has 0 [] r (Interaction.recursion (carrier d) (.var 0)) :=
  OffSpine.Arity.inhabited d

open UnsafeGuard.Endo in
theorem steady_transfer {D T : Type} (ap : D → D → D) (code : T → D)
    {W V : Policy T D} (p : lifts W V) {z : Test D} {j : Vec D}
    (sj : steady j) (ok : reader ap code V z j) : reader ap code W z j :=
  readerTransfer ap code p sj ok

open F17.OffSpine F17.OffSpine.Arity F17.OffSpine.Arity.Mixed F17.Arrays F17.OffSpine.Transfer in
theorem mixed_mask (d y i σ n) :
    ¬rel (tests d y i) type (ext 0 (Answer d (cap d)) σ) (some (cap d)) n (lift row) :=
  noLift d y i σ n

open F17.OffSpine.Routing in
theorem command_typing (n) : Has 0 [] (build n) (.arr carrier carrier) :=
  typed n

open F17.OffSpine.Routing in
theorem sample_ports {xs : List Word} (len : 2 ≤ xs.length) (nd : xs.Nodup) :
    ∃ j : Word → Port, ∀ t, OffSpine.Arity.Small xs.length
      (fun i => ∃ w ∈ xs, i = index w ∧ coord w (j w) = t) :=
  sample len nd

open FiniteSpecialisation.Binary in
theorem iterator_control :
    Has 0 [] Guard.control (.all (BooleanPairing.body N)) :=
  Guard.typed

open FiniteSpecialisation.Binary in
theorem iterator_same_input {c r f}
    (eq : Diagonal.start N c = Diagonal.start N make)
    (hr : Has 0 [] r (Interaction.recursion N f)) : ¬ Algebra.Law N c r :=
  Guard.sameStart eq hr

open FiniteSpecialisation.Binary in
theorem iterator_separation :
    Embeds 0 (BooleanPairing.F N) N make decode ∧
    BooleanPairing.Pair 0 N (BooleanPairing.pack N make)
      (BooleanPairing.proj N decode 1) (BooleanPairing.proj N decode 0) ∧
    Has 0 [] runI (SharedIteration.Iter N) ∧ SharedIteration.Law N make runI ∧
    Has 0 [] Guard.control (.all (BooleanPairing.body N)) ∧
    ∀ r, Has 0 [] r (.all (BooleanPairing.body N)) → ¬ BooleanPairing.law N make r :=
  ⟨reader,shared,types.2.2,iterateLaw,Guard.typed,fun _ => Guard.noFull⟩

open FiniteWatch in
theorem finite_test {h c r f} {l : List Ty}
    (o : (form h).ok 0) (u : Diagonal.rigid (form h))
    (a : ∀ i ∈ l, Ty.ok 0 i ∧ i ≠ form h)
    (hr : Has 0 [] r (Interaction.recursion (form h) f))
    (law : Algebra.Law (form h) c r) :
    ¬ Diagonal.holds (V (form h) l (Diagonal.start (form h) c))
      (form h) Tags.initial (Diagonal.start (form h) c) :=
  fails o u a hr law

open FiniteSpecialisation.Joint in
theorem joint_heads {v c r f} (hv : Probes.Shape v)
    (eq : Diagonal.start N c = Diagonal.start N (Probes.shell v))
    (hr : Has 0 [] r (Interaction.recursion N f)) : ¬ Algebra.Law N c r :=
  Probes.sameStart hv eq hr

open FiniteSpecialisation.Joint in
theorem joint_control : Has 0 [] Probes.control (RType N) := Probes.inhabited

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem joint_separation :
    Has 0 [] Probes.second (.arr (Joint.P N) N) ∧ Has 0 [] decode (.arr N (Joint.P N)) ∧
    Has 0 [] runI (.all (.arr (Joint.K a) (.arr N a))) ∧
    Has 0 [Joint.P N] Probes.read2 (Joint.P N) ∧
    Has 1 [Joint.P N,Joint.K a] Probes.lhs2 a ∧ Has 1 [Joint.P N,Joint.K a] rhs a ∧
    Conv Probes.read2 (var 0) ∧ Conv Probes.lhs2 rhs ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N Joint.make r ∧ ¬ Algebra.Law N Probes.second r :=
  ⟨Probes.typed2,types.2.1,types.2.2,Probes.open2.1,Probes.open2.2.1,Probes.open2.2.2,
    Probes.split2,Probes.iterate2,fun _ r => ⟨Probes.noJoint r,Probes.noSecond r⟩⟩

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem open_query_reader :
    Has 0 [] OpenQueries.ctor (.arr (Joint.P N) N) ∧ Has 0 [] decode (.arr N (Joint.P N)) ∧
    Has 0 [] runI (.all (.arr (Joint.K a) (.arr N a))) ∧
    Has 0 [Joint.P N] OpenQueries.read (Joint.P N) ∧
    Has 1 [Joint.P N,Joint.K a] OpenQueries.fold a ∧ Has 1 [Joint.P N,Joint.K a] rhs a ∧
    Conv OpenQueries.read (var 0) ∧ Conv OpenQueries.fold rhs :=
  ⟨OpenQueries.typed,types.2.1,types.2.2,OpenQueries.openTypes.1,
    OpenQueries.openTypes.2.1,OpenQueries.openTypes.2.2,OpenQueries.recover,OpenQueries.iterate⟩

open FiniteSpecialisation.Joint in
theorem open_query_escape :
    Diagonal.holds Diagonal.full N Tags.initial OpenQueries.w ∧
    ∀ l, OpenQueries.good l →
      ¬ Diagonal.holds (FiniteWatch.V N l OpenQueries.w) N Tags.initial OpenQueries.w :=
  OpenQueries.control.2.2.2.2.2

open FiniteSpecialisation.Joint in
theorem handler_test {l c r f} (a : OpenQueries.good l)
    (hr : Has 0 [] r (Interaction.recursion N f)) (law : Algebra.Law N c r) :
    ¬ Diagonal.holds (Active.W l (Diagonal.start N c)) N Tags.initial (Diagonal.start N c) :=
  Active.necessary a hr law

open FiniteSpecialisation.Joint in
theorem handler_paths {m s c r f} (hm : Active.Path 2 1 6 m) (hs : Active.Path 1 1 6 s)
    (eq : Diagonal.start N c = Diagonal.start N (Active.block m s))
    (hr : Has 0 [] r (Interaction.recursion N f)) : ¬ Algebra.Law N c r :=
  Active.sameStart hm hs eq hr

open FiniteSpecialisation.Joint in
theorem open_query_limit :
    OpenQueries.good Active.tests ∧
    Diagonal.holds (Active.W Active.tests OpenQueries.w) N Tags.initial OpenQueries.w ∧
    Has 0 [] Probes.control (RType N) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N OpenQueries.ctor r :=
  ⟨Active.allowed,Active.passes Active.pathFirst Active.pathLast _,Probes.inhabited,
    fun _ => Active.noRule⟩

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem two_requests :
    Has 0 [] Active.deeper (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] Active.read2 (Joint.P N) ∧ Has 1 [Joint.P N,Joint.K a] Active.fold2 a ∧
    Conv Active.read2 (var 0) ∧ Conv Active.fold2 rhs ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N Active.deeper r :=
  Active.deeperControl

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem live_reader :
    Has 0 [] Live.ctor (.arr (Joint.P N) N) ∧ Has 0 [] decode (.arr N (Joint.P N)) ∧
    Has 0 [] runI (.all (.arr (Joint.K a) (.arr N a))) ∧
    Has 0 [Joint.P N] Live.read (Joint.P N) ∧
    Has 1 [Joint.P N,Joint.K a] Live.fold a ∧ Has 1 [Joint.P N,Joint.K a] rhs a ∧
    Conv Live.read (var 0) ∧ Conv Live.fold rhs :=
  ⟨Live.typed,types.2.1,types.2.2,Live.openTypes.1,
    Live.openTypes.2.1,Live.openTypes.2.2,Live.recover,Live.iterate⟩

open FiniteSpecialisation.Joint in
theorem sample_test {xs l c r f} (g : OpenQueries.good l)
    (d : ∀ x ∈ xs, Live.detectable l x)
    (hr : Has 0 [] r (Interaction.recursion N f)) (law : Algebra.Law N c r) :
    ¬ Diagonal.holds (Live.policy xs (Diagonal.start N c)) N Tags.initial (Diagonal.start N c) :=
  Live.necessary g d hr law

open FiniteSpecialisation.Joint in
theorem live_escape {xs l} (g : OpenQueries.good l) (d : ∀ x ∈ xs, Live.detectable l x) :
    ¬ Diagonal.holds (Live.policy xs Live.w) N Tags.initial Live.w :=
  Live.fails g d

open FiniteSpecialisation.Joint in
theorem both_tests :
    Diagonal.holds Diagonal.full N Tags.initial Live.w ∧
    ∀ l, OpenQueries.good l →
      ¬ Diagonal.holds (FiniteWatch.V N l Live.w) N Tags.initial Live.w ∧
      ¬ Diagonal.holds (Active.W l Live.w) N Tags.initial Live.w :=
  Live.control.2.2.2.2.2

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem fresh_control :
    Has 0 [] Fresh.param Fresh.shape ∧ Fresh.onlyVars Fresh.param = true ∧
    Has 0 [Joint.P N] Fresh.original N ∧ Has 0 [Joint.P N] (app Live.ctor (var 0)) N ∧
    Has 0 [Joint.P N,Joint.P (Diagonal.other N),.arr (Diagonal.other N) N] (app Fresh.shadow (var 0)) N ∧
    Conv Fresh.original (app Live.ctor (var 0)) :=
  ⟨Fresh.typed,Fresh.uses,Fresh.inputs.1,Fresh.inputs.2.1,Fresh.inputs.2.2,Fresh.restored⟩

open FiniteSpecialisation.Joint in
theorem fresh_semantics {r} (hr : Has 0 [] r (RType N)) :
    Diagonal.holds Fresh.W N Tags.initial Fresh.w ∧
    Diagonal.answer.holds (Fresh.root r) ∧
    ∀ z : Nat → Pure.Model.D, z 0 = Fresh.root r →
      (∀ i, z i = Diagonal.grow (z (i+1))) → False :=
  ⟨Fresh.passes,Fresh.accessible hr,Fresh.noTrace hr⟩

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem fresh_edge :
    Has 1 Fresh.ctx Fresh.input N ∧ Has 1 Fresh.ctx Fresh.headCall (.arr N a) ∧
    Has 1 Fresh.ctx Fresh.tailCall (.arr N a) ∧ Fresh.link Fresh.headCall Fresh.tailCall :=
  Fresh.oneEdge

open FiniteSpecialisation.Joint in
theorem fresh_no_calls {r} (hr : Has 0 [] r (RType N)) :
    ¬ ∃ u : Nat → Tm, u 0 = Algebra.foldAt r ∧
      ∀ i, ∃ f q, Conv (app (u i) Fresh.input) (Fresh.literalCall f (u (i+1)) q) :=
  Fresh.noCalls hr

open Pure.Model Diagonal in
theorem exact_cut {n : Ty} {c r f W} {S : D → Prop} {p}
    (o : n.ok 0) (law : Algebra.Law n c r) (hr : Has 0 [] r (Interaction.recursion n f))
    (k : ProperSubtree.accepts W W) (free : ∀ q, W (other n) q)
    (cp : Closed p) (sp : S p) (input : holds W n Tags.initial (Tags.ap (raw n c) p)) :
    ∃ v q, ExactStep.Cut W n f r S v q ∧
      ∀ z, Closed z → S z → ¬ q.holds (Tags.ap (raw n c) z) :=
  ExactStep.family o law hr k free cp sp input

open Pure.Model Diagonal in
theorem exact_samples {n : Ty} {c r f} {bad : D → Prop} (o : n.ok 0) (rig : rigid n)
    (hr : Has 0 [] r (Interaction.recursion n f)) (law : Algebra.Law n c r)
    (reject : ∀ x, bad x → Closed x ∧
      ¬ holds (ExactStep.allow n (start n c) bad) n Tags.initial x) :
    ¬ holds (ExactStep.allow n (start n c) bad) n Tags.initial (start n c) :=
  ExactStep.samples o rig hr law reject

theorem exact_control (l) :
    (FiniteWatch.observe l).test Fibre.hi ∧ Fibre.hi ≠ Joins.identity :=
  ExactStep.control l

open FiniteSpecialisation.Joint in
theorem layered_control (d) :
    Layered.ready Layered.W ∧ Layered.separates Layered.W N Live.ctor ∧
    Layered.holds Layered.W N Tags.initial Layered.seed Layered.w ∧
    Layered.W N 0 N (Layered.chosen d) ∧ (Layered.chosen d).holds (Layered.probe d) ∧
    ¬ Layered.holds Layered.W N Tags.initial Layered.seed (Layered.probe d) :=
  ⟨Layered.readyOf Layered.passes,Layered.separation,Layered.passes,
    Layered.chosenOK d,.inr rfl,Layered.probeFails d⟩

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem live_exclusion {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N Live.ctor r :=
  Layered.noRule (f := Joint.P a) hr

open FiniteSpecialisation.Joint in
theorem live_inhabited :
    Has 0 [] Probes.control (RType N) ∧ ¬ Algebra.Law N Live.ctor Probes.control ∧
    Conv Live.read (var 0) ∧ Conv Live.fold rhs :=
  ⟨Probes.inhabited,live_exclusion Probes.inhabited,Live.recover,Live.iterate⟩

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem reply_control :
    Has 4 Layered.ΓD ReplyRange.reply (H a) ∧
    Has 0 [] ReplyRange.ctor (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] ReplyRange.read (Joint.P N) ∧
    Has 1 [Joint.P N,Joint.K a] ReplyRange.fold a ∧
    Conv ReplyRange.read (var 0) ∧ Conv ReplyRange.fold rhs :=
  ⟨ReplyRange.replyTyped,ReplyRange.typed,ReplyRange.equations⟩

open FiniteSpecialisation ReplyRange in
theorem reply_read :
    Layered.Good assignment Layered.ΓD tags env ∧ env 4 = Tags.bot ∧ env 10 = Tags.bot ∧
    Layered.W (Layered.stamp a) 1 (Layered.large a) Layered.diagnostic ∧
    Tags.val reply tags env = Layered.read ∧
    ∀ y, Pure.Model.Closed y → ¬ Layered.diagnostic.holds
      (Layered.run (Layered.run (Layered.probe a) (Tags.codes.get 1)
        (Diagonal.code (Layered.stamp a))) (Tags.val reply tags env) y) :=
  ⟨good,rfl,rfl,permitted,equal,fun _ cy => fails cy⟩

open Pure.Model Layered in
theorem reply_range {t : Ty} {b v} (c : Closed b)
    (e : ∀ y, Closed y → (name t).holds y → (name (large t)).holds (Tags.ap b y))
    (image : ∀ z, Closed z → (name (large t)).holds z →
      ∃ y, Closed y ∧ (name t).holds y ∧ Tags.ap v (constant z) = Tags.ap b y) :
    v ≠ Layered.read :=
  ReplyRange.bounded c e image

open FiniteSpecialisation.Joint in
theorem reply_family {m T e u r f}
    (fact : Layered.Request.Factors m T e u)
    (hr : Has 0 [] r (Interaction.recursion N f)) :
    ¬ Algebra.Law N (Layered.Request.ctor m) r :=
  Layered.Request.noRecursor fact hr

open FiniteSpecialisation.Joint in
theorem pointwise_exclusion {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N ReplyRange.ctor r :=
  ReplyFunctions.excludes hr

open FiniteSpecialisation.Joint in
theorem pointwise_control :
    Has 0 [] Probes.control (RType N) ∧
    Conv ReplyRange.read (var 0) ∧ Conv ReplyRange.fold rhs ∧
    Tags.val ReplyRange.reply ReplyRange.tags ReplyRange.env = Layered.read ∧
    ¬ Algebra.Law N ReplyRange.ctor Probes.control :=
  ReplyFunctions.control

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem reply_tag {m x y l r f} (ht : Has 4 Layered.ΓD m (H a))
    (eq : Conv m (lam (Q a) (Joint.call (var 0) a x y l)))
    (hr : Has 0 [] r (Interaction.recursion N f)) :
    ¬ Algebra.Law N (Layered.Request.ctor m) r :=
  ReplyFunctions.byTagExcludes ht eq hr

open FiniteSpecialisation FiniteSpecialisation.Joint ReplyFunctions in
theorem factor_boundary :
    Has 4 Layered.ΓD simple (H a) ∧
    (∀ T e u, ¬ Layered.Request.Factors simple T e u) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N (Layered.Request.ctor simple) r :=
  ⟨simpleTyped,fun _ _ _ => noFactor,fun _ => simpleExcludes⟩

open FiniteSpecialisation.Joint in
theorem growth_criterion {m r f} (h : ReplyGrowth.Covers m)
    (hr : Has 0 [] r (Interaction.recursion N f)) :
    ¬ Algebra.Law N (Layered.Request.ctor m) r :=
  ReplyGrowth.exclude h hr

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem package_call {m E x y l r} (ht : Has 4 Layered.ΓD m (H a))
    (e : Conv m (ReplyGrowth.direct E x y l)) (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (Layered.Request.ctor m) r :=
  ReplyGrowth.allTypes (body := Joint.P a) ht e hr

open FiniteSpecialisation FiniteSpecialisation.Joint ReplyGrowth in
theorem compound_example :
    Has 4 Layered.ΓD exampleReply (H a) ∧
    Has 0 [] exampleCtor (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] recover (Joint.P N) ∧
    Has 1 [Joint.P N,Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs ∧
    (∀ T e u, ¬ Layered.Request.Factors exampleReply T e u) ∧
    (∀ f g l, ¬ Conv exampleReply (direct a f g l)) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N exampleCtor r :=
  ⟨typed,equations.1,equations.2.1,equations.2.2.1,equations.2.2.2.1,
    equations.2.2.2.2,outside.1,outside.2,fun _ => excludes⟩

open Pure.Model FiniteSpecialisation FiniteSpecialisation.Joint ReplyGrowth in
theorem constant_limit (sample : Layered.Sample) (t d B Z) :
    Has 4 Layered.ΓD wrapped (H a) ∧
    Layered.Good (Layered.add (Layered.name (Layered.large t))
      (Layered.add Z (Layered.add B (Layered.add (Layered.name d) Layered.seed))))
      Layered.ΓD tags (env sample.value) ∧
    (∀ z, Closed z → Tags.ap (Tags.val wrapped tags (env sample.value)) (Layered.constant z) =
      Tags.ap sample.value (Layered.constant z)) ∧
    (Covers wrapped → False) :=
  ⟨wrappedTyped,good sample t d B Z,fun _ => agrees sample.legal,noCoverage⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered ReplyFinite in
theorem finite_reply {m r} (h : Has 4 ΓD m (H a))
    (p : ∀ {d B Z ζ s}, Good (add (name (large d))
      (add (name Z) (add (name B) (add (name d) seed)))) ΓD ζ s →
      ζ 0 = Tags.codes.get 1 → FiniteUse (Tags.val m ζ s))
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (Request.ctor m) r :=
  exclusion (body := Joint.P a) h p hr

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem reply_syntax {m b r} (h : Has 4 Layered.ΓD m (H a))
    (e : Conv m (lam (Q a) b)) (p : ReplyFinite.check 0 0 b = true)
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (Layered.Request.ctor m) r :=
  ReplyFinite.excludes (body := Joint.P a) h e p hr

open FiniteSpecialisation.Joint in
theorem wrapped_exclusion {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (Layered.Request.ctor ReplyGrowth.wrapped) r ∧
    ¬ Algebra.Law N (Layered.Request.ctor ReplyFinite.older) r :=
  ⟨ReplyFinite.wrapped hr,ReplyFinite.olderExclusion hr⟩

open FiniteSpecialisation FiniteSpecialisation.Joint ReplyFinite in
theorem wrapped_control :
    Has 0 [] (Layered.Request.ctor ReplyGrowth.wrapped) (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] recover (Joint.P N) ∧
    Has 1 [Joint.P N,Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs ∧
    Has 0 [] Probes.control (RType N) ∧
    ¬ Algebra.Law N (Layered.Request.ctor ReplyGrowth.wrapped) Probes.control :=
  controls

open ReplyFinite in
theorem all_tags :
    Layered.Good ReplyRange.assignment Layered.ΓD ReplyRange.tags Pointwise.env ∧
    Tags.val ReplyRange.reply ReplyRange.tags Pointwise.env = handler ∧
    ¬ FiniteUse (Tags.val ReplyRange.reply ReplyRange.tags Pointwise.env) :=
  ⟨Pointwise.good,Pointwise.equal,Pointwise.infinite⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered ReplyFinite in
theorem combined_reply {m r} (h : Has 4 ΓD m (H a)) (f : Ty → Ty)
    (fresh : ∀ d, d ≠ large (f d))
    (p : ∀ {d B Z ζ s}, Good (add (name (large (f d)))
      (add (name Z) (add (name B) (add (name d) seed)))) ΓD ζ s →
      ζ 0 = Tags.codes.get 1 →
      FiniteUse (Tags.val m ζ s) ∨ Tags.ap (Tags.val m ζ s) Tags.bot = Tags.bot ∨
        ReplyGrowth.Bounded (f d) (Tags.val m ζ s))
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (Request.ctor m) r :=
  Request.noRule (f := Joint.P a) (combined h f fresh p) hr

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem reply_necessary {m r} (ht : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N))
    (law : Algebra.Law N (Request.ctor m) r) (sample : Sample) :
    ∃ d, ∀ t, d ≠ large t → ReplyArguments.Copies m sample d t :=
  ReplyArguments.necessary (f := Joint.P a) ht hr law sample

open Layered ReplyArguments in
theorem three_tests_fail (d t) :
    (∃ B Z ζ s, Good (add (name (large t)) (add (name Z) (add (name B) (add (name d) seed))))
      ΓD ζ s ∧ ζ 0 = Tags.codes.get 1 ∧
      ¬ (ReplyFinite.FiniteUse (Tags.val reply ζ s) ∨ Tags.ap (Tags.val reply ζ s) Tags.bot = Tags.bot ∨
        ReplyGrowth.Bounded t (Tags.val reply ζ s))) ∧
    ¬ Copies reply ReplyFinite.sample d t :=
  gap d t

open FiniteSpecialisation.Joint in
theorem argument_exclusion {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N ReplyArguments.make r :=
  ReplyArguments.excludesAgain hr

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem argument_control :
    Has 4 Layered.ΓD ReplyArguments.reply (H a) ∧
    Has 0 [] ReplyArguments.make (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] ReplyArguments.recover (Joint.P N) ∧
    Has 1 [Joint.P N,Joint.K a] ReplyArguments.iterate a ∧
    Conv ReplyArguments.recover (var 0) ∧ Conv ReplyArguments.iterate rhs ∧
    Has 0 [] Probes.control (RType N) ∧ ¬ Algebra.Law N ReplyArguments.make Probes.control :=
  ⟨ReplyArguments.typed,ReplyArguments.controls.1,ReplyArguments.controls.2.1,
    ReplyArguments.controls.2.2.1,ReplyArguments.controls.2.2.2.1,ReplyArguments.controls.2.2.2.2,
    Probes.inhabited,ReplyArguments.excludes Probes.inhabited⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem without_outer_handler {m u r} (h : Has 4 ΓD m (H a)) (e : Conv m u)
    (hu : Has 4 ΓD u (H a)) (p : Cofinal.avoid 9 u = true)
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (Request.ctor m) r :=
  Cofinal.avoids h e hu p hr

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem earlier_results {m r} (h : Has 4 ΓD m (H a)) (p : Cofinal.Via m (H a))
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (Request.ctor m) r :=
  Cofinal.excludes h p hr

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem handler_necessary {m r} (h : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N))
    (law : Algebra.Law N (Request.ctor m) r) :
    ∃ d, ∀ t, d ≠ large t → Cofinal.witness m d t :=
  Cofinal.necessary h hr law

open FiniteSpecialisation FiniteSpecialisation.Joint in
theorem handler_limit : Cofinal.witness ReplyRange.reply a a ∧
    ¬ Cofinal.Via ReplyRange.reply (H a) :=
  Cofinal.limitation

open Layered Cofinal.Example in
theorem nonconstant_pair (t d : Ty) :
    Good (add (name (large t)) (add (name FiniteSpecialisation.a)
      (add (name FiniteSpecialisation.a) (add (name d) seed)))) ΓD ReplyGrowth.tags env ∧
    ¬ (ReplyFinite.FiniteUse actual ∨ Tags.ap actual Tags.bot = Tags.bot ∨
      ReplyGrowth.Bounded t actual) ∧
    Tags.ap actual (ReplyArguments.inspect Tags.bot) ≠ Tags.ap actual (ReplyArguments.inspect yes) :=
  ⟨good t d, Cofinal.Example.none t, distinguishes⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Cofinal.Example in
theorem cofinal_control :
    Has 4 ΓD reply (H a) ∧ Cofinal.avoid 9 reply = true ∧
    Has 0 [] (Request.ctor reply) (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] recover (Joint.P N) ∧
    Has 1 [Joint.P N, Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs ∧
    Has 0 [] Probes.control (RType N) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N (Request.ctor reply) r :=
  ⟨typed,rfl,controls.1,controls.2.1,controls.2.2.1,controls.2.2.2.1,controls.2.2.2.2,
    Probes.inhabited,fun _ h => exclude h⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem fixed_prefix {m r} (h : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N))
    (law : Algebra.Law N (Request.ctor m) r) (sample : Sample) :
    FixedPrefix.Required m sample :=
  FixedPrefix.necessary (f := Joint.P a) h hr law sample

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem fixed_handler {m r} (h : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N))
    (law : Algebra.Law N (Request.ctor m) r) :
    FixedPrefix.Persistent m :=
  FixedPrefix.persist h (fixed_prefix h hr law ReplyFinite.sample)

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem masked_handler {m u r} (h : Has 4 ΓD m (H a)) (e : Conv m u)
    (hu : Has 4 ΓD u (H a)) (p : FixedPrefix.masked 9 10 u = true)
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (Request.ctor m) r :=
  FixedPrefix.excludes h e hu p hr

open FiniteSpecialisation FiniteSpecialisation.Joint Layered FixedPrefix.Example in
theorem gated_control :
    Has 4 ΓD gate (H a) ∧ FixedPrefix.masked 9 10 gate = true ∧
    Has 0 [] (Request.ctor gate) (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] recover (Joint.P N) ∧
    Has 1 [Joint.P N, Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs ∧
    Has 0 [] Probes.control (RType N) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N (Request.ctor gate) r :=
  ⟨typed,rfl,controls.1,controls.2.1,controls.2.2.1,controls.2.2.2.1,controls.2.2.2.2,
    Probes.inhabited,fun _ h => exclude h⟩

open FiniteSpecialisation FiniteSpecialisation.Joint FixedPrefix.Example in
theorem outside_transfer :
    ReplyArguments.Copies gate ReplyFinite.sample a a ∧
    ¬ Cofinal.Via gate (H a) ∧ ¬ FixedPrefix.Required gate ReplyFinite.sample :=
  outside

open FiniteSpecialisation FiniteSpecialisation.Joint Layered FixedPrefix.Separation in
theorem single_sample :
    Has 4 ΓD gate (H a) ∧ (∀ d t, ReplyArguments.Copies gate sample d t) ∧
    ¬ FixedPrefix.Required gate sample :=
  ⟨typed,copies,misses⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem every_handler {m r} (h : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N))
    (law : Algebra.Law N (Request.ctor m) r) :
    ∃ d B ζ s, Good (add (name B) (add (name d) seed)) ΓK ζ s ∧ s 5 = Tags.bot ∧
      ∀ T j w, Pure.Model.Closed w → low (H a) (add (name T) seed) w →
        Paired.Extends m d B ζ s T j w :=
  Paired.necessary (f := Joint.P a) h hr law

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem child_arguments {m u r} (h : Has 4 ΓD m (H a)) (e : Conv m u)
    (hu : Has 4 ΓD u (H a)) (p : Paired.Guard.covered 9 4 10 0 u = true)
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (Request.ctor m) r :=
  Paired.Guard.excludes h e hu p hr

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Paired.Choice in
theorem selecting_child :
    Has 4 ΓD reply (H a) ∧ Paired.Guard.covered 9 4 10 0 reply = true ∧
    Has 0 [] (Request.ctor reply) (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] recover (Joint.P N) ∧
    Has 1 [Joint.P N, Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs ∧
    Has 0 [] Probes.control (RType N) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N (Request.ctor reply) r :=
  ⟨typed,rfl,controls.1,controls.2.1,controls.2.2.1,controls.2.2.2.1,controls.2.2.2.2,
    Probes.inhabited,fun _ h => excluded h⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Paired.Choice in
theorem child_scope :
    ReplyArguments.Copies reply ReplyFinite.sample a a ∧
    ¬ Cofinal.Via reply (H a) ∧
    ¬ ∃ u, Conv reply u ∧ Has 4 ΓD u (H a) ∧ FixedPrefix.masked 9 10 u = true :=
  outside

open Layered Paired.Choice in
theorem old_sample :
    FixedPrefix.Required reply FixedPrefix.Separation.sample ∧
    (∀ d B ζ s T, ¬ Paired.Extends reply d B ζ s T 0 FixedPrefix.Separation.sample.value) ∧
    ¬ Paired.Required reply :=
  ⟨previousTest,fun _ _ _ _ _ => failsAt,excludedTest⟩

open Layered FiniteSpecialisation.Joint in
theorem tag_limit :
    ∃ n, Pure.Model.Closed n ∧ Paired.Silent n ∧ low N seed n ∧ Tags.ap n Fibre.hi ≠ Tags.bot :=
  Paired.leak

open Layered FiniteSpecialisation.Joint in
theorem bottom_probe (t j v b) :
    ¬ holds (Paired.policy v) N Tags.initial seed ((Paired.emptyTrial t j).probe b) :=
  Paired.bottomControl _ _ _ _

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem bottom_child {m r} (h : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N))
    (law : Algebra.Law N (Request.ctor m) r) :
    ∃ d B ζ s, Good (add (name B) (add (name d) seed)) ΓK ζ s ∧ s 5 = Tags.bot ∧
      ∀ T j w, Pure.Model.Closed w → low (H a) (add (name T) seed) w →
        BottomChild.Extends m d B ζ s T j w :=
  BottomChild.necessary (f := Joint.P a) h hr law

open Layered in
theorem keep_descriptions {m} (p : BottomChild.Required m) : Paired.Required m :=
  BottomChild.forget p

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem local_arguments {m u r} (h : Has 4 ΓD m (H a)) (e : Conv m u)
    (hu : Has 4 ΓD u (H a)) (p : BottomChild.Guard.covered 9 4 10 u = true)
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (Request.ctor m) r :=
  BottomChild.Guard.excludes h e hu p hr

open FiniteSpecialisation FiniteSpecialisation.Joint Layered BottomChild.Local in
theorem local_child :
    Has 4 ΓD reply (H a) ∧ BottomChild.Guard.covered 9 4 10 reply = true ∧
    Has 0 [] BottomChild.Local.make (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] recover (Joint.P N) ∧
    Has 1 [Joint.P N, Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs ∧
    Has 0 [] Probes.control (RType N) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N BottomChild.Local.make r :=
  ⟨typed,now,controls.1,controls.2.1,controls.2.2.1,controls.2.2.2.1,controls.2.2.2.2,
    Probes.inhabited,fun _ h => excluded h⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered BottomChild.Local in
theorem local_separation :
    Paired.Guard.covered 9 4 10 0 reply = false ∧
    ¬ ∃ u, Conv reply u ∧ Has 4 ΓD u (H a) ∧ Paired.Guard.covered 9 4 10 0 u = true :=
  ⟨old,outside⟩

open Layered BottomChild.Local in
theorem off_tag_change :
    Good assignment ΓD ReplyRange.tags (env Layered.read) ∧
    Good assignment ΓD ReplyRange.tags (env Tags.bot) ∧
    Paired.Silent child ∧ (env Layered.read) 4 = child ∧ (env Layered.read) 10 = Tags.bot ∧
    Pure.Model.Closed outer ∧
    Tags.ap (Tags.val reply ReplyRange.tags (env Layered.read)) outer = Layered.read ∧
    Tags.ap (Tags.val reply ReplyRange.tags (env Tags.bot)) outer = Tags.bot ∧
    Tags.val reply ReplyRange.tags (env Layered.read) ≠ Tags.val reply ReplyRange.tags (env Tags.bot) :=
  ⟨original,changed,silent,rfl,rfl,oc,evaluate original.r,evaluate changed.r,different⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem arbitrary_reply {m r} (h : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N)) :
    Has 0 [] (Request.ctor m) (.arr (Joint.P N) N) ∧ ¬ Algebra.Law N (Request.ctor m) r :=
  ⟨(show Request.Shape m from ⟨reader,h⟩).ctorType,Rows.exclusion h hr⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem one_observation {m r} (h : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N)) :
    ¬ Rows.Required id m ∧ ¬ Algebra.Law N (Request.ctor m) r :=
  ⟨Rows.allImpossible h,Rows.byOne h hr⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem extension_family (R : Tags.Can → Tags.Can) {m r} (h : Has 4 ΓD m (H a))
    (hr : Has 0 [] r (RType N)) (law : Algebra.Law N (Request.ctor m) r) :
    Rows.Required R m :=
  Rows.necessary (f := Joint.P a) R h hr law

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem shared_maps {d s} (h : Rows.Extra id d s) :
    (∀ x, Pure.Model.Closed x → (name d).holds (Tags.ap (s 2) x)) ∧
    (∀ x, Pure.Model.Closed x → (name d).holds x → Tags.ap (s 1) x = Tags.bot) ∧
    (∀ X, low (Joint.L a) (add X seed) (s 0)) :=
  Rows.projections h

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem total_map_test {t π ζ s m} (ht : Has 4 ΓD m (H a))
    (v : Good (add (name (large t)) π) ΓD ζ s) (f : Refine.TotalMap π s)
    (pn : s 10 = Tags.bot) (nn : s 4 = Tags.bot) :
    Tags.val m ζ s ≠ ReplyFinite.handler :=
  Refine.misses ht v f pn nn

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem pointwise_limit :
    Has 4 ΓD ReplyRange.reply (H a) ∧
    Good ReplyRange.assignment ΓD ReplyRange.tags ReplyFinite.Pointwise.env ∧ ReplyFinite.Pointwise.env 4 = Tags.bot ∧ ReplyFinite.Pointwise.env 10 = Tags.bot ∧
    Tags.val ReplyRange.reply ReplyRange.tags ReplyFinite.Pointwise.env = ReplyFinite.handler ∧
    ¬ Refine.TotalMap (add (name a) (add (name a) (add (name a) seed))) ReplyFinite.Pointwise.env :=
  Rows.pointwise

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem shell_controls :
    Has 0 [] (Request.ctor ReplyRange.reply) (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] ReplyRange.read (Joint.P N) ∧
    Has 1 [Joint.P N,FiniteSpecialisation.Joint.K a] ReplyRange.fold a ∧
    Conv ReplyRange.read (.var 0) ∧ Conv ReplyRange.fold rhs ∧
    Has 0 [] Probes.control (RType N) ∧
    ¬ Algebra.Law N (Request.ctor ReplyRange.reply) Probes.control :=
  Rows.controls

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem row_inhabited :
    Good ReplyRange.assignment ΓD ReplyRange.tags Stream.Raw.empty ∧
    Refine.TotalMap (add (name a) (add (name a) (add (name a) seed))) Stream.Raw.empty ∧
    Rows.Extra id a Stream.Raw.empty :=
  Rows.inhabited

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Layered.CombinedCalls in
theorem combined_calls {m r} (p : Expr m (.var 3)) (hr : Has 0 [] r (RType N)) :
    Has 0 [] (Family.ctor m) (.arr (Joint.P N) N) ∧ ¬ Algebra.Law N (Family.ctor m) r :=
  ⟨Family.ctorType p,Family.exclusion p hr⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Layered.CombinedCalls in
theorem combined_output {m} (p : Expr m (.var 3)) :
    Layered.Rows.holds (Layered.Rows.policy id (Family.output m)) N
      Tags.initial seed Layered.Rows.init (Family.output m) :=
  Family.passes p

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Layered.CombinedCalls in
theorem later_variable {m S π ζ s t j} (ht : Has 4 ΓD m (H (.var 1)))
    (v : Good (add S (add (name (large t)) π)) ΓD ζ s)
    (pn : s 10 = Tags.bot) (nn : s 4 = Tags.bot) (tag : ζ 1 = Tags.codes.get (j+2)) :
    Tags.val m ζ s ≠ FixedPrefix.Separation.read :=
  singleZ ht v pn nn tag

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Layered.CombinedCalls in
theorem call_examples :
    (∀ m, Has 4 ΓD m (H a) → Expr (app (var 2) (leaf a m)) (.var 3)) ∧
    Expr plain (.var 3) ∧ Expr repeatD (.var 3) ∧ Expr (app atArrow plain) (.var 3) ∧
    Expr body (.var 3) ∧ Conv body expanded :=
  ⟨fun _ h => original h,noCalls,repeated,compound,two,twoCalls.2.2.2.2.2⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Layered.CombinedCalls in
theorem two_call_equations :
    Has 0 [] CombinedCalls.make (.arr (Joint.P N) N) ∧
    Has 0 [Joint.P N] recover (Joint.P N) ∧ Has 1 [Joint.P N,Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs ∧ Has 0 [] Probes.control (RType N) ∧
    ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N CombinedCalls.make r :=
  ⟨controls.1,controls.2.1,controls.2.2.1,controls.2.2.2.1,controls.2.2.2.2.1,
    controls.2.2.2.2.2,fun _ h => twoExcluded h⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Layered.CombinedCalls in
theorem outside_check :
    CombinedCalls.outside 4 combine = true ∧ CombinedCalls.outside 4 atD = false ∧
    CombinedCalls.outside 4 atZ = false ∧ CombinedCalls.outside 4 (.inst (.var 3) N) = false ∧
    CombinedCalls.outside 4 (.inst (.var 3) (.arr N N)) = true ∧
    CombinedCalls.outside 4 (.lam N (.var 5)) = false ∧
    CombinedCalls.outside 4 (.gen (.inst (.var 3) N)) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered Layered.CombinedCalls in
theorem every_child_call {out τ ζ σ S T π δ ρ s j}
    (v : CombinedCalls.Context out 4 ΓD τ ζ σ (add S (add T π)) δ ρ s)
    (z : (Paired.domain (trial j) 0).holds (ρ 4))
    (pn : s 10 = Tags.bot) (nn : s 4 = Tags.bot)
    (same : δ (j+1,F17.Cofinal.total) 3 = π 1)
    (oldB : ζ 2 ≠ Tags.codes.get (j+2)) (oldA : ζ 3 ≠ Tags.codes.get (j+2))
    (E m) (ok : Ty.ok 4 E) (h : Has 4 ΓD m (H E)) :
    Layered.Rows.holds (Layered.Rows.policy id out) E σ (add S (add T π)) δ (Layered.val (leaf E m) (Diagonal.coded τ) ζ ρ s) :=
  allCalls v z pn nn same oldB oldA E m ok h

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem literal_term :
    Has 0 [] LiteralTest.term LiteralTest.ty ∧ Has 0 [] LiteralTest.short LiteralTest.ty ∧
    Conv LiteralTest.term LiteralTest.short :=
  ⟨LiteralTest.typed,LiteralTest.contracted⟩

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem literal_test {R v} (c : Pure.Model.Closed v) :
    LiteralTest.passes R v LiteralTest.ty (raw N LiteralTest.short) ↔
      Layered.Rows.holds (Layered.Rows.policy R v) N Tags.initial seed Layered.Rows.init v :=
  LiteralTest.shortTest c

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem literal_ready {R v} (c : Pure.Model.Closed v) :
    LiteralTest.passes R v LiteralTest.ty (raw N LiteralTest.short) ↔
      Layered.Rows.ready (Layered.Rows.policy R v) :=
  LiteralTest.readyTest c

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem literal_all_closed {R v} (c : Pure.Model.Closed v) :
    LiteralTest.passes R v LiteralTest.ty (raw N LiteralTest.short) ↔
      ∀ m t, Has 0 [] m t → LiteralTest.passes R v t (raw N m) :=
  (LiteralTest.shortTest c).trans ((LiteralTest.equivalence c).symm.trans (LiteralTest.allClosed c))

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem literal_controls (j) :
    LiteralTest.passes id Tags.bot LiteralTest.ty (raw N LiteralTest.term) ∧
    ¬ LiteralTest.passes id ((CombinedCalls.trial j).probe 0) LiteralTest.ty (raw N LiteralTest.term) :=
  LiteralTest.examples j

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem literal_actual {m} (p : CombinedCalls.Expr m (.var 3)) :
    LiteralTest.passes id (CombinedCalls.Family.output m) LiteralTest.ty (raw N LiteralTest.term) :=
  LiteralTest.afterAdmission p

open FiniteSpecialisation FiniteSpecialisation.Joint Layered in
theorem literal_request :
    Has 4 ΓD LiteralTest.normalA (.var 3) ∧ CombinedCalls.outside 4 LiteralTest.normalA = false ∧
    ∀ ξ ζ ρ s, ρ 10 = Tags.bot → Layered.val LiteralTest.normalA ξ ζ ρ s = Tags.bot :=
  LiteralTest.normalControl

open FiniteSpecialisation.Joint SelectedCalls in
theorem selected_rule :
    Has 0 [] recur TypeR ∧ Has 1 [F17.P N,Step FiniteSpecialisation.a] left FiniteSpecialisation.a ∧
    Has 1 [F17.P N,Step FiniteSpecialisation.a] right FiniteSpecialisation.a ∧ Conv left right :=
  ⟨typed.2.1,typed.2.2.1,typed.2.2.2,selected⟩

open FiniteSpecialisation.Joint SelectedCalls in
theorem selected_separation :
    Has 0 [] recur TypeR ∧ Conv left right ∧ Has 0 [] Probes.control (RType N) ∧
      ∀ r, Has 0 [] r (RType N) → ¬ Algebra.Law N make r :=
  separate

open SelectedCalls in
theorem selected_fresh {n Γ t s} (h : Has n (t :: P t :: Γ) s Sel) :
    ¬ Conv (child s t (var 1)) (var 0) :=
  fresh h

open FiniteSpecialisation.Joint SelectedCalls in
theorem selected_examples :
    Has 0 [] SelectedCalls.diagonal Sel ∧ Has 1 [FiniteSpecialisation.a] fixed Sel ∧
    Has 0 [F17.P N] diagonalInput N ∧ Conv diagonalInput (app (inst (var 0) (F17.P N)) (var 0)) ∧
    Has 1 [FiniteSpecialisation.a,F17.P N] fixedInput N ∧
    Conv fixedInput (app (inst (var 1) FiniteSpecialisation.a) (var 0)) ∧
    Has 0 [N] (child SelectedCalls.diagonal N constantInput) N ∧
    Conv (child SelectedCalls.diagonal N constantInput) (var 0) :=
  selectors

open SelectedAnswers in
theorem selected_answers {n Γ m b t}
    (hm : Has (n+1) (Ty.liftAt 0 t :: Ty.put 0 (t.liftAt 0) b :: Γ) m
      (.arr (answers b) Y)) :
    ¬ Conv (supplyTo m b (t.liftAt 0)) target :=
  impossible hm

open SelectedAnswers in
theorem selected_typing {n Γ m t b} (ht : Ty.ok n t) (hb : Ty.ok (n+2) b)
    (hm : Has (n+1) (t.liftAt 0 :: Ty.put 0 (t.liftAt 0) b :: Γ) m (.arr (answers b) Y)) :
    let u := t.liftAt 0
    let Δ := context u b Γ
    Has (n+1) Δ (offer b u) (answers b) ∧
    Has (n+1) Δ (supplyTo m b u) Y ∧ Has (n+1) Δ target Y :=
  typed ht hb hm

open SelectedAnswers in
theorem selected_reader {n Γ m t}
    (hm : Has (n+1) (Ty.liftAt 0 t :: P (t.liftAt 0) :: Γ) m
      (.arr (.arr SelectedCalls.Sel Y) Y)) :
    ¬ Conv (supplyTo m (P Y) (t.liftAt 0)) target :=
  reader hm

open SelectedAnswers in
theorem selected_controls :
    Has 2 Δ asked Y ∧ Has 2 Δ chosen Y ∧ Has 2 Δ target Y ∧
    Conv asked chosen ∧ ¬ Conv asked target ∧
    Has 2 Δ again Y ∧ Conv again target ∧
    Has 2 Δ (app visible (offer (P Y) Z)) Y ∧ Conv (app visible (offer (P Y) Z)) target :=
  controls

open SelectedCalls (Sel) in
open SelectedAnswers (Y) in
theorem actual_hidden {n t c r m Γ} (hc : Has n [] c (.arr (P t) t))
    (hr : Has n [] r (RType t)) (law : Algebra.Law t c r)
    (hm : Has (n+1) (t.liftAt 0 :: P (t.liftAt 0) :: Γ) m (.arr (.arr Sel Y) Y)) :
    ¬ Conv (ActualAnswers.left r m (t.liftAt 0)) (ActualAnswers.right r) :=
  ActualAnswers.impossible hc hr law hm

open ActualAnswers in
theorem actual_observations {n t c r} (hc : Has n [] c (.arr (P t) t))
    (hr : Has n [] r (RType t)) (law : Algebra.Law t c r) :
    Tags.holds Tags.codes Tags.Boundary.onlyZero t SelectedCalls.unrestricted
      (input c (probe t)) ∧
    Tags.ap (call t r) Tags.bot = Tags.bot ∧
    Tags.ap (call t r) (input c (probe t)) ≠ Tags.bot :=
  ⟨admitted hc,strict hr law,visible hr law⟩

open SelectedCalls (Sel) in
open SelectedAnswers (Y) in
open ActualAnswers in
theorem actual_typing {n t r m Γ} (ht : Ty.ok n t) (hr : Has n [] r (RType t))
    (hm : Has (n+1) (t.liftAt 0 :: P (t.liftAt 0) :: Γ) m (.arr (.arr Sel Y) Y)) :
    let u := t.liftAt 0
    let Δ := context u Γ
    Has (n+1) Δ (available r u) (.arr Sel Y) ∧
    Has (n+1) Δ (left r m u) Y ∧ Has (n+1) Δ (right r) Y :=
  ActualAnswers.typed ht hr hm

open ActualAnswers in
theorem actual_visible {n t r} (hr : Has n [] r (RType t)) (Γ) (v : Tm) :
    Has (n+1) (context (t.liftAt 0) Γ) (direct r)
      (.arr (.arr SelectedCalls.Sel SelectedAnswers.Y) SelectedAnswers.Y) ∧
    Conv (app (direct r) v) (right r) :=
  visibleStep hr Γ v

open FiniteSpecialisation.Joint ActualAnswers in
theorem actual_controls :
    Has 0 [] Probes.control (RType N) ∧
    Has 1 [N,F17.P N] SelectedAnswers.follow (.arr (.arr SelectedCalls.Sel SelectedAnswers.Y) SelectedAnswers.Y) ∧
    Has 1 (context N []) ask SelectedAnswers.Y ∧ Has 1 (context N []) chosen SelectedAnswers.Y ∧
    Conv ask chosen ∧ Has 1 (context N []) shown SelectedAnswers.Y ∧
    Conv shown (right Probes.control) ∧ ¬ Algebra.Law N make Probes.control :=
  ActualAnswers.controls

open RestrictedStep in
theorem restricted_head {t : Ty} {n Γ d m} (ok : safe d)
    (hm : Has (n+1) (P (t.liftAt 0) :: Γ) m (body (t.liftAt 0) d SelectedAnswers.Y)) (h) :
    ¬ Conv (offer (t.liftAt 0) d m) (head (t.liftAt 0) h) :=
  noHead ok hm h

open RestrictedStep in
theorem restricted_direct {t : Ty} {n Γ d m} (ok : safe d)
    (hm : Has (n+1) (P (t.liftAt 0) :: Γ) m (body (t.liftAt 0) d SelectedAnswers.Y)) {c r}
    (through : Conv (app (Algebra.foldAt r) (app (Algebra.under c) (var 0)))
      (offer (t.liftAt 0) d m)) : ¬ Algebra.Law t c r :=
  RestrictedStep.direct ok hm through

open RestrictedStep in
theorem restricted_constructor {n t c r d m Γ}
    (hr : Has n [] r (RType t)) (ok : safe d)
    (hm : Has (n+1) (P (Ty.liftAt 0 t) :: Γ) m (consumer (t.liftAt 0) d))
    (e : Conv (app (Algebra.foldAt r) (app (Algebra.under c) (var 0)))
      (useSelected r m (t.liftAt 0) d)) : ¬ Algebra.Law t c r :=
  onConstructor hr ok hm e

open RestrictedStep in
theorem restricted_answer {n t c r m Γ d} (hc : Has n [] c (.arr (P t) t))
    (hr : Has n [] r (RType t)) (law : Algebra.Law t c r) (ok : safe d)
    (hm : Has (n+1) (t.liftAt 0 :: P (t.liftAt 0) :: Γ) m (consumer (t.liftAt 0) d)) :
    ¬ Conv (recover r m (t.liftAt 0) d) (ActualAnswers.right r) :=
  RestrictedStep.impossible hc hr law ok hm

open RestrictedStep in
theorem restricted_type {n t r m Γ d} (ht : Ty.ok n t) (hr : Has n [] r (RType t))
    (hm : Has (n+1) (P (t.liftAt 0) :: Γ) m (consumer (t.liftAt 0) d)) :
    let u := t.liftAt 0
    let Δ := P u :: RAlg u SelectedAnswers.Y :: Γ
    Has (n+1) Δ (useSelected r m u d) SelectedAnswers.Y ∧
    Has (n+1) Δ (head u (Algebra.foldAt r)) SelectedAnswers.Y :=
  RestrictedStep.typed ht hr hm

open RestrictedStep in
theorem restore_step {n u} (hu : Ty.ok (n+1) u) (Γ) :
    Has (n+1) (RAlg u SelectedAnswers.Y :: Γ) (view u .both) (access u .both) ∧
    Has (n+1) (RAlg u SelectedAnswers.Y :: Γ) (restore u (view u .both)) (RAlg u SelectedAnswers.Y) ∧
    Conv (restore u (view u .both)) (var 0) :=
  ⟨viewTyped hu _ _,restoreTyped hu (viewTyped hu _ _),restored u⟩

open RestrictedStep in
theorem restricted_examples :
    Has 1 [P I] constantRequest (consumer I .constant) ∧
    Has 1 [.var 0] pairRequest (request Pair .forward) ∧
    Has 1 [.var 0,.var 0] applied Pair ∧ Has 1 [.var 0,.var 0] packed Pair ∧
    Conv applied packed :=
  ⟨constantTyped,RestrictedStep.pack⟩

open RestrictedStep in
theorem identity_fails (t) : ¬ (V t).holds
    (Tags.ap (Tags.ap (Tags.ap (Tags.ap step Tags.bot) Joins.identity) Tags.bot) pulse) :=
  badIdentity t

open DelayedInput in
theorem delayed_typing {n Γ m t} (h : Has n Γ m t) {ξ ρ σ i}
    (g : Pure.Model.Valid ξ) (r : Pure.Model.Valid ρ)
    (l : Tags.Allowed Tags.codes legal ξ) (p : FitsAt σ i Γ ρ) :
    (read t σ).mem i (Tags.val m ξ ρ) :=
  DelayedInput.typed h g r l p

open DelayedInput in
theorem delayed_feed {n t Γ m} (hm : Has n (P t :: Γ) m (.arr answers t)) :
    ¬ Conv (use t m) (feed t) :=
  noFeed hm

open DelayedInput in
theorem delayed_answer {n t Γ m} (hm : Has n (P t :: Γ) m (.arr answers SelectedAnswers.Y)) :
    ¬ Conv (use t m) (target t) :=
  DelayedInput.impossible hm

open DelayedInput in
theorem delayed_step {n t Γ m} (ht : Ty.ok (n+1) t)
    (hm : Has (n+1) (P t :: Γ) m (.arr answers (.arr (RAlg t SelectedAnswers.Y) SelectedAnswers.Y))) :
    ¬ Conv (use t m) (full t) :=
  DelayedInput.unrestricted ht hm

open DelayedInput in
theorem delayed_types {n t Γ m b} (ht : Ty.ok (n+1) t)
    (hm : Has (n+1) (P t :: Γ) m (.arr answers b)) :
    let Δ := context t Γ
    Has (n+1) Δ (use t m) b ∧ Has (n+1) Δ (offer t) answers ∧
    Has (n+1) Δ (feed t) t ∧ Has (n+1) Δ (target t) SelectedAnswers.Y ∧
    Has (n+1) [] (special t) (RAlg t SelectedAnswers.Y) ∧
    Has (n+1) Δ (full t) (.arr (RAlg t SelectedAnswers.Y) SelectedAnswers.Y) :=
  ⟨useTyped ht hm,(endpoints ht).1,(endpoints ht).2.1,(endpoints ht).2.2,
    specialTyped ht,fullTyped ht⟩

open DelayedInput in
open SelectedAnswers (Z Y follow) in
theorem delayed_controls :
    Has 2 [P Z] follow (.arr answers Y) ∧
    Has 2 (context Z []) chosen Y ∧ Conv (use Z follow) chosen ∧
    ¬ Conv (use Z follow) (target Z) ∧
    Has 2 [P Z] returnP (.arr answers Z) ∧ ¬ Conv (use Z returnP) (feed Z) ∧
    Has 2 [P Z] supplyStep (.arr answers (.arr (RAlg Z Y) Y)) ∧
    ¬ Conv (use Z supplyStep) (full Z) ∧
    Has 2 (context Z []) openUse (.arr (RAlg Z Y) Y) ∧ Conv openUse (full Z) :=
  DelayedInput.controls

open OpenPayload in
theorem payload_separate {n s Γ g a b}
    (hg : Has (n+1) Γ g (.arr (Ty.liftAt 0 b) atom))
    (ha : Has (n+1) (more s Γ) a (Ty.liftAt 0 b)) :
    Has (n+1) (more s Γ) (left g a) atom ∧ Has (n+1) (more s Γ) right atom ∧
    ¬ Conv (left g a) right :=
  ⟨(endpoints hg ha).1, (endpoints hg ha).2, separate hg ha⟩

open OpenPayload in
theorem payload_controls :
    Has 1 old (var 0) (.arr I atom) ∧ Has 1 (more I old) ident I ∧
    ¬ Conv (left (var 0) ident) right ∧
    Has 1 [] loose (.arr atom atom) ∧ Has 1 (more I []) right atom ∧
    Has 1 (more I []) (left loose right) atom ∧ Conv (left loose right) right :=
  OpenPayload.controls

open OpenPayload FiniteSpecialisation.Joint in
theorem payload_isolated :
    Has 1 [] h0 (.arr N atom) ∧ Has 1 [F17.P N] start atom ∧
    Has 1 [F17.P N] nextCall atom ∧ Conv start nextCall :=
  isolated

open OpenPayload FiniteSpecialisation.Joint in
theorem payload_step :
    Has 1 ctx step (RAlg N atom) ∧ Has 1 ctx specialize atom ∧
    Has 1 ctx required atom ∧ Conv specialize required :=
  stepTest

open SubstitutedReply in
theorem reply_substitution (τ ρ ξ r m) :
    Tags.val (SubstitutedReply.subst τ ρ m) ξ r = Tags.val m (labels τ ξ) (values ρ ξ r) :=
  evaluate τ ρ ξ r m

open SubstitutedReply FiniteSpecialisation in
theorem substituted_miss {n Δ τ ρ m} (u : Inputs n Δ τ ρ)
    (hm : Has 4 Layered.ΓD m (Joint.H a)) :
    ¬ Conv (SubstitutedReply.subst τ ρ m) (var 0) :=
  SubstitutedReply.miss u hm

open SubstitutedReply FiniteSpecialisation in
theorem reply_inputs :
    Inputs 0 (rest I) (useTypes I) regular ∧
    (∀ i t, Layered.ΓD[i]? = some t → Has 1 (target (rest a))
      (SubstitutedReply.diagonal i) (onTy (useTypes a) t)) :=
  ⟨exampleInputs, sameInputs⟩

open SubstitutedReply FiniteSpecialisation in
theorem reply_controls :
    Has 4 Layered.ΓD Joint.Live.reply (Joint.H a) ∧
    Has 1 (target (rest I)) apart (Joint.H a) ∧ Has 1 (target (rest I)) (var 0) (Joint.H a) ∧
    ¬ Conv apart (var 0) ∧
    Has 1 (target (rest a)) together (Joint.H a) ∧ Has 1 (target (rest a)) (var 0) (Joint.H a) ∧
    Conv together (var 0) :=
  SubstitutedReply.controls

open PairedRange FiniteSpecialisation in
theorem paired_miss {n Γ π ζ s t j m} (h : Has (n+1) Γ m (Joint.H a))
    (v : Layered.Good (Layered.add (Layered.name (Layered.large t)) π) Γ ζ s)
    (slots : PairedRange.Fits π Γ s) (tag : ζ 0 = Tags.codes.get (j+2)) :
    Tags.val m ζ s ≠ FixedPrefix.Separation.read :=
  PairedRange.miss h v slots tag

open PairedRange FiniteSpecialisation in
theorem paired_contexts :
    Layered.Good tests old tags env ∧ PairedRange.Fits Layered.seed old env ∧
    Has 2 old localRead (Joint.H a) ∧
    Tags.val localRead tags env ≠ FixedPrefix.Separation.read ∧
    Layered.Good tests late tags env ∧ ¬ PairedRange.Fits Layered.seed late env ∧
    Has 2 late (var 0) (Joint.H a) ∧
    Tags.val (var 0) tags env = FixedPrefix.Separation.read :=
  PairedRange.controls

open Layered.PairLaw FiniteSpecialisation in
theorem paired_law {c r} (hc : Has 0 [] c (.arr (Joint.P Joint.N) Joint.N))
    (hr : Has 0 [] r (Interaction.recursion Joint.N (Joint.P a))) (p : Member c) :
    ¬ Algebra.Law Joint.N c r :=
  criterion hc hr p

open Layered.PairLaw FiniteSpecialisation in
theorem paired_inhabited :
    Has 0 [] selectOne (.arr (Joint.P Joint.N) Joint.N) ∧ Member selectOne :=
  inhabited

open Layered.PairLaw FiniteSpecialisation in
theorem paired_outside (c j x) :
    ¬ holds (policy c) Joint.N initial Layered.seed init x ((Layered.CombinedCalls.trial j).probe 0) :=
  outside c j x

open Layered.PairLaw FiniteSpecialisation in
theorem paired_free (c) :
    policy c (Diagonal.other Joint.N) 0 (Layered.name a) (uniform (Layered.name a))
      (upper Cofinal.total) ∧ ∀ x y, (upper Cofinal.total).holds x y :=
  trueControl c

open Layered.PairLaw Pure.Model in
theorem paired_mixed (c) :
    Closed lowQ ∧ Closed highQ ∧
    Response c lowQ highQ (Tags.codes.get 2) (Tags.codes.get 2) ∧
    Response c lowQ highQ (Tags.codes.get 3) (Tags.codes.get 3) ∧
    ¬ (range c marked 0 lowQ highQ).holds (Tags.codes.get 2) (Tags.codes.get 3) :=
  mixed c

open Layered.PairLaw FiniteSpecialisation in
theorem joint_membership {c} (hc : Has 0 [] c (.arr (Joint.P Joint.N) Joint.N)) :
    Member c :=
  Filtered.member hc

open FiniteSpecialisation in
theorem joint_exclusion {c r} (hc : Has 0 [] c (.arr (Joint.P Joint.N) Joint.N))
    (hr : Has 0 [] r (Interaction.recursion Joint.N (Joint.P a))) :
    ¬ Algebra.Law Joint.N c r :=
  Layered.PairLaw.Filtered.exclusion hc hr

open Layered.PairLaw FiniteSpecialisation in
theorem joint_examples :
    Has 0 [] Joint.make (.arr (Joint.P Joint.N) Joint.N) ∧ Member Joint.make ∧
    Conv Joint.testD (var 0) ∧ Conv Joint.lhs Joint.rhs :=
  ⟨Joint.types.1,Filtered.member Joint.types.1,Joint.split,Joint.iterateLaw⟩

open Layered.PairLaw FiniteSpecialisation in
theorem joint_trial (c j) :
    Filtered.holds c j Joint.N initial Layered.seed init Layered.seed Layered.seed
      Tags.bot ((Layered.CombinedCalls.trial j).probe 0) ∧
    ∀ x, ¬ holds (policy c) Joint.N initial Layered.seed init x
      ((Layered.CombinedCalls.trial j).probe 0) :=
  ⟨Filtered.trialPass _ _ _ _ _ _ _,outside c j⟩

open ArbitraryCarrier in
theorem reader_predicate {n : Ty} {W c r} (o : n.ok 0) (a : Ready W n)
    (hc : Has 0 [] c (.arr (P n) n)) (hr : Has 0 [] r (RType n))
    (law : Algebra.Law n c r) {xs} (h : ∀ i, carrier W n (xs i)) :
    ∃ q, Trace W n c xs q ∧ inside W n q :=
  recursionTrace o a hc hr law h

open ArbitraryCarrier in
theorem reader_countable {n : Ty} {W c r} (o : n.ok 0) (a : Ready W n)
    (hc : Has 0 [] c (.arr (P n) n)) (hr : Has 0 [] r (RType n))
    (law : Algebra.Law n c r) (A) : ¬ dominates W n (inside W n) A :=
  noCountable o a hc hr law A

open ArbitraryCarrier in
theorem reader_iteration {n : Ty} {W c r} (o : n.ok 0) (a : Ready W n)
    (hc : Has 0 [] c (.arr (P n) n)) (hr : Has 0 [] r (iterator n (P (.var 0))))
    (law : iterLaw n c r) (A) : ¬ dominates W n (fun _ => True) A :=
  noTraceBound o a hc hr law A

open ArbitraryCarrier Diagonal in
theorem reader_policies (n) :
    Ready full n ∧ Ready ProperSubtree.Both.policy vv ∧
    dominates ProperSubtree.Both.policy vv (inside ProperSubtree.Both.policy vv) (fun _ _ => False) :=
  ⟨unrestricted n,boundedExample⟩

open ArbitraryCarrier FiniteSpecialisation in
theorem reader_controls :
    escapeTest jointPolicy Joint.N (Joint.P a) Joint.make ∧
    escapeTest binaryPolicy Binary.N (Binary.F a) Binary.make ∧
    (∀ A, ¬ dominates jointPolicy Joint.N (fun _ => True) A) :=
  ⟨jointEscape,binaryEscape,jointTraceLimit⟩

open ArbitraryCarrier FiniteSpecialisation in
theorem reader_limit (A) :
    ¬ dominates jointPolicy Joint.N (inside jointPolicy Joint.N) A :=
  jointLimit A

open CarrierAmplification FiniteSpecialisation.Relative in
theorem continuation_split {n : Ty} {c r} (o : n.ok 0)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a)))
    (law : Algebra.Law n c r) : Embeds 0 (T n) n c (Full.decode n r) :=
  Full.split o hc hr law

open CarrierAmplification FiniteSpecialisation.Relative Pure.Model in
theorem continuation_request {n e d b W j p} (h : Embeds 0 (T n) n e d)
    (hb : wide e d b) (m : menu W e d) (hj : Closed j) (hp : Closed p) :
    Diagonal.holds W n Tags.initial (Tags.ap (Diagonal.raw I e) (request b j p)) ↔
      fits W n b j p :=
  exactChoice h hb m hj hp

open CarrierAmplification FiniteSpecialisation.Relative in
theorem continuation_union {n e d b c W} (h : Embeds 0 (T n) n e d)
    (hb : wide e d b) (hc : wide e d c) (m : menu W e d) :
    Diagonal.holds W n Tags.initial (query e b c) ↔ represented W b c :=
  observes h hb hc m

open CarrierAmplification FiniteSpecialisation.Relative Pure.Model in
theorem continuation_deletion {n e d} (h : Embeds 0 (T n) n e d) :
    ∃ b c, b ≠ c ∧ wide e d b ∧ wide e d c ∧ ∃ y, Closed y ∧ ∀ r,
      Diagonal.holds (upper b c r) n Tags.initial y ∧
      ¬ Diagonal.holds (lower b c r) n Tags.initial y :=
  deletion h

open CarrierAmplification FiniteSpecialisation.Relative in
theorem continuation_binder {n e d} (h : Embeds 0 (T n) n e d) :
    ¬ CarrierAmplification.check true n :=
  necessary h

open CarrierAmplification FiniteSpecialisation.Relative in
theorem continuation_exclusion {n : Ty} {c r} (o : n.ok 0) (g : CarrierAmplification.check true n)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    ¬ Algebra.Law n c r :=
  Full.exclusion o g hc hr

open CarrierAmplification.Controls FiniteSpecialisation.Relative in
theorem continuation_sample :
    sample.ok 0 ∧ ¬ Diagonal.bare sample ∧ ¬ Diagonal.check true sample ∧
    CarrierAmplification.check true sample ∧
    Has 0 [] CarrierAmplification.Controls.make (.arr (T sample) sample) ∧
    Has 0 [] recursor (Interaction.recursion sample (T a)) :=
  ⟨sampleTest.1,sampleTest.2.1,sampleTest.2.2.1,sampleTest.2.2.2,inhabited⟩

open FiniteSpecialisation in
theorem continuation_packages :
    (¬ CarrierAmplification.check true Joint.N) ∧ (¬ CarrierAmplification.check true Binary.N) ∧
    Conv Joint.testD (var 0) ∧ Conv Joint.lhs Joint.rhs ∧
    Conv Binary.testD (var 0) ∧ Conv Binary.lhs Binary.rhs :=
  CarrierAmplification.Controls.packages

open PositiveRequests FiniteSpecialisation.Relative Pure.Model in
theorem continuation_choices {n e d b W s f} (h : Embeds 0 (T n) n e d)
    (hb : CarrierAmplification.wide e d b) (m : CarrierAmplification.menu W e d)
    (a : chooses W b s) (hf : ∀ i, Closed (f i)) :
    Diagonal.holds W n Tags.initial (choose e b f) ↔
    ∃ i, s i ∧ Diagonal.holds W n Tags.initial (f i) :=
  anyPass h hb m a hf

open PositiveRequests FiniteSpecialisation.Relative in
theorem continuation_binders {n e d} (h : Embeds 0 (T n) n e d) :
    (¬ easy n) ∧ ¬ CarrierAmplification.check true n :=
  both h

open PositiveRequests FiniteSpecialisation.Relative in
theorem continuation_either {n : Ty} {c r} (o : n.ok 0)
    (g : easy n ∨ CarrierAmplification.check true n)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    ¬ Algebra.Law n c r :=
  exclusion o g hc hr

open PositiveRequests PositiveRequests.Controls FiniteSpecialisation.Relative in
theorem continuation_positive_sample :
    sample.ok 0 ∧ easy sample ∧ ¬ CarrierAmplification.check true sample ∧
    ¬ Diagonal.bare sample ∧ ¬ Probes.allowed sample ∧
    Has 0 [] PositiveRequests.Controls.make (.arr (T sample) sample) ∧
    Has 0 [] recursor (Interaction.recursion sample (T a)) :=
  ⟨shape.1,shape.2.1,shape.2.2.1,shape.2.2.2.1,shape.2.2.2.2,inhabited⟩

open PositiveRequests FiniteSpecialisation in
theorem continuation_remaining :
    (¬ easy Joint.N) ∧ (¬ easy Binary.N) ∧
    (¬ CarrierAmplification.check true Joint.N) ∧ (¬ CarrierAmplification.check true Binary.N) ∧
    Conv Joint.testD (var 0) ∧ Conv Joint.lhs Joint.rhs ∧
    Conv Binary.testD (var 0) ∧ Conv Binary.lhs Binary.rhs :=
  PositiveRequests.Controls.packages

open StagedRequests FiniteSpecialisation.Relative in
theorem staged_choice {n e d b W m j p} (h : Embeds 0 (T n) n e d)
    (o : Ty.ok 0 b) (u : free W) (hj : Growth.good j) (hp : Growth.good p) :
    Growth.holds W n Growth.initial m (encode e (request b j p)) ↔ fits W n b m j p :=
  exactChoice h o u hj hp

open StagedRequests FiniteSpecialisation.Relative in
theorem staged_union {n e d b c W m} (h : Embeds 0 (T n) n e d)
    (o : Ty.ok 0 b) (v : Ty.ok 0 c) (u : free W) :
    Growth.holds W n Growth.initial m (query e b c) ↔ represented W b c m :=
  observes h o v u

open StagedRequests FiniteSpecialisation.Relative in
theorem staged_binders {n e d} (h : Embeds 0 (T n) n e d) :
    (¬ check lower true n) ∧ ¬ easy n :=
  both h

open StagedRequests FiniteSpecialisation.Relative in
theorem staged_exclusion {n : Ty} {c r} (o : n.ok 0)
    (g : check lower true n ∨ easy n)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    ¬ Algebra.Law n c r :=
  exclusion o g hc hr

open StagedRequests StagedRequests.Controls FiniteSpecialisation.Relative in
theorem staged_sample :
    sample.ok 0 ∧ ¬ Diagonal.bare sample ∧
    ¬ CarrierAmplification.check true sample ∧ ¬ PositiveRequests.easy sample ∧
    check lower true sample ∧ easy sample ∧
    Has 0 [] StagedRequests.Controls.make (.arr (T sample) sample) ∧
    Has 0 [] recursor (Interaction.recursion sample (T a)) :=
  ⟨shape.1,shape.2.1,shape.2.2.1,shape.2.2.2.1,shape.2.2.2.2.1,shape.2.2.2.2.2,inhabited⟩

open StagedRequests FiniteSpecialisation in
theorem staged_packages :
    (¬ check lower true Joint.N) ∧ (¬ check lower true Binary.N) ∧
    (¬ easy Joint.N) ∧ (¬ easy Binary.N) ∧
    Conv Joint.testD (var 0) ∧ Conv Joint.lhs Joint.rhs ∧
    Conv Binary.testD (var 0) ∧ Conv Binary.lhs Binary.rhs :=
  StagedRequests.Controls.packages

open LayerRecovery FiniteSpecialisation.Relative in
theorem fixed_layer_programs :
    Has 0 [] LayerRecovery.make (.arr (T N) N) ∧
    Has 0 [] LayerRecovery.read (.arr N (T N)) ∧
    ∀ m, Has 0 [] (stage m) (.arr (T (seed.layer m)) (T N)) ∧
      Conv (app LayerRecovery.read (app LayerRecovery.make (app (stage m) (var 0))))
        (app (stage m) (var 0)) :=
  ⟨makeHas,readHas,stages⟩

open LayerRecovery CarrierAmplification Pure.Model in
theorem fixed_layer_trees {b j p W} (o : Ty.ok 0 b)
    (a : menu W LayerRecovery.make LayerRecovery.read) (cj : Closed j) (cp : Closed p)
    (g : ∀ x, Closed x → Tree (Tags.ap j x)) :
    Tags.ap (Diagonal.raw I LayerRecovery.read)
      (Tags.ap (Diagonal.raw I LayerRecovery.make) (request b j p)) = request b j p ∧
    (Diagonal.holds W N Tags.initial (Tags.ap (Diagonal.raw I LayerRecovery.make) (request b j p)) ↔
      fits W N b j p) :=
  ⟨recoverTree b cj cp g,LayerRecovery.choice o a cj cp g⟩

open LayerRecovery LayerRecovery.Cycle in
theorem fixed_layer_limit {W} (a : CarrierAmplification.menu W LayerRecovery.make LayerRecovery.read) :
    (∀ i, Diagonal.holds W N Tags.initial (approx i)) ∧
    ¬ Diagonal.holds W N Tags.initial loop ∧
    branch loop = loop ∧ Tags.ap (Diagonal.raw I LayerRecovery.read) loop = ask I loop Tags.bot ∧
    ¬ CarrierAmplification.fits W N I (constant loop) Tags.bot :=
  boundary a

open LayerRecovery FiniteSpecialisation.Relative in
theorem fixed_layer_collision {d} : ¬ Embeds 0 (T N) N LayerRecovery.make d :=
  noDecoder

open LayerRecovery FiniteSpecialisation.Relative Pure.Model in
theorem fixed_layer_admissible {W} (a : CarrierAmplification.menu W LayerRecovery.make LayerRecovery.read) :
    ∃ x y, Closed x ∧ Closed y ∧
      Diagonal.holds W (T N) Tags.initial x ∧ Diagonal.holds W (T N) Tags.initial y ∧
      x ≠ y ∧ Tags.ap (Diagonal.raw I LayerRecovery.make) x =
        Tags.ap (Diagonal.raw I LayerRecovery.make) y :=
  lost a

open IteratorSection FiniteSpecialisation.Relative in
theorem iterator_simulation {u η π} (s : Embeds 0 M u η π) :
    Has 0 [] (encoder u η π) (.arr (T u) u) ∧
    (∀ {W b c}, Ty.ok 0 b → Ty.ok 0 c → CarrierAmplification.menu W (encoder u η π) π →
      (Diagonal.holds W u Tags.initial (CarrierAmplification.query (encoder u η π) b c) ↔
        CarrierAmplification.represented W b c)) ∧
    ∀ d, ¬ Embeds 0 (T u) u (encoder u η π) d :=
  ⟨encoderHas s,fun hb hc a => IteratorSection.observes s hb hc a,
    fun _ => Alternatives.noDecoder s⟩

open IteratorSection in
theorem iterator_gaps {u η π} (s : Embeds 0 M u η π) :
    ∃ b, misreads (Alternatives.policy b) u η π b (Alternatives.maps η) ∧
      misreads (Single.policy b) u η π b (Single.childMap η b) :=
  bothFailures s

open IteratorSection FiniteSpecialisation.Joint FiniteSpecialisation.Relative in
theorem joint_section :
    Embeds 0 M N inject project ∧ Has 0 [] actual (.arr (T N) N) ∧
    (∀ d, ¬ Embeds 0 (T N) N actual d) ∧ Conv testD (.var 0) ∧
    Conv FiniteSpecialisation.Joint.lhs FiniteSpecialisation.Joint.rhs :=
  IteratorSection.control

open ContinuumRequests FiniteSpecialisation.Relative in
theorem powerset_sensitivity {n e d} (h : Embeds 0 (T n) n e d) :
    ¬ holds (policy e) n initial (encode e (query (Growth.letter 0))) ∧
    ∀ s, holds (small (policy e) (Growth.letter 1) s) n initial
      (encode e (query (Growth.letter 0))) :=
  sensitive h

open ContinuumRequests FiniteSpecialisation.Relative in
theorem powerset_obstruction {n e d} (h : Embeds 0 (T n) n e d) : ¬ easy n :=
  obstruction h

open ContinuumRequests FiniteSpecialisation.Relative in
theorem powerset_full {n : Ty} {c r} (o : n.ok 0) (g : easy n)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    ¬ Algebra.Law n c r :=
  ContinuumRequests.exclusion o g hc hr

open ContinuumRequests FiniteSpecialisation in
theorem powerset_fields {W σ s r} (u : free W) (v : (s : Palette) r) :
    good Field.store ∧
    (holds W (Joint.L a) (extendAt 0 (full s) σ) Field.store ∧
      ¬ holds W (Joint.L a) (extendAt 0 (minus s r) σ) Field.store) ∧
    (holds W (Binary.L a) (extendAt 0 (full s) σ) Field.store ∧
      ¬ holds W (Binary.L a) (extendAt 0 (minus s r) σ) Field.store) :=
  Field.both u v

open HiddenChoices ContinuumRequests in
theorem hidden_first_map {n : Ty} {W : Policy} (o : n.ok 0) (a : free W)
    (f : HiddenChoices.finite W) :
    good gate ∧ maps W n hidden gate ∧
    (∀ p, good p → reads W hidden p → ∃ q, competitor q ∧ reads W q p) ∧
    ∀ q, competitor q → ¬ maps W n q gate :=
  HiddenChoices.separation o a f

open HiddenChoices ContinuumRequests in
theorem hidden_observations {W i s u f p} (a : prepared W) (c : good f)
    (g : good p) (h : tested W i s u f p) (t) :
    ∃ y, good y ∧ agrees f y ∧ tested W i t u y p :=
  imitate a c g h t

open HiddenChoices FiniteSpecialisation.Relative in
theorem hidden_obstruction {n : Ty} {e d} (o : n.ok 0) (h : Embeds 0 (T n) n e d) :
    ¬ easy n := HiddenChoices.obstruction o h

open HiddenChoices FiniteSpecialisation.Relative in
theorem hidden_full {n : Ty} {c r} (o : n.ok 0) (g : easy n)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    ¬ Algebra.Law n c r :=
  HiddenChoices.exclusion o g hc hr

open HiddenChoices ContinuumRequests FiniteSpecialisation in
theorem hidden_escape {W σ} {s u : Palette} {b r} (w : free W)
    (h : s b) (v : s r) (m : ¬ u r) :
    good (Counter.challenge b) ∧
    (holds W (Joint.L a) (extendAt 0 (allOf s) σ) (Counter.challenge b) ∧
      ¬ holds W (Joint.L a) (extendAt 0 (V s u) σ) (Counter.challenge b)) ∧
    (holds W (Binary.L a) (extendAt 0 (allOf s) σ) (Counter.challenge b) ∧
      ¬ holds W (Binary.L a) (extendAt 0 (V s u) σ) (Counter.challenge b)) :=
  Counter.both w h v m

open MenuDiagonal Diagonal CarrierAmplification Pure.Model FiniteSpecialisation.Relative in
theorem menu_simultaneous {W n a b c e d f p} (h : Embeds 0 (T n) n e d)
    (m : menu W e d) (o : Ty.ok 0 c) (k : separates W c) (r : Ty.ok 0 a) (l : Ty.ok 0 b)
    (v : Closed f) (g : Closed p)
    (t : ∀ w, Closed w → ¬ J W n w → supportedAt W n a b f p w) :
    let x := witness e a b c f p
    Closed x ∧ J W n x ∧ omittedAt W n a b f p x :=
  MenuDiagonal.simultaneous h m o k r l v g t

open MenuDiagonal CarrierAmplification Pure.Model FiniteSpecialisation.Relative in
theorem menu_escape {W n a c e d f} (h : Embeds 0 (T n) n e d)
    (m : menu W e d) (o : Ty.ok 0 c) (k : separates W c) (r : Ty.ok 0 a)
    (v : Closed f)
    (z : ∀ x, Closed x → ¬ J W n x → ∀ y, Closed y → covers W a y → J W n (MenuDiagonal.run f x y)) :
    ∃ x, Closed x ∧ J W n x ∧ ∀ y, Closed y → covers W a y → x ≠ MenuDiagonal.run f x y :=
  MenuDiagonal.escape h m o k r v z

open MenuDiagonal CarrierAmplification Pure.Model FiniteSpecialisation.Relative in
theorem menu_strict {W n b c e d f} (h : Embeds 0 (T n) n e d)
    (m : menu W e d) (o : Ty.ok 0 c) (k : separates W c) (l : Ty.ok 0 b)
    (v : Closed f) :
    (∃ x, Closed x ∧ (J W n x ↔ ¬ covers W b (Tags.ap f x))) ∧
    (∃ x, Closed x ∧ (J W n x ↔ ¬ common W b (Tags.ap f x))) :=
  MenuDiagonal.strict h m o k l v

open MenuDiagonal CarrierAmplification Pure.Model FiniteSpecialisation in
theorem menu_controls {b c : Ty} (o : c.ok 0) (l : b.ok 0) {f} (v : Closed f) :
    ∃ x, Closed x ∧ ∀ W, separates W c →
      (J W Joint.N x ↔ ¬ covers W b (Tags.ap f x)) ∧
      (J W Binary.N x ↔ ¬ covers W b (Tags.ap f x)) :=
  MenuDiagonal.packages o l v

open MenuDiagonal.Raw Diagonal Pure.Model in
theorem raw_least_carrier {W : Policy} {F i : Ty} (s : Instances.sign true 0 F)
    (σ) (o : i.ok 0) (k : ∀ q, W i q) :
    Closed C ∧ Closed decoder ∧ Closed (R i) ∧
    holds W (.arr F (.var 0)) (env W F σ) C ∧
    holds W (.arr (.var 0) F) (env W F σ) decoder ∧
    holds W (recursor F) (env W F σ) (R i) :=
  MenuDiagonal.Raw.typed s σ o k

open MenuDiagonal.Raw Diagonal Pure.Model in
open Tags (ap) in
theorem raw_least_law (i) {y p g} (w : Closed y) (u : Closed p) (v : Closed g) :
    ap decoder (ap C p) = p ∧
    ap (ap (ap (R i) y) g) (ap C p) =
      ap (ap (ap (ap g (code i)) Joins.identity) (ap (ap (R i) y) g)) p :=
  ⟨MenuDiagonal.Raw.read u,MenuDiagonal.Raw.law i w u v⟩

open MenuDiagonal MenuDiagonal.Raw Diagonal Pure.Model in
theorem raw_least_gap {W : Policy} {i : Ty} (o : i.ok 0) (m : W i Tags.tiny) :
    Closed z ∧ (∀ n : Ty, n.ok 0 → J W n z) ∧ ∀ F σ, ¬ (least W F σ).holds z :=
  MenuDiagonal.Raw.gap o m

open PredicateChoices FiniteSpecialisation in
theorem choice_bodies (m u) :
    (F m a).ok 1 ∧ Instances.sign true 0 (F m a) ∧
    Ty.put 0 u (F m a) = F m u ∧ F 0 u = Relative.T u :=
  ⟨(positive m).1,(positive m).2,PredicateChoices.substitute m u,PredicateChoices.first u⟩

open PredicateChoices MenuDiagonal in
theorem choice_query {W d K} (w : exactLabels W d K) (u : ∀ q, W Diagonal.vv q)
    (m n z σ) :
    Diagonal.holds W (F m n) σ (PredicateChoices.query d m (z : Value).1) ↔
      ∀ A, move K z m A :=
  (PredicateChoices.universal w u m n z σ).trans (expanded _ _ _)

open PredicateChoices in
theorem choice_recognize {m d} {n : Ty} {c r}
    (o : n.ok 0) (hc : Has 0 [] c (.arr (F m n) n)) (t : solves m n c r)
    (l : Probes.limit c ≤ d) (v : Probes.limit r ≤ d) (K z) :
    MenuDiagonal.J (policy d K) n (encoded n c d m (z : Value).1) ↔ demand K m z :=
  PredicateChoices.recognize o hc t l v K z

open PredicateChoices Pure.Model in
theorem choice_diagonal {m d} {n : Ty} {c r}
    (o : n.ok 0) (hc : Has 0 [] c (.arr (F m n) n)) (t : solves m n c r)
    (l : Probes.limit c ≤ d) (v : Probes.limit r ≤ d) (K) {f : D} (h : Closed f) :
    ¬ (∀ x : Value, ¬ MenuDiagonal.J (policy d K) n x.1 ↔
      demand K m ⟨Tags.ap f x.1,Tags.closedAp h _⟩) :=
  PredicateChoices.obstruction o hc t l v K h

open PredicateChoices Pure.Model FiniteSpecialisation in
theorem choice_packages (d) :
    ∃ f g : D, Closed f ∧ Closed g ∧ ∀ W M, exactLabels W d M → (∀ q, W Diagonal.vv q) →
      ∀ z : Value, (MenuDiagonal.J W Joint.N (Tags.ap f z.1) ↔ demand M 0 z) ∧
      (MenuDiagonal.J W Binary.N (Tags.ap g z.1) ↔ demand M 0 z) :=
  PredicateChoices.Field.reductions d

open PredicateChoices MenuDiagonal.Raw FiniteSpecialisation in
theorem choice_least {W d M} (w : exactLabels W d M) (u : ∀ q, W Diagonal.vv q)
    (m σ) (z : Value) :
    (least W (F m a) σ).holds (Tags.ap C (PredicateChoices.query d m z.1)) ↔ demand M m z :=
  leastDemand w u m σ z

open LimitChoices Diagonal Pure.Model PredicateChoices FiniteSpecialisation in
theorem limit_relaxations {W n b c r m}
    (s : Setting W n b c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (L : Nat → Tags.Can) (loose : ∀ i, ¬ subset (L i) (J W n)) :
    ∃ p, Closed p ∧ (∀ i, input W m (L i) p) ∧
      LimitChoices.boundary W n (Tags.ap (raw n c) p) :=
  LimitChoices.simultaneous s t law L loose

open LimitChoices Diagonal Pure.Model PredicateChoices FiniteSpecialisation in
theorem limit_parameter {W n b c r m}
    (s : Setting W n b c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (L : Nat → Tags.Can) (loose : ∀ i, ¬ subset (L i) (J W n)) :
    ∃ f, Closed f ∧ ∀ u, Closed u →
      (∀ i, input W m (L i) (Tags.ap f u)) ∧
      approximable W n (Tags.ap (raw n c) (Tags.ap f u)) ∧
      ((J W n).holds (Tags.ap (raw n c) (Tags.ap f u)) ↔ (J W n).holds u) :=
  LimitChoices.compression s t law L loose

open LimitChoices FiniteSpecialisation in
theorem limit_setting {n c r m} (o : Ty.ok 0 n)
    (h : Has 0 [] c (.arr (PredicateChoices.F m n) n)) (d M)
    (a : Probes.limit c ≤ d) (b : Probes.limit r ≤ d) (v : 1 ≤ d) :
    Setting (menu d M) n (ArbitraryCarrier.label (d+1)) c r m :=
  LimitChoices.setup o h d M a b v

open LimitChoices Diagonal Pure.Model FiniteSpecialisation in
theorem limit_cost {m d} {n : Ty} {c r} {M : PredicateChoices.Matrix}
    (s : Setting (menu d M) n (ArbitraryCarrier.label (d+1)) c r m)
    (t : Has 0 [] r (Interaction.recursion n (PredicateChoices.F m a))) (law : Algebra.Law n c r)
    (S : Nat → Ty → Prop) (miss : ∀ i, missesCopy d (S i))
    (K : Nat → Tags.Can) (u : ∀ i, PredicateChoices.subset (J (menu d M) n) (K i))
    (test : Nat → D → Prop) (extra : D → Prop)
    (localize : ∀ i p, Closed p → input (menu d M) m (relax (menu d M) n (S i) (K i)) p →
      test i (Tags.ap (raw n c) p))
    (detect : ∀ x, Closed x → approximable (menu d M) n x → (∀ i, test i x) →
      ((J (menu d M) n).holds x ↔ extra x)) :
    (∃ i, ¬ low M m (K i).holds) ∨ ¬ low M m extra :=
  LimitChoices.bound s t law S miss K u test extra localize detect

open LimitChoices.Iteration FiniteSpecialisation in
theorem limit_iterator :
    Has 0 [] wrap (.arr (PredicateChoices.F 0 M) M) ∧
    Has 0 [] iter (ArbitraryCarrier.iterator M (PredicateChoices.F 0 a)) ∧
    ArbitraryCarrier.iterLaw M wrap iter ∧
    ∀ r, Has 0 [] r (Interaction.recursion M (PredicateChoices.F 0 a)) → ¬ Algebra.Law M wrap r :=
  LimitChoices.comparison

open LimitChoices Diagonal Pure.Model FiniteSpecialisation in
theorem limit_readers (d M) {L R : Nat → Tags.Can}
    (u : Probes.limit Joint.make ≤ d) (v : Probes.limit Binary.make ≤ d) (w : 1 ≤ d)
    (kl : cover (menu d M) Joint.N L) (kr : cover (menu d M) Binary.N R)
    {x y} (cx : Closed x) (cy : Closed y)
    (px : ∀ i, LimitChoices.reads (menu d M) (Joint.P a) (L i) x)
    (py : ∀ i, LimitChoices.reads (menu d M) (Binary.F a) (R i) y) :
    (J (menu d M) Joint.N).holds (Tags.ap (raw Joint.N Joint.make) x) ∧
    (J (menu d M) Binary.N).holds (Tags.ap (raw Binary.N Binary.make) y) :=
  LimitChoices.readers d M u v w kl kr cx cy px py

open SimultaneousRetractions ContinuumRequests in
theorem simultaneous_impossible {B : Colour → Can} (p : ∀ i, Presents i (B i)) (A : Can) :
    ¬ ∀ i, ∃ f g, through (B i) A f g := noCommon p A

open SimultaneousRetractions in
theorem simultaneous_package :
    Has 0 [] make (.arr (P N) N) ∧ Has 0 [] decode (.arr N (P N)) ∧
    Has 0 [] iter (ArbitraryCarrier.iterator N (P FiniteSpecialisation.a)) ∧
    Conv (app decode (app make (var 0))) (var 0) ∧ ArbitraryCarrier.iterLaw N make iter :=
  ⟨typeC,typeD,typeI,recovers,law⟩

open SimultaneousRetractions ContinuumRequests in
theorem simultaneous_challenge {h : Colour → Row} (u : ∀ i, good (h i))
    (t : ∀ i, holds (menu h) (K FiniteSpecialisation.a) (point h i) (h i))
    {e d} (p : Embeds 0 (FiniteSpecialisation.Relative.T N) N e d) :
    ¬ holds (menu h) N initial (encode e (query active)) :=
  SimultaneousRetractions.challenge u t p

open SimultaneousRetractions in
theorem simultaneous_class {e r} (h : factors e)
    (u : Has 0 [] e (.arr (FiniteSpecialisation.Relative.T N) N))
    (t : Has 0 [] r (Interaction.recursion N (FiniteSpecialisation.Relative.T FiniteSpecialisation.a))) :
    ¬ Algebra.Law N e r := noLaw h u t

open SimultaneousRetractions in
theorem simultaneous_encoder :
    Has 0 [] encoder (.arr (FiniteSpecialisation.Relative.T N) N) ∧
    factors encoder ∧ ∀ d, ¬ Embeds 0 (FiniteSpecialisation.Relative.T N) N encoder d :=
  ⟨typeE,factorsEncoder,noDecoder⟩

open HiddenRefinement FiniteSpecialisation.Relative in
theorem refinement_deletions {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (u : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    ∀ (f : Ty → Ty) S, tests (menu (fun i => images e (f i)) S) t (parent e) ↔ ∃ i, S (f i) :=
  fullTest o c u law

open HiddenRefinement FiniteSpecialisation.Relative in
theorem refinement_necessary {t e d} (p : Embeds 0 (T t) t e d) : ¬ localized t :=
  needed p

open HiddenRefinement SimultaneousRetractions FiniteSpecialisation in
theorem refinement_exclusion :
    localized N ∧ (∀ e d, ¬ Embeds 0 (Relative.T N) N e d) ∧
      ∀ e r, Has 0 [] e (.arr (Relative.T N) N) →
        Has 0 [] r (Interaction.recursion N (Relative.T a)) → ¬ Algebra.Law N e r :=
  ⟨localN,HiddenRefinement.noSplit,fun _ _ => HiddenRefinement.noLaw⟩

open HiddenRefinement FiniteSpecialisation in
theorem refinement_readers (d) :
    exposes d (Joint.L a) ∧ exposes d (Binary.L a) :=
  packages d

open HiddenRefinement FiniteSpecialisation.Relative in
theorem refinement_limit (t) :
    ¬ localized (T (T t)) ∧ ∀ (f : Ty → Ty) S,
      tests (menu (fun i => Layered.probe (f i)) S) (T (T t)) (query Layered.identUp) ↔
      ∃ i, S (f i) :=
  ⟨HiddenRefinement.limit t,twice t⟩

open SwappedModels FiniteSpecialisation.Relative in
theorem swapped_reflect {s t e d x} (p : Embeds 0 s t e d) (h : Pure.Model.Closed x) (n W) :
    SwappedModels.top n W t SwappedModels.init (mapTerm e (fill zero n x) n) ↔
    SwappedModels.top n W s SwappedModels.init x :=
  liftTest p h n W

open SwappedModels FiniteSpecialisation.Relative in
theorem swapped_inclusions {t e d} (p : Embeds 0 (T t) t e d) (n R Q) :
    J (n+1) (branch n R Q) t (value t e (n+1)) ↔ ¬ ∀ b, contains n (R b) t (Q b) :=
  amplifies p n R Q

open SwappedModels FiniteSpecialisation.Relative in
theorem swapped_pointer {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    ∀ n f, J n (tree t e n f) t (value t e n) ↔ follow n f = true :=
  pointer o c h law

open SwappedModels FiniteSpecialisation.Relative in
theorem swapped_trace {t e d} (p : Embeds 0 (T t) t e d) (m n) (g : m * depth t < n) :
    Trace t e m n true t SwappedModels.init (value t e n) :=
  trace p m n g

open SwappedModels FiniteSpecialisation.Relative in
theorem swapped_shortcut {t e d} (p : Embeds 0 (T t) t e d) (m) :
    route t e (m+1) t (fun _ => False) :=
  shortcut p m

open SwappedModels FiniteSpecialisation.Relative in
theorem swapped_control (t e n b) :
    (Pure.Model.Closed (readAt (n+1)) ∧
      hit t e (n+1) b SwappedModels.test (exchange (assign (n+1) (!b))) (readAt (n+1))) ∧
    route t e (n+1) small (fun _ => False) ∧ ∀ d, ¬ Embeds 0 (T small) small e d :=
  ⟨control t e n b,simpleControl t e n,limited e⟩

open SwappedModels FiniteSpecialisation in
theorem swapped_readers (t e m) :
    route t e (m+1) Joint.N (fun _ => False) ∧ route t e (m+1) Binary.N (fun _ => False) :=
  readers t e m

open SwappedModels ErasedArguments in
theorem erased_interval {t : Ty} (o : t.ok 0) :
    Has 0 (params t) (trim t 0 0) (.arr t t) ∧
    ∀ m n i x, valid x → same (m+1) (alter ⟨m,n,i⟩ t x) x ∧
      same n (alter (ErasedArguments.full m n) t x) x :=
  ⟨program o,fun m n i _ c => ⟨interval m n i t c,unaltered m n t c⟩⟩

open SwappedModels ErasedArguments in
theorem erased_transfer (W : Plans) {m n u x} (c : valid x) (d : m * depth u < n)
    (b : Bool) (z : J n (W.levels n b) u (x n)) :
    J n (W.levels n (!b)) u (alter (ErasedArguments.full m n) u x n) :=
  shift W c d b z

open SwappedModels ErasedArguments FiniteSpecialisation.Relative in
theorem erased_typing {t e d} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (.arr t (T t))) {m n} (l : m * depth t < n+1) :
    remaining t e d n (recover d n (alter (ErasedArguments.full m (n+1)) t (coded e n))) =
      Tags.bot :=
  (actual m n t e d).symm.trans (ErasedArguments.after o c h l)

open SwappedModels ErasedArguments FiniteSpecialisation.Relative in
theorem erased_split {t e d} (s : Embeds 0 (T t) t e d) {m n} (l : m * depth t < n+1) :
    remaining t e d n (recover d n (coded e n)) = Tags.codes.get 1 ∧
    remaining t e d n (recover d n (alter (ErasedArguments.full m (n+1)) t (coded e n))) =
      Tags.bot :=
  contrast s l

open SwappedModels ErasedArguments FiniteSpecialisation.Relative in
theorem erased_full {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r)
    {m n} (l : m * depth t < n+1) :
    let d := CarrierAmplification.Full.decode t r
    remaining t e d n (recover d n (coded e n)) ≠
      remaining t e d n (recover d n (alter (ErasedArguments.full m (n+1)) t (coded e n))) := by
  obtain ⟨a,b⟩ := contrast (CarrierAmplification.Full.split o c h law) l
  dsimp only
  rw [a,b]
  exact SwappedModels.nonzero

open ErasedArguments FiniteSpecialisation in
theorem erased_readers {m n} (l : m * 5 < n) :
    lost Joint.N true Joint.make Joint.decode m n ∧
    lost Binary.N false Binary.make Binary.decode m n :=
  ErasedArguments.packages l

open CapturedIdentity in
theorem captured_split :
    B ≠ T ∧ SwappedModels.depth T = 7 ∧
    ∀ s, Embeds 0 (H B) T enc (dec s) :=
  ⟨other,size,CapturedIdentity.split⟩

open CapturedIdentity in
theorem captured_observations (m n) :
    (∀ s, before s n = Tags.codes.get 1) ∧
    changed true m n = (if m*2 < n+1 then Tags.bot else Tags.codes.get 1) ∧
    changed false m n = (if m = 0 then Tags.bot else Tags.codes.get 1) :=
  both m n

open CapturedIdentity in
theorem captured_range (m n) (l : m * SwappedModels.depth T < n+1) :
    before true n ≠ changed true m n ∧ changed true m n = Tags.bot :=
  inRange m n l

open ReplacementValues ErasedArguments SwappedModels FiniteSpecialisation.Relative in
theorem replacement_forced (P : Rule) {t e d m n} (o : Ty.ok 0 t)
    (c : Has 0 [] e (.arr (T t) t)) (h : Has 0 [] d (.arr t (T t)))
    (l : m * depth t < n+1) (aP : admissible P (pairedTest t e d) m (n+1)) :
    remaining t e d n (recover d n (replaceTop P m (n+1) t (coded e n))) = Tags.bot :=
  forces P o c h l aP

open ReplacementValues SwappedModels in
theorem replacement_agreement :
    (∀ W m n, admissible pad W m n ∧ admissible patch W m n) ∧
    ∀ i u W σ x r, top i W u σ x → patch.atGap u r i x = pad.atGap u r i x :=
  ⟨fun W m n => ⟨accepted W m n,passes W m n⟩,fun _ _ _ _ _ r h => legal r h⟩

open ReplacementValues in
theorem replacement_survival (m n) (p : 1 ≤ m) :
    observe pad true m n = (if m*6 < n+1 then Tags.bot else Tags.codes.get 1) ∧
    ∀ s, observe patch s m n = Tags.codes.get 1 ∧ observe patch s 0 n = Tags.bot :=
  ⟨delay m n p,fun s => ⟨repaired s m n p,dropped s n⟩⟩

open FiniteObservations in
theorem finite_observation {s t e d} (l : Embeds 0 s t e d) :
    certificate s t e d :=
  exactly l

open FiniteObservations FiniteSpecialisation.Relative in
theorem finite_game {t e d} (l : Embeds 0 (T t) t e d) (k) :
    ∃ ts, track t e d k ts ∧ ∀ {ι : Type} (W : Plan ι), admits (2*k) W t ts ↔ game k W :=
  games l k

open FiniteObservations FiniteSpecialisation.Relative in
theorem finite_colouring :
    FiniteObservations.I.ok 0 ∧ (∀ e d, ¬ Embeds 0 (T FiniteObservations.I) FiniteObservations.I e d) ∧
    ∀ (k : Nat) {ι : Type} (W : Plan ι),
      test (2*k) W FiniteObservations.I init (query (2*k)) ↔ game k W :=
  insufficient

open FiniteObservations FiniteSpecialisation in
theorem finite_packages :
    certificate (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    certificate (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  FiniteObservations.packages

open ExactResources in
theorem exact_resources (w : Web) {s t e d} (l : Embeds 0 s t e d) :
    carries w s t e d :=
  transports w l

open ExactResources in
theorem exact_instance (labels : Nat → Int) (z : Int) :
    ∃ p : (web labels).D, (signed labels).term p = z :=
  nontrivial labels z

open ExactResources FiniteSpecialisation.Relative in
theorem exact_full (w : Web) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    carries w (T t) t e (CarrierAmplification.Full.decode t r) :=
  required w o c h law

open ExactResources FiniteSpecialisation in
theorem exact_packages (w : Web) :
    carries w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    carries w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ExactResources.packages w

open MarkedObservations FiniteSpecialisation.Relative in
theorem marked_required (H : Heads) {t e d} (h : Embeds 0 (T t) t e d) :
    requirement H t e d :=
  needed H h

open MarkedObservations FiniteSpecialisation.Relative in
theorem marked_full (H : Heads) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    requirement H t e (CarrierAmplification.Full.decode t r) :=
  MarkedObservations.full H o c h law

open MarkedObservations in
theorem marked_example (H : Heads) {s : Ty} (h : s.ok 0) (p) :
    Embeds 0 s (C s) (encode s) (decode s) ∧
    ExactResources.trace H.w (encode s) (decode s) p (wrapped H p) ∧
    ¬ apart H (fun i => i = H.name p) (C s) (wrapped H p) :=
  ⟨ctrl h,tracked H s p,overlaps H p s rfl⟩

open MarkedObservations FiniteSpecialisation in
theorem marked_packages (H : Heads) :
    transmits H (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    transmits H (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  MarkedObservations.packages H

open ChargedTests in
theorem charged_transport (w : ExactResources.Web) {s t e d} (a : Embeds 0 s t e d) :
    ChargedTests.carries w s t e d :=
  carriesOf w a

open ChargedTests FiniteSpecialisation.Relative in
theorem charged_full (H : MarkedObservations.Heads) {t e r} (o : Ty.ok 0 t)
    (c : Has 0 [] e (.arr (T t) t)) (h : Has 0 [] r (Interaction.recursion t (T a)))
    (law : Algebra.Law t e r) :
    needs H t e (CarrierAmplification.Full.decode t r) :=
  ChargedTests.full H o c h law

open ChargedTests in
theorem charged_padding {w : ExactResources.Web} (a : acyclic w) {p} (l : List w.D)
    (o : ∀ q ∈ l, validClause w p q) : ¬ rigid w V (wrapped w p (ExactResources.bag l)) :=
  impossible a l o

open ChargedTests FiniteSpecialisation.Relative in
theorem charged_contrast (k : ExactResources.Bag model.w.L) (u : k ≠ 0) (z) :
    (∀ m : ExactResources.Policy model.w,
      ExactResources.interp m (T V) (ExactResources.init model.w) (tiny model.w k z) ↔
      ExactResources.interp m V (ExactResources.init model.w) (proposed model.w k z)) ∧
    (∀ g : ExactResources.Grade model.w,
      g.term (proposed model.w k z) = g.term (tiny model.w k z)) ∧
    rigid model.w (T V) (tiny model.w k z) ∧ ¬ rigid model.w V (proposed model.w k z) :=
  contrast ChargedTests.distinct u z

open ChargedTests FiniteSpecialisation in
theorem charged_packages (w : ExactResources.Web) :
    carries w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    carries w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ChargedTests.packages w

open TraceRelabeling in
theorem trace_uniform (w : ExactResources.Web) {s t e d} (k : Embeds 0 s t e d) :
    uniform w s t e d :=
  every w k

open TraceRelabeling FiniteSpecialisation.Relative in
theorem trace_full (w : ExactResources.Web) {t e r} (o : Ty.ok 0 t)
    (c : Has 0 [] e (.arr (T t) t)) (h : Has 0 [] r (Interaction.recursion t (T a)))
    (law : Algebra.Law t e r) :
    uniform w (T t) t e (CarrierAmplification.Full.decode t r) :=
  TraceRelabeling.full w o c h law

open TraceRelabeling FiniteSpecialisation.Relative in
theorem trace_collision (k u x y i z a b : Nat) (j : u ≠ k) (h : i ≠ k) (e : a ≠ b) :
    let p := input forest (ExactResources.single k) (ExactResources.single u) (leaf x)
      (leaf y) (ExactResources.single i) (leaf z)
    let q := output forest (ExactResources.single k) (ExactResources.single u) (leaf x)
      (leaf y) (ExactResources.single i) (leaf z) (leaf a) (leaf b)
    agrees forest p q ∧ ¬ recognises forest (merge.term p) (merge.term q) ∧
    ∀ c d, Embeds 0 (T Jty) Jty c d → ¬ ExactResources.trace forest c d p q :=
  TraceRelabeling.witness k u x y i z a b j h e

open TraceRelabeling in
theorem trace_resistant {v : ExactResources.Web} (m : Link forest v) (k u x y i z j) :
    agrees v (m.term (input forest k u x y i (leaf z)))
      (m.term (output forest k u x y i (leaf z) (ask forest (leaf z) (leaf z)) (leaf j))) :=
  resistant m k u x y i z j

open TraceRelabeling FiniteSpecialisation in
theorem trace_packages (w : ExactResources.Web) :
    uniform w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    uniform w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  TraceRelabeling.packages w

open AddressPrices in
theorem raw_preserved {w : ExactResources.Web} {R : Type} [ExactResources.Cost R]
    (b : Reading w R) {e d p q} (h : ExactResources.trace w e d p q) : b.obs p = b.obs q :=
  bothWays b h

open AddressPrices in
theorem raw_forced {k u x y p a e d} (j : x ≠ y)
    (r : freeFor k u x y p) (s : freeFor k u x y a) (t : witnessed k u x y p a e d) :
    same p a :=
  necessary j r s t

open AddressPrices TraceRelabeling in
theorem raw_excluded (k u i x y z j : Nat) (e d : Tm) :
    ¬ ExactResources.trace forest e d
      (input forest (ExactResources.single k) (ExactResources.single u) (leaf x) (leaf y) (ExactResources.single i) (leaf z))
      (output forest (ExactResources.single k) (ExactResources.single u) (leaf x) (leaf y) (ExactResources.single i) (leaf z)
        (ask forest (leaf z) (leaf z)) (leaf j)) :=
  AddressPrices.excluded _ _ _ _ _ _ _ _ _

open AddressPrices TraceRelabeling in
theorem raw_repairs (k u i x y z : Nat) (n : x ≠ z) :
    let p := start forest (ExactResources.single i) (leaf z)
    let q := require forest (ExactResources.single u) (leaf x)
    (survives (source forest k u (leaf x) (leaf y) p)
      (target forest k u (leaf x) (leaf y) p (stored forest p))) ∧
    (survives (source forest k u (leaf x) (leaf y) p)
      (target forest k u (leaf x) (leaf y) p (stored forest q))) ∧
    ¬ same p (stored forest q) :=
  ⟨old _ _ _ _ _ _,recent _ _ _ _ _ _,notSame _ _ _ _ n⟩

open AddressPrices FiniteSpecialisation.Relative in
theorem raw_full (w : ExactResources.Web) {t e r} (o : Ty.ok 0 t)
    (c : Has 0 [] e (.arr (T t) t)) (h : Has 0 [] r (Interaction.recursion t (T a)))
    (law : Algebra.Law t e r) :
    carries w e (CarrierAmplification.Full.decode t r) :=
  AddressPrices.full w o c h law

open AddressPrices FiniteSpecialisation in
theorem raw_packages (w : ExactResources.Web) :
    carries w Joint.make Joint.decode ∧ carries w Binary.make Binary.decode :=
  AddressPrices.packages w

open PairedTraces TraceRelabeling ExactResources in
theorem paired_preserved {w v : Web}
    (b : Reading w v) {e d p q x y} (a : ExactResources.trace w e d p q) (c : ExactResources.trace v e d x y) :
    b.term p x ↔ b.term q y :=
  PairedTraces.compare b a c

open PairedTraces TraceRelabeling ExactResources in
theorem paired_leaf (k : Nat) {e d q p b z t i j} {u : Nat} (l : u ≠ k) (x : Node) (y r : Nat)
    (v : hasBoth q (request i z (leaf r)) (request j t b)) (m : i ≠ k ∨ j ≠ k) :
    ¬ ExactResources.trace forest e d (nextNode forest (single k) (single u) x (leaf y) p) q :=
  PairedTraces.noLeaf k l x y r v m

open PairedTraces TraceRelabeling AddressPrices ExactResources in
theorem paired_repairs (k u i x y z : Nat) (h : u ≠ k) (j : i ≠ k) (e d : Tm) :
    let p := start forest (single i) (leaf z)
    let q := require forest (single u) (leaf x)
    let s := source forest k u (leaf x) (leaf y) p
    let t := target forest k u (leaf x) (leaf y) p
    survives s (t (stored forest p)) ∧ survives s (t (stored forest q)) ∧
      ∀ a, ¬ ExactResources.trace forest e d s (t a) :=
  PairedTraces.repairs k u i x y z h j e d

open PairedTraces TraceRelabeling ExactResources in
theorem paired_fields {w v r s : Web} (m : Link w r) (n : Link v s) (b : Reading r s)
    (k u x y p l t i j q) :
    b.term (m.term (nextNode w k u x y p)) (n.term (nextNode v l t i j q)) ↔
    b.term (m.term (fields w k u x y p)) (n.term (fields v l t i j q)) :=
  PairedTraces.bothLinks m n b k u x y p l t i j q

open PairedTraces TraceRelabeling ExactResources in
theorem paired_unary (k u i : Nat) (x y z : Node) :
    let p := start forest (single i) z
    AddressPrices.survives (AddressPrices.source forest k u x y p)
      (fields forest (single k) (single u) x y p) :=
  PairedTraces.survivesFields k u i x y z

open PairedTraces TraceRelabeling ExactResources FiniteSpecialisation.Relative in
theorem paired_full (w : Web) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    PairedTraces.carries w e (CarrierAmplification.Full.decode t r) :=
  PairedTraces.full w o c h law

open PairedTraces TraceRelabeling ExactResources FiniteSpecialisation in
theorem paired_packages (w : Web) :
    PairedTraces.carries w Joint.make Joint.decode ∧ PairedTraces.carries w Binary.make Binary.decode :=
  PairedTraces.packages w

open BinderPrices ExactResources TraceRelabeling FiniteSpecialisation.Relative in
theorem binder_transport {w : Web} {s t e d p q} (h : Embeds 0 s t e d) (a : ExactResources.trace w e d p q)
    (m : ChargedTests.Rates w) (r : Int) : BinderPrices.test m s p r ↔ BinderPrices.test m t q r :=
  BinderPrices.transport h a m r

open BinderPrices ExactResources TraceRelabeling FiniteSpecialisation.Relative in
theorem binder_profiles {w : Web} {s t e d p q} (a : Embeds 0 s t e d) (v : ExactResources.trace w e d p q)
    (h : rigid w s p) (r : Profile w) : BinderPrices.count r s p = BinderPrices.count r t q :=
  BinderPrices.preserve a v h r

open BinderPrices ExactResources TraceRelabeling FiniteSpecialisation.Relative in
theorem binder_stages (w : Web) {t e d} (h : Embeds 0 (T t) t e d) : necessary w t e d :=
  BinderPrices.stages w h

open BinderPrices ExactResources TraceRelabeling FiniteSpecialisation.Relative in
theorem binder_full (w : Web) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    necessary w t e (CarrierAmplification.Full.decode t r) :=
  BinderPrices.full w o c h law

open BinderPrices ExactResources TraceRelabeling FiniteSpecialisation.Relative in
theorem binder_many {w : Web} {c f} (s : Embeds 0 (T Jty) Jty c f)
    {g : w.D → w.D} (v : ∀ p, ExactResources.trace w c f p (g p)) (u z) (l : List (Entry w))
    (d : (l.map Entry.k).Nodup) (a : ∀ i ∈ l, i.x ≠ i.y) :
    l.length ≤ (locations w (run w g (initial w u z Jty) l)).length :=
  BinderPrices.many s v u z l d a

open BinderPrices ExactResources TraceRelabeling FiniteSpecialisation.Relative in
theorem binder_three {w : Web} {k i l u : w.L} (d : [k,i,l].Nodup) {x y} (n : x ≠ y)
    {c f} (s : Embeds 0 (T Jty) Jty c f) (p r a b z) :
    ¬ ExactResources.trace w c f (demand w k i l u x y)
      (endAt w (single (ask w p a) + single (ask w r b)) z) :=
  BinderPrices.excluded d n s p r a b z

open BinderPrices ExactResources TraceRelabeling FiniteSpecialisation.Relative in
theorem binder_initial {w : Web} (r : Profile w) (k u x y i z a b) :
    BinderPrices.count r (T Jty) (AddressPrices.source w k u x y (start w (single i) z)) =
    BinderPrices.count r Jty (TraceRelabeling.output w (single k) (single u) x y (single i) z a b) :=
  BinderPrices.initialFields r k u x y i z a b

open BinderPrices ExactResources FiniteSpecialisation in
theorem binder_packages (w : Web) :
    BinderPrices.carries w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    BinderPrices.carries w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  BinderPrices.packages w

open ChoiceUnions ExactResources in
theorem choice_transfer {w : Web} {s t e d p q} (a : Embeds 0 s t e d)
    (v : ExactResources.trace w e d p q) (m : ChoiceUnions.Policy w) (i) :
    ChoiceUnions.test m s i p ↔ ChoiceUnions.test m t i q :=
  ChoiceUnions.through a v m i

open ChoiceUnions FiniteSpecialisation.Relative in
theorem choice_copies {t e d} (h : Embeds 0 (T t) t e d) : copies t e d :=
  ChoiceUnions.general h

open ChoiceUnions FiniteSpecialisation.Relative in
theorem choice_full {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    copies t e (CarrierAmplification.Full.decode t r) :=
  ChoiceUnions.full o c h law

open ChoiceUnions ExactResources in
theorem choice_records {w : Web} {I : Type} (f : Family I w) {q m n z}
    (a : joins f m n z) (e : record f q m = record f q n)
    (v : accepts f q m) : accepts f q z :=
  ChoiceUnions.moveOpen f a e v

open ChoiceUnions TraceRelabeling in
theorem choice_lower (p : ChoiceUnions.Pair) :
    ChoiceUnions.test (policy p) Jty none child ↔ separate p :=
  ChoiceUnions.lower p

open ChoiceUnions TraceRelabeling in
theorem choice_upper (t : Node) (z : zeroOnly t)
    (e : ∀ m, ChoiceUnions.test (policy m) Jty none t ↔ separate m) : False :=
  ChoiceUnions.impossible t z e

open TraceRelabeling FiniteSpecialisation.Relative in
theorem choice_church (e d : Tm) : ¬ Embeds 0 (T Jty) Jty e d :=
  ChoiceUnions.church e d

open TraceRelabeling FiniteSpecialisation.Relative in
theorem choice_no_full {e r} (c : Has 0 [] e (.arr (T Jty) Jty))
    (h : Has 0 [] r (Interaction.recursion Jty (T a))) :
    ¬ Algebra.Law Jty e r :=
  ChoiceUnions.noFull c h

open ChoiceUnions ExactResources FiniteSpecialisation in
theorem choice_recovery (w : Web) :
    keeps w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    keeps w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ChoiceUnions.packages w

open NestedChoices FiniteSpecialisation.Relative in
theorem nested_split {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (F t) t))
    (h : Has 0 [] r (Interaction.recursion t (F a))) (law : Algebra.Law t e r) :
    Embeds 0 (F t) t e (NestedChoices.decode t r) :=
  NestedChoices.split o c h law

open NestedChoices FiniteSpecialisation.Relative in
theorem nested_full {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (F t) t))
    (h : Has 0 [] r (Interaction.recursion t (F a))) (law : Algebra.Law t e r) :
    ∃ z, restricted z ∧ distinguishes t z :=
  NestedChoices.full o c h law

open NestedChoices in
theorem nested_path {t e r} (s : Embeds 0 (F t) t e r) : ¬ Path 0 t :=
  NestedChoices.noPath s

open NestedChoices in
theorem nested_record {n d t} (h : Block n d t) : uniform n d t :=
  NestedChoices.sound h

open NestedChoices ChoiceUnions in
theorem nested_fixed {t e r} (h : increasing t)
    (s : Embeds 0 (F (NestedChoices.church t)) (NestedChoices.church t) e r) :
    ∃ P, persistent P ∧ ¬ stable (fun p => acts t p P) :=
  NestedChoices.fails h s

open NestedChoices in
theorem nested_fold {t e r} (h : sign true 0 t) (b : Block 0 true t) :
    ¬ Embeds 0 (F (church t)) (church t) e r :=
  NestedChoices.churchBlock (increases h) b

open NestedChoices FiniteSpecialisation.Relative in
theorem nested_towers (m : Nat) (e r) :
    ¬ Embeds 0 (F (church (repeatH m a))) (church (repeatH m a)) e r :=
  NestedChoices.towers m e r

open NestedChoices FiniteSpecialisation.Relative in
theorem nested_original (m : Nat) (e r) :
    let B := church (repeatH (m+1) a)
    ¬ Embeds 0 (T B) B e r :=
  NestedChoices.original m e r

open NestedChoices TraceRelabeling in
theorem nested_escape : ∃ z, PairedTraces.validAt 0 z ∧ restricted z ∧ distinguishes (W Jty) z :=
  NestedChoices.escape

open NestedChoices TraceRelabeling in
theorem nested_challenge (z e r) :
    ¬ ExactResources.trace forest e r (push z) (NestedChoices.inner ChoiceUnions.child) :=
  NestedChoices.rejected z e r

open NestedChoices ChoiceUnions FiniteSpecialisation in
theorem nested_packages (p : ChoiceUnions.Pair) :
    (ChoiceUnions.test (policy (NestedChoices.swap p)) Joint.N none observe ↔ separate p) ∧
    (ChoiceUnions.test (policy (NestedChoices.swap p)) Binary.N none observe ↔ separate p) :=
  NestedChoices.packages p

open NestedChoices FiniteSpecialisation in
theorem nested_variance :
    ¬ increasing (Joint.Q a) ∧ ¬ increasing (Binary.Q a) :=
  NestedChoices.bothFail

open NestedChoices TraceRelabeling in
theorem nested_compare (z e r) :
    ¬ ExactResources.trace forest e r (push z) observe :=
  NestedChoices.noObservation z e r

open EmptyPath NestedChoices FiniteSpecialisation.Relative in
theorem empty_full {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (F t) t))
    (h : Has 0 [] r (Interaction.recursion t (F a))) (l : Algebra.Law t e r) :
    EmptyPath.copies t e (NestedChoices.decode t r) :=
  EmptyPath.full o c h l

open EmptyPath NestedChoices in
theorem empty_general {t e r} (a : Embeds 0 (F t) t e r) : EmptyPath.copies t e r :=
  EmptyPath.general a

open EmptyPath TraceRelabeling in
theorem empty_compare (b : PairedTraces.Reading forest forest) (z z' : Node) :
    b.term (EmptyPath.N z) (EmptyPath.N z') ↔ b.term ChoiceUnions.y ChoiceUnions.y ∨
      b.label 3 3 ∧ b.term z z' :=
  EmptyPath.compare b z z'

open EmptyPath ExactResources ChargedTests TraceRelabeling in
theorem empty_single {q : Node} {t} (a : forest.ty.arg q = 0)
    (h : rigid forest (NestedChoices.W t) q) :
    ∃ x, requests forest q = single x ∧ forest.tm.result x = lastNode forest q :=
  EmptyPath.unique a h

open EmptyPath ExactResources NestedChoices TraceRelabeling in
theorem empty_factor {t e r} (h : Embeds 0 (F (W t)) (W t) e r) {z}
    (a : ChargedTests.rigid forest (W t) z) : ∃ q x,
    trace forest e r (EmptyPath.N z) q ∧ emptyPath q ∧ requests forest q = single x ∧
    forest.tm.result x = lastNode forest q ∧
    (∀ (m : ChoiceUnions.Policy forest), enabled m → ∀ i,
      ChoiceUnions.test m (W t) i z ↔ fits (ChoiceUnions.test m t i) (forest.tm.arg x)) ∧
    (∀ (R : Type) [Cost R] (m : ChargedTests.Menu forest R), zeroLabel m →
      ∀ i, ChargedTests.test m (W t) z i ↔
        supply (ChargedTests.test m t) (forest.tm.arg x) i) :=
  EmptyPath.factor h a

open EmptyPath ExactResources ChargedTests in
theorem empty_parts {w : Web} (t : Ty) (l : Bag w.D) (r : Int)
    (h : ∀ i, supply (ChargedTests.test (EmptyPath.free w) t) l i ↔ i = r) :
    ∀ x, MarkedObservations.member x l → rigid w t x :=
  EmptyPath.zeroParts t l r h

open EmptyPath TraceRelabeling in
theorem empty_separate {t e r} (a : Embeds 0 (NestedChoices.F t) t e r) :
    ∃ z, ChargedTests.rigid forest t z ∧ separates t z :=
  EmptyPath.separateAt a

open EmptyPath TraceRelabeling in
theorem empty_stable : EmptyPath.stable Jty := stableJ

open EmptyPath NestedChoices in
theorem empty_obstruct {t} (s : rigidStable t) (e r) : ¬ Embeds 0 (F (W t)) (W t) e r :=
  EmptyPath.lowerObstruction s e r

open NestedChoices TraceRelabeling in
theorem empty_independent (e r) : ¬ Embeds 0 (F (W Jty)) (W Jty) e r :=
  EmptyPath.independent e r

open EmptyPath FiniteSpecialisation in
theorem empty_controls :
    carries (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    carries (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  EmptyPath.controls

open FiniteExceptions FiniteSpecialisation.Relative in
theorem finite_full {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (G t) t))
    (h : Has 0 [] r (Interaction.recursion t (G a))) (l : Algebra.Law t e r) :
    ∃ z, ExactResources.trace TraceRelabeling.forest e (FiniteExceptions.decode t r)
      FiniteExceptions.probe z ∧ notices t z ∧ Reach 0 true t z :=
  FiniteExceptions.full o c h l

open FiniteExceptions TraceRelabeling in
theorem finite_missing (s t) :
    ChoiceUnions.test (FiniteExceptions.menu s) (G t) none FiniteExceptions.probe ↔ ¬ ∀ i, s i :=
  FiniteExceptions.missed s t

open FiniteExceptions in
theorem finite_necessary {t e r} (a : Embeds 0 (G t) t e r) :
    ∃ z, ExactResources.trace TraceRelabeling.forest e r FiniteExceptions.probe z ∧
      notices t z ∧ Reach 0 true t z :=
  FiniteExceptions.necessary a

open FiniteExceptions in
theorem finite_cut {t n σ z} (h : bounded (n+1) true t σ (TraceRelabeling.forest.ty.result z))
    (a : ¬ bounded n true (.all t) σ z) :
    FiniteExceptions.guardedAt z ∧ isolates n t σ z :=
  FiniteExceptions.ownCut h a

open FiniteExceptions in
theorem finite_mixed {n t σ z} (h : isolates n t σ z) :
    ¬ NestedChoices.sign true 0 t ∧ ¬ NestedChoices.sign false 0 t :=
  FiniteExceptions.mixed h

open FiniteExceptions TraceRelabeling in
theorem finite_shared {n t σ z} (h : isolates n t σ z) :
    ∃ i, i < n ∧ ∃ x v, Visit x (i+1) v t (forest.ty.result z) :=
  FiniteExceptions.earlier h

open FiniteExceptions in
theorem finite_fold {t} (a : FiniteExceptions.safe 0 true t) :
    FiniteExceptions.safe 0 true (NestedChoices.church t) :=
  FiniteExceptions.foldSafe a

open FiniteExceptions in
theorem finite_excluded {t} (h : FiniteExceptions.safe 0 true t) (e r) :
    ¬ Embeds 0 (G t) t e r :=
  FiniteExceptions.excluded h e r

open FiniteExceptions in
theorem finite_block {t} (h : NestedChoices.Block 0 true t) (e r) :
    ¬ Embeds 0 (G (NestedChoices.church t)) (NestedChoices.church t) e r :=
  FiniteExceptions.church h e r

open FiniteExceptions FiniteSpecialisation.Relative in
theorem finite_towers (m n : Nat) (e r) :
    let B := FiniteExceptions.wraps n (NestedChoices.church (NestedChoices.repeatH m a))
    ¬ Embeds 0 (G B) B e r :=
  FiniteExceptions.towers m n e r

open FiniteExceptions FiniteSpecialisation in
theorem finite_controls :
    Embeds 0 (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    Embeds 0 (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs ∧
    (∀ e r, ¬ Embeds 0 (G Joint.N) Joint.N e r ∧ ¬ Embeds 0 (G Binary.N) Binary.N e r) :=
  FiniteExceptions.controls

open FiniteExceptions in
theorem finite_sharp (t) :
    notices (G t) FiniteExceptions.probe ∧ Reach 0 true (G t) FiniteExceptions.probe :=
  FiniteExceptions.sharp t

open SuccessorStep FiniteSpecialisation.Relative in
theorem successor_full {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (l : Algebra.Law t e r) :
    SuccessorStep.Pattern t (encoded e (CarrierAmplification.Full.decode t r)) :=
  SuccessorStep.full o c h l

open SuccessorStep FiniteSpecialisation.Relative in
theorem successor_split {t e r} (a : Embeds 0 (T t) t e r) :
    (J baseline t).holds (encoded e r) ∧ ¬ (J (filtered (encoded e r)) t).holds (encoded e r) ∧
    SuccessorStep.Reach (encoded e r) true t (encoded e r) ∧
    ∀ x, sub x (encoded e r) → finite x → (J (filtered (encoded e r)) t).holds x :=
  SuccessorStep.splitPattern a

open SuccessorStep in
theorem successor_legal (v t) :
    (handler (filtered v) (J (filtered v) t) answer).holds (SuccessorStep.step v) :=
  SuccessorStep.legal v t

open SuccessorStep in
theorem successor_observe {v t f σ C} (h : SuccessorStep.cut v t f σ C) :
    (∀ i, Observe (trial i) 0 true t f) ∧
    ∃ y, Observe y 0 true t f ∧ sub y v ∧ ¬ C.holds y :=
  ⟨allTrials h,joinCut h _ (.inl rfl)⟩

open SuccessorStep in
theorem successor_unchanged {i t f} (d : misses i t f) (σ v) :
    (SuccessorStep.interp baseline t σ).holds f ↔ (SuccessorStep.interp (filtered v) t σ).holds f :=
  SuccessorStep.unchanged d σ v

open SuccessorStep in
theorem successor_finite {f} (h : finite f) (t σ v) :
    (SuccessorStep.interp baseline t σ).holds f ↔ (SuccessorStep.interp (filtered v) t σ).holds f :=
  finiteSame h t σ v

open SuccessorStep in
theorem successor_iterator {t v} (h : SuccessorStep.Pattern t v) :
    ¬ (iteratorStep (filtered v) answer).holds (bare v) :=
  withoutFirst h

open SuccessorStep FiniteSpecialisation in
theorem successor_controls :
    (∀ x, call (closed Joint.decode) (call (closed Joint.make) x) = x) ∧
    (∀ x, call (closed Binary.decode) (call (closed Binary.make) x) = x) ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  SuccessorStep.controls

open SuccessorStep in
theorem successor_boundary : SuccessorStep.Pattern Small.shape Small.value :=
  Small.samePattern

open TraceSubsets FiniteSpecialisation.Relative in
theorem subsets_full {t e d} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    let r := CarrierAmplification.Full.decode t d
    (∃ f, Select e r f) ∧ ∀ f, Select e r f → TraceSubsets.Challenge t e f :=
  TraceSubsets.full o c h k

open TraceSubsets FiniteSpecialisation.Relative in
theorem subsets_split {t e d f} (a : Embeds 0 (T t) t e d) (g : Select e d f) :
    TraceSubsets.Challenge t e f :=
  TraceSubsets.challenge a g

open TraceSubsets SuccessorStep in
theorem subsets_restore {s t e d f} (a : Embeds 0 s t e d) (g : Select e d f) (x) :
    call (closed d) (thin e f x) = x :=
  TraceSubsets.restore a g x

open TraceSubsets SuccessorStep in
theorem subsets_preserved {s t e d f} (a : Embeds 0 s t e d) (g : Select e d f) (m x) :
    (J m t).holds (thin e f x) ↔ (J m s).holds x :=
  TraceSubsets.preserved a g m x

open TraceSubsets in
theorem subsets_direct {e d f} (g : Select e d f) (i) :
    ExactResources.trace TraceRelabeling.forest e d (source f (chosen f) i) (chosen f i) :=
  TraceSubsets.direct g i

open TraceSubsets SuccessorStep FiniteSpecialisation.Relative in
theorem subsets_delete {t e d f} (a : Embeds 0 (T t) t e d) (g : Select e d f) (S) :
    (J (narrow (chosen f)) t).holds (TraceSubsets.output e (chosen f) S) ↔ ∃ i, ¬ S i :=
  TraceSubsets.restricted a g S

open TraceSubsets SuccessorStep in
theorem subsets_event {q t x σ C} (h : TraceSubsets.lost q t x σ C) :
    (∀ y, C.holds y ↔ TraceSubsets.proper q y) ∧ Observe (family q) 0 true t x ∧
    (∀ z, ¬ family q z → Observe (one z) 0 true t x) ∧
    ∀ i, Observe (TraceSubsets.remove q i) 0 false t x :=
  ⟨TraceSubsets.unique (TraceSubsets.excluded h),exactly h,fun _ => outsider h,deletions h⟩

open TraceSubsets SuccessorStep FiniteSpecialisation.Relative in
theorem subsets_return {t e d f v b R} (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : Drive (narrow (chosen f)) t base v b R)
    (u : ¬ R.holds (project v b (TraceSubsets.output e (chosen f) TraceSubsets.all))) (i) :
    v (chosen f i) ∧ (b (chosen f i)).1 = i ∧
    ¬ project v b (TraceSubsets.output e (chosen f) (fun j => j ≠ i)) (b (chosen f i)) :=
  privateReturn a g h u i

open TraceSubsets SuccessorStep in
theorem subsets_label {m X L} (a : (TraceSubsets.menu m).permits L X) {i j : Nat} {z y}
    (u : atType (TraceSubsets.probe i) L z) (v : atType (TraceSubsets.probe j) L y) : i = j :=
  TraceSubsets.fixedLabel a u v

open TraceSubsets FiniteSpecialisation in
theorem subsets_controls :
    keeps Joint.make Joint.decode ∧ keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  TraceSubsets.controls

open ChildChoices FiniteSpecialisation.Relative in
theorem children_full {t e d} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    ChildChoices.Requirement t e (CarrierAmplification.Full.decode t d) :=
  ChildChoices.recursion o c h k

open ChildChoices FiniteSpecialisation.Relative in
theorem children_split {t e d} (o : Ty.ok 0 t) (a : Embeds 0 (T t) t e d) :
    ChildChoices.Requirement t e d :=
  ChildChoices.split o a

open ChildChoices SuccessorStep in
theorem children_copy (m K t σ x) :
    (SuccessorStep.interp (ChildChoices.menu m K) t σ).holds (ChildChoices.up t x) ↔
      (SuccessorStep.interp m t σ).holds x :=
  ChildChoices.independent m K t σ x

open ChildChoices SuccessorStep FiniteSpecialisation.Relative in
theorem children_matrix {m t B} :
    ¬ (J (ChildChoices.narrow m t) (T t)).holds (ChildChoices.input t B) ↔
      ∃ r, picks B r ∧ reflects (J m t) r :=
  ChildChoices.failIff

open ChildChoices SuccessorStep FiniteSpecialisation.Relative in
theorem children_thin {t e d f} (a : Embeds 0 (T t) t e d) (g : TraceSubsets.Select e d f) (m B) :
    ¬ (J (ChildChoices.narrow m t) t).holds (TraceSubsets.thin e f (ChildChoices.input t B)) ↔
      ∃ r, picks B r ∧ reflects (J m t) r :=
  reflectAt a g m B

open ChildChoices SuccessorStep FiniteSpecialisation.Relative in
theorem children_cover {t e d f B} (a : Embeds 0 (T t) t e d) (g : TraceSubsets.Select e d f)
    (k : ∀ x, responds t e f (ChildChoices.fixed t f) (ChildChoices.result t) B x) (m : Policy) :
    ∃ r, picks B r ∧ reflects (J m t) r :=
  everyCover a g k m

open ChildChoices SuccessorStep FiniteSpecialisation.Relative in
theorem children_read {t e d f} (a : Embeds 0 (T t) t e d) (g : TraceSubsets.Select e d f) :
    (∀ x, ¬ readBack t e f (ExactResources.nothing _) x) ∧
    (∀ Y, sub Y (readBack t e f Y)) ∧
    (∀ m Y, (J m t).holds (readBack t e f Y) ↔ (J m t).holds Y) :=
  ⟨ChildChoices.silent a g,ChildChoices.included g t,ChildChoices.universal a g⟩

open ChildChoices SuccessorStep FiniteSpecialisation.Relative in
theorem children_legal {t e d f m v b R} (a : Embeds 0 (T t) t e d) (g : TraceSubsets.Select e d f)
    (h : TraceSubsets.Drive (ChildChoices.narrow m t) t base v b R)
    (u : ¬ R.holds (TraceSubsets.project v b (ChildChoices.test t e f))) :
    TraceSubsets.Drive (ChildChoices.narrow m t) t base (ChildChoices.fixed t f) (ChildChoices.result t) R ∧
    sub (ChildChoices.fixed t f) v :=
  ChildChoices.trim a g h u

open ChildChoices SuccessorStep FiniteSpecialisation.Relative in
theorem children_identity {t e d f} (o : Ty.ok 0 t) (a : Embeds 0 (T t) t e d)
    (g : TraceSubsets.Select e d f) {D : Nat → SetD} (k : ∀ n, sparse.holds (D n)) (i z) :
    readBack t e f (lines t D) (ChildChoices.line t i z) ↔ D i z :=
  partialIdentity o a g k i z

open ChildChoices FiniteSpecialisation.Relative in
theorem children_square {t e d f} (o : Ty.ok 0 t) (a : Embeds 0 (T t) t e d)
    (g : TraceSubsets.Select e d f) (i j x y) (l : ¬ (i = j ∧ x = y)) :
    let p := ChildChoices.line t i x
    let r := ChildChoices.line t j y
    ¬ square t (q t f p p) (q t f p r) (q t f r p) (q t f r r) :=
  notSquare o a g i j x y l

open ChildChoices FiniteSpecialisation.Relative in
theorem children_joint {t e d z} (o : Ty.ok 0 t) (a : Embeds 0 (T t) t e d)
    (k : ExactResources.trace TraceRelabeling.forest e d (sample t) z)
    {i j : ChildChoices.Key} (w : i ≠ j) :
    belowSpine (mixed (exchange t i i) (exchange t i j) (exchange t j i) (exchange t j j)) t z :=
  ChildChoices.joint o a k w

open ChildChoices SuccessorStep in
theorem children_first (m t) :
    ¬ (iteratorStep (ChildChoices.narrow m t) ChildChoices.missing).holds (ChildChoices.forget t) :=
  ChildChoices.noMap m t

open ChildChoices FiniteSpecialisation in
theorem children_controls :
    ChildChoices.transfer (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    ChildChoices.transfer (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  ChildChoices.controls

open ProperArguments FiniteSpecialisation.Relative in
theorem proper_full {t e d} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    ProperArguments.Requirement t e (CarrierAmplification.Full.decode t d) :=
  ProperArguments.recursion o c h k

open ProperArguments FiniteSpecialisation.Relative in
theorem proper_split {t e d} (a : Embeds 0 (T t) t e d) :
    ProperArguments.Requirement t e d :=
  ProperArguments.split a

open ProperArguments SuccessorStep FiniteSpecialisation.Relative in
theorem proper_least {t e d f} (a : Embeds 0 (T t) t e d) (g : TraceSubsets.Select e d f) (m) :
    ∃ r : Frame t, focused r (ChildChoices.test t e f) ∧
      minimum (accepts m r (ChildChoices.test t e f)) (J m t) ∧
      ∀ S, (J m t).holds S ↔ ∀ V, accepts m r (ChildChoices.test t e f) V → V.holds S := by
  obtain ⟨r,w,h⟩ := witness a g m
  exact ⟨r,w,leastSolution h,intersection (leastSolution h)⟩

open ProperArguments SuccessorStep FiniteSpecialisation.Relative in
theorem proper_all {t e d f} (a : Embeds 0 (T t) t e d) (g : TraceSubsets.Select e d f) (m V) :
    (∃ r : Frame t, focused r (ChildChoices.test t e f) ∧
      accepts m r (ChildChoices.test t e f) V) ↔ le (J m t) V :=
  allFrames a g m V

open ProperArguments SuccessorStep ChildChoices in
theorem proper_site {t m x U} {r : Frame t}
    (h : greatest (possible m r x) (outside U)) :
    ∃ s y τ, Uses r s y ∧
      maximum (fun X => loses (SuccessorStep.interp (ProperArguments.menu m (outside U)) s τ)
        (SuccessorStep.interp (ProperArguments.menu m (plus (outside U) X)) s τ) y) U ∧
          ProperArguments.Reach m U false s y :=
  fixedSite h

open ProperArguments SuccessorStep ChildChoices in
theorem proper_union {m U t x σ} (h : Site m U t x σ) (S) :
    U.holds S ↔ ∃ X, ¬ clause m (outside U) t x σ X ∧ X.holds S :=
  ProperArguments.union h.greatest S

open ProperArguments SuccessorStep FiniteSpecialisation.Relative in
theorem proper_disjunction {t e d f} (a : Embeds 0 (T t) t e d)
    (g : TraceSubsets.Select e d f) (m Y) :
    (J (several m) t).holds (pack t e f Y) ↔ ∃ i, (J m t).holds (Y i) :=
  disjunction a g m Y

open ProperArguments SuccessorStep FiniteSpecialisation.Relative in
theorem proper_occurrence {t e d f m b x σ} (a : Embeds 0 (T t) t e d)
    (g : TraceSubsets.Select e d f)
    (h : Site (several m) (J (several m) t) b x σ) :
    ∃ u j τ y φ r, AtArgument (outer m t) (J (several m) t) u j τ y b 0 σ x ∧
      Single m t e f u j τ y φ r :=
  inner a g h

open ProperArguments in
theorem proper_mirror (m U) :
    Site m U body mirror (given U) ∧ AtArgument (ProperArguments.menu m (ChildChoices.outside U))
      U simple 0 (given U) mirror body 0 (given U) mirror :=
  imitate m U

open ProperArguments SuccessorStep FiniteSpecialisation.Relative in
theorem proper_escape {t e d f} (a : Embeds 0 (T t) t e d) (g : TraceSubsets.Select e d f) (m) :
    let U := J (several m) t
    Single m t e f simple 0 (given U) mirror id [false] :=
  escape a g m

open ProperArguments ProperArguments.Restriction SuccessorStep in
theorem proper_unrestricted (m) :
    focused frame (one Restriction.pair) ∧
    greatest (possible m frame (one Restriction.pair)) (ChildChoices.outside U₀) ∧
    (SuccessorStep.interp (menu m (plus (ChildChoices.outside U₀) U₀)) A₀ base).holds (one a₀) ∧
    loses (SuccessorStep.interp (menu m (ChildChoices.outside U₀)) D₀ base)
      (SuccessorStep.interp (menu m (plus (ChildChoices.outside U₀) U₀)) D₀ base) (one d₁) ∧
    Site m U₀ Restriction.inner (one d₀) base ∧
    ∀ X, clause m (fun _ => True) Restriction.inner (one d₀) base X :=
  Restriction.counter m

open ProperArguments FiniteSpecialisation in
theorem proper_controls :
    ProperArguments.transfer (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    ProperArguments.transfer (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  ProperArguments.controls

open MarkerChanges TraceRelabeling in
theorem marker_channel {i j} (a : i ≠ j) (t) :
    Live (Change i j) (many (Change i j)) (ExactResources.table forest t) :=
  MarkerChanges.channel a t

open MarkerChanges TraceRelabeling in
theorem marker_bridge {s t e d i j u u' v}
    (a : Embeds 0 s t e d) (b : Input i j s u u') (n : count j u = 0)
    (r : ExactResources.trace forest e d u v) :
    ∃ x y k, Bridge i j s t e d u u' v x y k :=
  MarkerChanges.connect a b n r

open MarkerChanges FiniteSpecialisation.Relative in
theorem marker_recursion {t e d} (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    MarkerChanges.Requirement t e (CarrierAmplification.Full.decode t d) :=
  MarkerChanges.recursion o c h k

open MarkerChanges FiniteSpecialisation.Relative in
theorem marker_split {t e d} (a : Embeds 0 (T t) t e d) :
    MarkerChanges.Requirement t e d :=
  MarkerChanges.split a

open MarkerChanges FiniteSpecialisation.Relative SuccessorStep in
theorem marker_change (m t) :
    (¬ (J (env m (J m t)) (T t)).holds (query t 1)) ∧
    (J (env m (J m t)) (T t)).holds (query t 3) :=
  ⟨rejects m t,accepts m t⟩

open MarkerChanges FiniteSpecialisation.Relative in
theorem marker_streams {t e d m b w z y τ L} (a : Embeds 0 (T t) t e d)
    (h : Boundary (ProperArguments.several m) (SuccessorStep.J (ProperArguments.several m) t)
      b w z y τ L) :
    tests m t e d b τ (plus (SuccessorStep.atType y L) z) :=
  MarkerChanges.streams a h

open MarkerChanges FiniteSpecialisation in
theorem marker_controls :
    exercise (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    exercise (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  MarkerChanges.controls

open LocalCharges TraceRelabeling MarkerChanges in
theorem local_isolate {s t e y u' u x a q l b w z r}
    (f : Has 0 [] e (.arr s t)) (m : ExactResources.table forest e y (ExactResources.single u'))
    (j : ChargedTests.rigid forest s u) (g : ChargedTests.rigid forest t x)
    (o : clean s u) (n : clean t x)
    (p : Place a 0 q true s u u' l) (d : Place b w z true t x y r) :
    w = 0 ∧ ∀ h, localBill b z h = localBill a q h :=
  LocalCharges.isolate f m j g o n p d

open LocalCharges FiniteSpecialisation.Relative in
theorem local_recursion {t e d} (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    LocalCharges.Requirement t e (CarrierAmplification.Full.decode t d) :=
  LocalCharges.recursion o c h k

open LocalCharges FiniteSpecialisation.Relative in
theorem local_split {t e d} (o : t.ok 0) (a : Embeds 0 (T t) t e d) :
    LocalCharges.Requirement t e d :=
  LocalCharges.split o a

open LocalCharges FiniteSpecialisation.Relative TraceRelabeling in
theorem local_row {t e d v q} (o : t.ok 0) (a : Embeds 0 (T t) t e d) (g : Ready t v)
    (c : ExactResources.trace forest e d (chosen t v 1) q) :
    ∃ u u' l b z r, Match t e d v (wash.term q) u u' l b z r :=
  atRow o a g c

open LocalCharges FiniteSpecialisation.Relative in
theorem local_occurrence {t e d f m b k σ x ρ r} (a : Embeds 0 (T t) t e d)
    (g : TraceSubsets.Select e d f)
    (c : Common (active m t) m t (candidate m t) (locked t e f) b k σ x ρ r) :
    combined m t e f b k σ x ρ r :=
  sameKey a g c

open LocalCharges FiniteSpecialisation in
theorem local_controls :
    exercise (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    exercise (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  LocalCharges.controls

open KeyChanges TraceRelabeling in
theorem key_delivery {s t e d u u' x y v} (a : Embeds 0 s t e d) (b : Request s u u' x y)
    (i : ExactResources.trace forest e d u v) :
    ∃ z z' k w r, Delivery s t e d u u' x y v z z' k w r :=
  KeyChanges.deliver a b i

open KeyChanges FiniteSpecialisation.Relative in
theorem key_recursion {t e d} (o : t.ok 0) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (Interaction.recursion t (T a))) (k : Algebra.Law t e d) :
    KeyChanges.Requirement t e (CarrierAmplification.Full.decode t d) :=
  KeyChanges.recursion o c h k

open KeyChanges FiniteSpecialisation.Relative in
theorem key_split {t e d} (o : t.ok 0) (a : Embeds 0 (T t) t e d) :
    KeyChanges.Requirement t e d :=
  KeyChanges.split o a

open KeyChanges FiniteSpecialisation.Relative TraceRelabeling in
theorem key_match {t e d v q} (o : t.ok 0) (a : Embeds 0 (T t) t e d) (p : Pivot t e d v)
    (i : ExactResources.trace forest e d (old t v) q) :
    ∃ z z' k w r, Match t e d v q z z' k w r :=
  KeyChanges.atKey o a p i

open KeyChanges FiniteSpecialisation.Relative SuccessorStep in
theorem key_pack {t e d f v} (a : Embeds 0 (T t) t e d)
    (g : TraceSubsets.Select e d f) (p : Pivot t e d v) (m B) :
    (J (mid m) t).holds (pack t e f v B) ↔ ∃ i, (J m t).holds (B i) :=
  KeyChanges.packed a g p m B

open KeyChanges FiniteSpecialisation.Relative SuccessorStep in
theorem key_agreement {t e d v q z z' k w r f R}
    (h : Match t e d v q z z' k w r) (s : TraceSubsets.Select e d f)
    (m K) (b : treatsAlike R) :
    let U := J (outer m R) t
    let u := sound (J m t) R v (key 1) K
    (U.holds (stage t e f v K z) ↔ u) ∧ (U.holds (stage t e f v K z') ↔ u) :=
  h.agreement _ s m K R b

open KeyChanges FiniteSpecialisation in
theorem key_controls :
    exercise (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    exercise (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    TraceSubsets.keeps Joint.make Joint.decode ∧ TraceSubsets.keeps Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs :=
  KeyChanges.controls

open KeyChanges SuccessorStep in
theorem key_greatest {t e d v q z z' k w r f}
    (h : Match t e d v q z z' k w r) (s : TraceSubsets.Select e d f) (m R) :
    let U := J (outer m (liftTest v R)) t
    let b := included R (J m t)
    (U.holds (stage t e f v everyNode z) ↔ b) ∧
      (U.holds (stage t e f v everyNode z') ↔ b) :=
  KeyChanges.greatest h s m R

end FrontierResearch.StageTests
