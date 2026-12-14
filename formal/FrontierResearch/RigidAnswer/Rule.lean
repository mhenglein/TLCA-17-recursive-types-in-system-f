import FrontierResearch.RigidAnswer.Atomic

/-! A negative universal is necessary even with an open carrier,
for any payload. This uses the recording test of ArbitraryCarrier. -/
namespace F17.RigidAnswer.Polarity
open Pure.Model Diagonal
open Tags (Can ap bot cb cp closedAp)
open ArbitraryCarrier (iterator iterLaw proposal entry proposalClosed recStep iterStep
  recClosed iterClosed runRec runIter rejected)
open Joins (identity ci)
open Interaction (recursion)
abbrev Y := ArbitraryCarrier.answer

def startAt (b c) := ap (value b c) bot
def callAt (b r g) := ap (ap (value b r) (code blank)) g

theorem valueClosed (b m) : Closed (value b m) := closedVal m (valid _) Stream.Raw.valid
theorem startClosed (b c) : Closed (startAt b c) := closedAp (valueClosed _ _) _
theorem callClosed (b r g) : Closed (callAt b r g) := closedAp (closedAp (valueClosed _ _) _) _

variable {n a f b : Ty} {c r : Tm} {k : Nat}

theorem observation (p : Atom b) (n r) (g : D) :
    let ξ := push (code blank) (coded (same b))
    let ρ := push bot (push g Stream.Raw.empty)
    (∀ m, val (Algebra.under m) ξ ρ = value b m) ∧
    val (Algebra.foldAt r) ξ ρ = callAt b r g ∧
    tag (Ty.liftAt 0 n) ξ = code (label b n) ∧
    val (.inst ident (n.liftAt 0)) ξ ρ = identity := by
  intro ξ ρ
  have lift (m) : val (Algebra.under m) ξ ρ = value b m := by
    unfold Algebra.under value ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have tn : tag (n.liftAt 0) ξ = code (label b n) := by
    rw [show ξ = insert 0 (code blank) (coded (same b)) from (insert_zero _ _).symm,
      tagUp,packed (τ := same b) (fun _ => p.ok)]
    rfl
  refine ⟨lift,?_,tn,?_⟩
  · simp only [Algebra.foldAt,val,lift]; rfl
  · rw [val,tn]
    exact Tags.eval (Tags.constFin identity) (cp _)

theorem records (p : Atom b) (law : Algebra.Law n c r) {s} (cs : Closed s) :
    let u := callAt b r (recStep s)
    ap u (startAt b c) = entry s (code (label b n)) identity u bot := by
  let g := recStep s
  let ξ := push (code blank) (coded (same b))
  let ρ := push bot (push g Stream.Raw.empty)
  have e := sound law ((valid (same b)).pushD (show Closed (code blank) from cp _))
    ((Stream.Raw.valid.pushD (recClosed cs)).pushD cb)
  obtain ⟨lift,fr,tn,idEq⟩ := observation p n r g
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) bot) =
    ap (ap (ap (ap g (tag (n.liftAt 0) ξ)) (val (.inst ident (n.liftAt 0)) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) bot at e
  rw [fr,lift,tn,idEq,runRec _ (show Closed (code _) from cp _) ci (callClosed _ _ _) cb] at e
  exact e

theorem iterRecords (p : Atom b) (law : iterLaw n c r) {s} (cs : Closed s) :
    let u := callAt b r (iterStep s)
    ap u (startAt b c) = entry s (code (label b n)) identity u bot := by
  let g := iterStep s
  let ξ := push (code blank) (coded (same b))
  let ρ := push bot (push g Stream.Raw.empty)
  have e := sound law ((valid (same b)).pushD (show Closed (code blank) from cp _))
    ((Stream.Raw.valid.pushD (iterClosed cs)).pushD cb)
  obtain ⟨lift,fr,tn,_⟩ := observation p n r g
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) bot) =
    ap (ap (ap g (tag (n.liftAt 0) ξ)) (val (Algebra.foldAt r) ξ ρ)) bot at e
  rw [fr,lift,tn,runIter _ (show Closed (code _) from cp _) (callClosed _ _ _) cb] at e
  exact e

theorem prepare (hc : Has k [] c (.arr a n)) (g : testable true 0 n) (r : Tm) :
    ∃ b, Atom b ∧ sizeOf r < sizeOf b ∧
      holds (menu b) n total (startAt b c) ∧
      ∀ q, menu b (label b n) q → q.holds (startAt b c) := by
  obtain ⟨b,p,d⟩ := existsAtom (sizeOf n + sizeOf c + sizeOf r)
  have h := program p (by omega) hc bot cb (basic _ _ _)
  exact ⟨b,p,by omega,h,fun _ => allChoices p (by omega) g h⟩

theorem activeRequired (hc : Has k [] c (.arr a n)) (hr : Has k [] r (recursion n f))
    (law : Algebra.Law n c r) : ¬ testable true 0 n := by
  intro g
  obtain ⟨b,p,d,h,all⟩ := prepare hc g r
  let w := startAt b c
  let s := proposal (label b n) bot w
  have cs : Closed s := proposalClosed _ cb (startClosed b c)
  have pass : Y.holds (ap (callAt b r (recStep s)) w) := by
    apply program p d hr blank blankOk _ (choices p.outer p.inner Y)
      _ (recClosed cs) _ w (startClosed b c)
    · rw [weaken]; exact h
    intro i _ q v j cj _ u cu use x cx _
    rw [runRec _ (show Closed (code i) from cp _) cj cu cx]
    apply Classical.byContradiction
    intro bad
    obtain ⟨rfl,rfl,rfl,loop⟩ := rejected.mp bad
    exact bad (loop ▸ use w (startClosed b c) (all _ v) : Y.holds _)
  exact pass _ _ _ _ (records p law cs) rfl

theorem iteratorActive (hc : Has k [] c (.arr a n)) (hr : Has k [] r (iterator n f))
    (law : iterLaw n c r) : ¬ testable true 0 n := by
  intro g
  obtain ⟨b,p,d,h,all⟩ := prepare hc g r
  let w := startAt b c
  let s := proposal (label b n) bot w
  have cs : Closed s := proposalClosed _ cb (startClosed b c)
  have pass : Y.holds (ap (callAt b r (iterStep s)) w) := by
    apply program p d hr blank blankOk _ (choices p.outer p.inner Y)
      _ (iterClosed cs) _ w (startClosed b c)
    · rw [weaken]; exact h
    intro i _ q v u cu use x cx _
    rw [runIter _ (show Closed (code i) from cp _) cu cx]
    apply Classical.byContradiction
    intro bad
    obtain ⟨rfl,_,rfl,loop⟩ := rejected.mp bad
    exact bad (loop ▸ use w (startClosed b c) (all _ v) : Y.holds _)
  exact pass _ _ _ _ (iterRecords p law cs) rfl

theorem negativeRequired (hc : Has k [] c (.arr a n)) (hr : Has k [] r (recursion n f))
    (law : Algebra.Law n c r) : ¬ ProperSubtree.positive true n :=
  fun g => activeRequired hc hr law (positive g 0)

theorem iteratorNegative (hc : Has k [] c (.arr a n)) (hr : Has k [] r (iterator n f))
    (law : iterLaw n c r) : ¬ ProperSubtree.positive true n :=
  fun g => iteratorActive hc hr law (positive g 0)

end F17.RigidAnswer.Polarity
