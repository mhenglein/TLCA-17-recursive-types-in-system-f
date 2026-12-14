import FrontierResearch.RigidAnswer.First

/-! Separate the full law from the iterator at open carriers.
The proposed first map is forced to be the exact identity by the
record test. This rules out every spike, including an infinite family. -/
namespace F17.RigidAnswer.Spikes
open Pure.Model Diagonal Polarity
open Tags (Can ap bot cb cp closedAp extendAt tiny)
open Probes (spike)
open Returning (endsAt)
open ArbitraryCarrier (proposal proposalClosed recStep recClosed runRec rejected)

theorem reject {W : Policy} (h : ∀ i, W i topCan) {t j σ} (e : endsAt j t)
    (z : σ j = tiny) : ¬ holds W t σ Fibre.hi := by
  induction t generalizing j σ with
  | var i =>
    simp [endsAt] at e
    rw [holds,e,z]
    intro p
    have y : Fibre.hi = bot := p
    exact (show bot .ground from y ▸ (show Fibre.hi .ground from Ent.refl))
  | arr a c _ ih =>
    intro p
    have k := p bot cb (basic _ _ _)
    rw [Fibre.hiAp cb] at k
    exact ih e z k
  | all a ih =>
    intro p
    have k := p vv validVV topCan (h vv)
    rw [Fibre.hiAp (show Closed (code vv) from cp _)] at k
    exact ih (σ := extendAt 0 topCan σ) (j := j+1) e z k

theorem excludes {b t n w i} (e : endsAt 0 t) (v : available b n i) :
    ¬ holds (big b n w) (.all t) total (spike i) := by
  intro y
  have k := y i v.1 tiny ⟨fun h => False.elim (v.2.2.2.2 h),
    fun h => False.elim (v.2.2.2.1 h.symm)⟩
  rw [Probes.onTag] at k
  exact reject (top b n w) e (σ := extendAt 0 tiny total) rfl k

theorem reserve {b n} (p : Atom b) (z : holes b n) (w q) : big b n w blank q := by
  have a : ¬ ignores b blank := by simp [blank,ignores,show Ty.all (.arr I (.var 0)) ≠ b from p.outer]
  have d : blank ≠ n := by
    intro e
    have y := z I (by rw [← e]; simp [blank,ProperSubtree.below]) Pattern.oi
    have u := p.inner
    unfold I at *
    simp [ignores,u] at y
  exact ⟨fun x => False.elim (a x),fun e => False.elim (d e)⟩

theorem noRule {t k c r a f} (e : endsAt 0 t) (z : onPath 1 t)
    (parts : ∀ b, Atom b → holes b (Polarity.label b (.all t)))
    (hc : Has k [] c (.arr a (.all t))) (hr : Has k [] r (Interaction.recursion (.all t) f)) :
    ¬ Algebra.Law (.all t) c r := by
  intro law
  obtain ⟨b,p,d⟩ := existsAtom (sizeOf (Ty.all t) + sizeOf c + sizeOf r)
  let n := Polarity.label b (.all t)
  let w := startAt b c
  let W := big b n w
  have h : holds W (.all t) total w := constructorPasses p e z (by omega) (by omega) hc
  have agree : agrees W (same b) total := fun _ => top _ _ _ _
  have good := typing (after p (by omega) (parts b p) h) hr (thin (b := b) r (by omega) k [])
    (fun _ => p.ok) agree Stream.Raw.valid (by intro i a y; simp at y)
  let s := proposal n bot w
  have cs : Closed s := proposalClosed _ cb (startClosed b c)
  have pass : Y.holds (ap (callAt b r (recStep s)) w) := by
    apply good blank blankOk _ (reserve p (parts b p) w Y)
      _ (recClosed cs) _ w (startClosed b c)
    · rw [weaken]; exact h
    intro i _ q v j cj jv u cu use x cx _
    rw [runRec _ (show Closed (code i) from cp _) cj cu cx]
    apply Classical.byContradiction
    intro bad
    obtain ⟨rfl,rfl,rfl,loop⟩ := rejected.mp bad
    rcases v.2 rfl with yes|⟨i,vi,yes⟩
    · exact bad (loop ▸ use w (startClosed b c) yes : Y.holds _)
    have y := jv (spike i) (cp _) yes
    rw [weaken,weaken,Church.idAt (show Closed (spike i) from cp _)] at y
    exact excludes e vi y
  exact pass _ _ _ _ (records p law cs) rfl

end F17.RigidAnswer.Spikes
