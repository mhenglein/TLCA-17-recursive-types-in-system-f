import FrontierResearch.ArbitraryCarrier.Reader
import FrontierResearch.FiniteSpecialisation.AtTarget

/-! Test an open split at a private type code. Arbitrarily change
the menu there while retaining the typing of both fixed maps. -/
namespace F17.CarrierAmplification
open Pure.Model Diagonal Probes FiniteSpecialisation.Relative
open Tags (Can ap cb bot cp initial closedAp absD closedAbs finAp constFin eval)
open Tags.Boundary (finId)

def wide (e d : Tm) (b : Ty) := b.ok 0 ∧ rigid b ∧ limit e < width b ∧ limit d < width b

theorem fresh (e d) : ∃ b, wide e d b := by
  let k := max (limit e) (limit d)
  have a : spare k 0 ∈ supply k 0 := by simp [supply]
  obtain ⟨o,r,h⟩ := Probes.fresh a
  exact ⟨_,o,r,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h,
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h⟩

def menu (W : Policy) (e d : Tm) := ∀ i, ¬ wide e d i → ∀ q, W i q

variable {b n : Ty} {W : Policy} {e d m : Tm}

theorem free (a : menu W e d) : ∀ q, W vv q :=
  a _ (fun h => Nat.not_lt_zero _ h.2.2.1)

theorem thin (m : Tm) (k Γ) :
    ¬ contains (fun i _ => limit m < width i) k Γ m := by
  suffices h : ∀ z, limit m ≤ z → ¬ contains (fun i _ => z < width i) k Γ m from
    h _ (Nat.le_refl _)
  induction m generalizing Γ k with
  | var => exact fun _ _ h => h
  | lam _ _ p | gen _ p => exact p _ _
  | app _ _ p q =>
    intro z h
    simp only [limit,Nat.max_le] at h
    exact fun t => t.elim (p _ _ _ h.1) (q _ _ _ h.2)
  | inst _ _ p =>
    intro z h
    simp only [limit,Nat.max_le] at h
    rintro (t|⟨_,_,t⟩)
    · exact p _ _ _ h.1 t
    · exact Nat.not_lt_of_ge h.2 t

theorem program (a : menu W e d) (w : ∀ i, wide e d i → limit m < width i)
    {t} (typed : Has 0 [] m t) : holds W t initial (raw I m) := by
  have u : permits W (fun i _ => limit m < width i) := by
    intro i body τ σ f l h ne g
    apply g _ (filledClosed l i _) _
    by_cases v : ∃ k, i = .var k
    · obtain ⟨k,rfl⟩ := v
      exact h k
    · apply a
      intro z
      have eq := z.2.1 _ ⟨v,τ,l,rfl⟩
      exact ne (eq.symm ▸ w _ z)
  exact typing u typed (thin m 0 []) (legalBase I)
    (fun _ => free a _) Stream.Raw.valid (by intro i t ht; simp at ht)

theorem inverse (h : Embeds 0 (T n) n e d) (b) {x} (hx : Closed x) :
    ap (raw b d) (ap (raw b e) x) = x := by
  have lift (m t) (p : Has 0 [] m t) :
      val m (coded (base b)) (push x Stream.Raw.empty) = raw b m := by
    have k := upTm m 0 x (coded (base b)) Stream.Raw.empty
    rw [Stream.still p,insert_zero] at k
    exact k
  have eq := sound h.left (valid (base b)) (Stream.Raw.valid.pushD hx)
  rw [val,val,val,lift _ _ h.decode,lift _ _ h.code] at eq
  exact eq

theorem reflect (h : Embeds 0 (T n) n e d) (a : menu W e d)
    {x} (hx : Closed x) :
    holds W n initial (ap (raw I e) x) ↔ holds W (T n) initial x := by
  constructor
  · intro k
    have y := program a (fun _ z => z.2.2.2) h.decode _ (closedAp (closedRaw I e) x) k
    rw [inverse h I hx] at y
    exact y
  · exact program a (fun _ z => z.2.2.1) h.code x hx

def invoke (b : Ty) (j p s : D) := ap (ap (ap (ap s (code b)) j) bot) p
def request (b j p) := absD fun _ => absD (invoke b j p)
theorem supported (b j p) : Tags.Fin (invoke b j p) :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)
theorem closedRequest (b j p) : Closed (request b j p) :=
  closedAbs (constFin _) fun _ _ => closedAbs (supported _ _ _) fun _ h =>
    closedAp (closedAp (closedAp (closedAp h _) _) _) _
theorem run (b j p i) {s} (hs : Closed s) :
    ap (ap (request b j p) (code i)) s = invoke b j p s := by
  rw [request,eval (constFin _) (show Closed (code i) from cp _),eval (supported _ _ _) hs]

def fits (W : Policy) (n b : Ty) (j p : D) :=
  ∃ q, W b q ∧
    (∀ x, Closed x → q.holds x → holds W n initial (ap j x)) ∧
    ∀ i : Ty, i.ok 0 → ∀ v, W i v → ∀ z, Closed z → v.holds z → q.holds (ap (ap p (code i)) z)

def exceptAt (b : Ty) (j p : D) : Can where
  holds y := y ≠ ExactStep.record (code b) j bot p
  base := (ExactStep.present _ _ _ _).symm

theorem access (o : b.ok 0) (a : menu W e d) {j p} (hj : Closed j) (hp : Closed p) :
    holds W (T n) initial (request b j p) ↔ fits W n b j p := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have g := h _ validVV _ (free a (exceptAt b j p))
      _ ExactStep.closedStep
    have hitStep : (exceptAt b j p).holds (ap (ap (request b j p) (code vv)) ExactStep.step) := by
      apply g
      intro i _ q u f cf hf v cv _ x cx hx
      rw [ExactStep.run (show Closed (code i) from cp _) cf cv cx]
      intro eq
      obtain ⟨t,rfl,_,rfl⟩ := ExactStep.fields eq
      have same : i = b := (hit _ _).mp (t.symm ▸ (show code b (key b) from Ent.refl))
      subst i
      apply bad
      refine ⟨q,u,?_,hx⟩
      intro y cy hy
      have e := hf _ cy hy
      rw [weaken,weaken] at e
      exact e
    rw [run _ _ _ _ ExactStep.closedStep,invoke,ExactStep.run
      (show Closed (code b) from cp _) hj cb hp] at hitStep
    exact hitStep rfl
  · rintro ⟨q,hq,jq,pq⟩ i _ v _ s cs hs
    rw [run _ _ _ _ cs]
    apply hs b o q hq j hj _ bot cb _ p hp pq
    · intro x cx hx
      rw [weaken,weaken]
      exact jq _ cx hx
    · exact fun _ _ _ => by rw [Tags.apBot]; exact v.base

theorem exactChoice (h : Embeds 0 (T n) n e d) (hw : wide e d b) (a : menu W e d)
    {j p} (hj : Closed j) (hp : Closed p) :
    holds W n initial (ap (raw I e) (request b j p)) ↔ fits W n b j p :=
  (reflect h a (closedRequest b j p)).trans (access hw.1 a hj hp)

end F17.CarrierAmplification
