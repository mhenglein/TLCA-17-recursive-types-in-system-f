import FrontierResearch.Tags.Spine

namespace F17.Tags
open Pure.Model

def point (a : Tok) : D := fun b => Ent a b
theorem cp (a) : Closed (point a) := fun _ _ e h => Ent.trans h e

theorem supply (us a) {x} (_hx : Closed x) (h : Fits x us) :
    ap (point (.arr us a)) x = point a := by
  funext b; apply propext
  constructor
  · rintro ⟨vs,e,_⟩; exact (view e).2
  · intro e
    exact ⟨us,Ent.arrow (a := .arr us a) (b := .arr us b) (fun u m => ⟨u,m,.refl⟩) e,h⟩

theorem miss (us a) {x} (hx : Closed x) (h : ¬ Fits x us) :
    ap (point (.arr us a)) x = bot := by
  funext b; apply propext
  constructor
  · rintro ⟨vs,e,k⟩
    exact h (fun u m => extend hx k ((view e).1 u m))
  · intro e; exact False.elim e

/-- The singleton requirement occurs at exactly depth i. -/
def token : Nat → Tok
  | 0 => .arr [.ground] .ground
  | i+1 => .arr [] (token i)

theorem noGround (i) : ¬ Ent (token i) .ground := by
  induction i with
  | zero =>
    intro e
    obtain ⟨v,h,_⟩ := (view e).1 .ground (by simp [token,dom])
    simp [dom] at h
  | succ i ih => exact fun e => ih (view e).2

theorem unique {i j} (e : Ent (token i) (token j)) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨v,h,_⟩ := (view e).1 .ground (by simp [token,dom])
      simp [token,dom] at h
  | succ i ih =>
    cases j with
    | zero => exact False.elim (noGround i (view e).2)
    | succ j => exact congrArg Nat.succ (ih (view e).2)

def codes : Codes where
  get
    | 0 => bot
    | i+1 => point (token i)
  valid
    | 0 => cb
    | i+1 => cp (token i)
  zero := rfl

theorem privateToken {i j} (h : codes.get j (token i)) : j = i+1 := by
  cases j with
  | zero => exact False.elim h
  | succ j => exact congrArg Nat.succ (unique h)

def test : Ty → Tok
  | .var _ => .ground
  | .arr _ b => .arr [] (test b)
  | .all b => .arr [token (count b)] (test b)

def tiny : Can := ⟨fun f => f = bot,rfl⟩
def initial : Assignment := fun _ => tiny

theorem same : extendAt 0 tiny initial = initial := by
  funext i; cases i <;> rfl

/-- A failure requires every one of the private tags. -/
theorem needs (t : Ty) {W : World} (σ : Assignment)
    (h : ¬ holds codes W t σ (point (test t))) :
    ∀ i, i < count t → W (i+1) := by
  induction t generalizing σ with
  | var i => intro j hj; exact False.elim (Nat.not_lt_zero j hj)
  | arr a b _ hb =>
    apply hb σ
    intro good
    apply h
    intro x hx _
    rw [test,supply _ _ hx (by simp [Fits])]
    exact good
  | all b hb =>
    intro i hi
    apply Classical.byContradiction
    intro bad
    apply h
    intro j hj c
    by_cases k : Fits (codes.get j) [token (count b)]
    · have eq := privateToken (i := count b) (k _ (by simp))
      rw [test, supply _ _ (codes.valid j) k]
      apply Classical.byContradiction
      intro e
      apply bad
      change i < count b + 1 at hi
      by_cases u : i = count b
      · rw [u,← eq]; exact hj
      · exact hb _ e i (by omega)
    · rw [test,miss _ _ (codes.valid j) k]
      exact basic _ _ _ _

theorem fails (t : Ty) : ¬ holds codes allTags t initial (point (test t)) := by
  induction t with
  | var i =>
    intro h
    change point .ground = bot at h
    have y : point .ground .ground := .refl
    rw [h] at y
    exact y
  | arr a b _ hb =>
    intro h
    have e := h bot cb (basic _ _ _ _)
    rw [test, supply _ _ cb (by simp [Fits])] at e
    exact hb e
  | all b hb =>
    intro h
    have e := h (count b + 1) trivial tiny
    have k : Fits (codes.get (count b + 1)) [token (count b)] := by
      simp only [Fits,List.mem_singleton]; intro u hu; subst u; exact Ent.refl
    rw [same,test,supply _ _ (codes.valid _) k] at e
    exact hb e

end F17.Tags
