import FrontierResearch.Fibre.Rows

namespace F17.Fibre
open Pure.Model Square
open Tags (codes bot cb ap apBot point cp)

inductive Body : Ty → Prop where
  | var (i) : Body (.var i)
  | arr {a b} : Body a → Body b → Body (.arr a b)
  | poly {a} : Body a → Body (P a)

def bits : Can := ⟨fun x => bit (x .a) = bit (x .b),rfl⟩
def σ : Assignment := fun _ => bits
def policy (extra : Prop) : Policy :=
  fun i c => three i ∧ (i = 0 ∨ c = total ∨ (extra ∧ i = 3 ∧ c = bits))

theorem zero (e c) : policy e 0 c := ⟨by unfold three; decide,Or.inl rfl⟩

theorem polyTest (e t ρ x) : holds (policy e) (P t) ρ x ↔
    ∀ i, three i → ∀ u, good u → holds (policy e) t ρ (atTag x i u) :=
  poly three (fun _ h => ⟨h,Or.inr (Or.inl rfl)⟩) (fun _ _ h => h.1) t ρ x

theorem Body.same {t} (h : Body t) (ρ x) :
    holds (policy False) t ρ x ↔ holds (policy True) t ρ x := by
  induction h generalizing x with
  | var => rfl
  | arr _ _ ha hb => simp only [holds,ha,hb]
  | poly _ ih => simp only [polyTest,ih]

def two (x y : D) := row x y x y
theorem goodTwo {x y} (a : Closed x) (b : Closed y) : good (two x y) := by
  intro j; cases j <;> first | exact a | exact b

/-- For a body at bit assignments, the last two places are immaterial. -/
theorem Body.finite {t} (h : Body t) :
    ∃ R, Few R ∧ ∀ x, holds (policy True) t σ x ↔ R (x .a) (x .b) := by
  induction h with
  | var =>
    refine ⟨fun x y => bit x = bit y,?_,fun _ => Iff.rfl⟩
    refine ⟨[fun y => 0 = bit y,fun y => 1 = bit y],fun x => ?_⟩
    have k := bound x
    rcases show bit x = 0 ∨ bit x = 1 by omega with e|e <;> simp [e]
  | arr _ _ ha hb =>
    obtain ⟨A,a,sa⟩ := ha
    obtain ⟨B,b,sb⟩ := hb
    refine ⟨arrow A B,fewArrow a b,fun x => ?_⟩
    constructor
    · intro r u v hu hv h
      exact (sb _).mp (r _ (goodTwo hu hv) ((sa _).mpr h))
    · intro r y hy h
      exact (sb _).mpr (r _ _ (hy .a) (hy .b) ((sa _).mp h))
  | poly _ ih =>
    obtain ⟨R,r,s⟩ := ih
    refine ⟨polyRel R,fewPoly r,fun x => ?_⟩
    rw [polyTest]
    constructor
    · intro h i hi u v hu hv
      exact (s _).mp (h i hi _ (goodTwo hu hv))
    · intro h i hi y hy
      exact (s _).mpr (h i hi _ _ (hy .a) (hy .b))

def hi := point .ground

theorem hiAp {x} (hx : Closed x) : ap hi x = hi := by
  have e : hi = point (.arr [] .ground) := by
    funext b; apply propext
    exact ⟨fun h => Ent.trans (Ent.arrow (a := .arr [] .ground) (b := .ground) (by simp [dom]) Ent.refl) h,
      fun h => Ent.trans (Ent.arrow (a := .ground) (b := .arr [] .ground) (by simp [dom]) Ent.refl) h⟩
  exact (congrArg (fun y => ap y x) e).trans (Tags.supply _ _ hx (by simp [Fits]))

theorem Body.high {t} (h : Body t) : holds (policy True) t σ (diag hi) := by
  induction h with
  | var => rfl
  | arr _ _ _ ih =>
    intro x hx _
    rw [show act (diag hi) x = diag hi from funext fun j => hiAp (hx j)]
    exact ih
  | poly _ ih =>
    rw [polyTest]
    intro i _ x hx
    have e : atTag (diag hi) i x = diag hi := by
      funext j
      simp only [atTag,diag,obs,hiAp (codes.valid i),hiAp (hx j)]
    rwa [e]

theorem Body.diff {t} (h : Body t) : ¬ holds (policy True) t σ (two hi bot) := by
  induction h with
  | var =>
    change ¬ bit (point .ground) = bit bot
    simp
  | arr _ _ _ ih =>
    intro h
    have e : act (two hi bot) (diag bot) = two hi bot := by
      funext j; cases j <;> first | exact hiAp cb | exact apBot _
    exact ih (e ▸ h (diag bot) (fun _ => cb) (basic _ _ _))
  | poly _ ih =>
    rw [polyTest]
    intro h
    have e : atTag (two hi bot) 0 (diag bot) = two hi bot := by
      funext j; cases j <;>
        simp only [two,atTag,row,diag,obs,hiAp (codes.valid 0),hiAp cb,apBot]
    exact ih (e ▸ h 0 (by unfold three; decide) _ (fun _ => cb))

end F17.Fibre
