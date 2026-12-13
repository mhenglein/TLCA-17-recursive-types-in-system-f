import FrontierResearch.Positions.Relation

/-! The private test on a body is finite. A list of arguments suffices to
witness any failure of that test. -/
namespace F17.Positions
open Pure.Model
open Tags (ap apBot closedAp bot cb)
open Fibre (Pred Rel Body Few arrow fewArrow)

abbrev R (t) := holds True t σ

theorem poly (e t ρ x y) : holds e (P t) ρ x y ↔
    ∀ i u v, Closed u → Closed v →
      holds e t ρ (ap (ap x (codeAt i)) u) (ap (ap y (codeAt i)) v) := by
  simp only [P,holds,check,weaken]
  exact ⟨fun a i u v cu cv => a i total (Or.inr (Or.inl rfl)) u v cu cv trivial,
    fun a i _ _ u v cu cv _ => a i u v cu cv⟩

theorem same {t} (h : Body t) (ρ) : holds False t ρ = holds True t ρ := by
  induction h with
  | var => rfl
  | arr _ _ ha hb => simp only [holds,check] at ha hb ⊢; rw [ha,hb]
  | poly _ ih => funext x y; simp only [poly,ih]

def ask (i : Bool) (p : Pred) : Pred := fun g =>
  ∀ y, Closed y → p (ap (ap g (codeAt i)) y)

theorem few {t} (h : Body t) : Few (R t) := by
  induction h with
  | var =>
    refine ⟨[fun y => y = bot,fun y => y ≠ bot],fun x => ?_⟩
    change (fun y => x = bot ↔ y = bot) ∈ _
    by_cases hx : x = bot <;> simp [hx]
  | arr _ _ ha hb => exact fewArrow ha hb
  | @poly t _ ih =>
    obtain ⟨rs,h⟩ := ih
    let ls := [false,true].flatMap (fun i => rs.map (ask i))
    refine ⟨Fibre.meets ls,fun f => ?_⟩
    let J := Bool × {x : D // Closed x}
    let check (j : J) := ask j.1 (R t (ap (ap f (codeAt j.1)) j.2.val))
    have eq : R (P t) f = (fun g => ∀ j, check j g) := by
      funext g
      rw [R,poly]
      exact propext ⟨fun a j y => a j.1 j.2.val y j.2.property,
        fun a i x y u => a (i,⟨x,u⟩) y⟩
    rw [eq]
    exact Fibre.inter check (fun j => List.mem_flatMap.mpr
      ⟨j.1,by cases j.1 <;> simp,List.mem_map.mpr ⟨_,h _,rfl⟩⟩)

theorem high {t} (h : Body t) : R t big big := by
  induction h with
  | var => exact Iff.rfl
  | arr _ _ _ ih => intro x y _ _ _; rw [bigAp,bigAp]; exact ih
  | poly _ ih =>
    rw [R,poly]
    intro i x y _ _
    simp only [bigAp]; exact ih

theorem empty {t} (h : Body t) {x} (cx : Closed x) (hx : R t bot x) : x = bot := by
  induction h generalizing x with
  | var => exact Iff.mp hx rfl
  | arr p _ _ ih =>
    have a := hx big big bigClosed bigClosed (high p)
    rw [apBot] at a
    exact detect cx (ih (closedAp cx _) a)
  | poly _ ih =>
    have a := (poly _ _ _ _ _).mp hx true big big bigClosed bigClosed
    rw [apBot,apBot] at a
    exact detect cx (detect (closedAp cx big) (ih (closedAp (closedAp cx _) _) a))

def call (x : D) : List D → D
  | [] => x
  | u::us => call (ap x u) us

def seen (r : Rel) (x y : D) :=
  ∀ us vs, (∀ a b, Closed a → Closed b → r a b → bit.rel (call a us) (call b vs)) →
    bit.rel (call x us) (call y vs)

theorem observe {t} (h : Body t) {x y} (a : seen (R t) x y) : R t x y := by
  induction h generalizing x y with
  | var => exact a [] [] (fun _ _ _ _ p => p)
  | arr _ _ _ ih =>
    intro u v cu cv r
    apply ih
    intro us vs f
    exact a (u::us) (v::vs) fun _ _ cx cy q =>
      f _ _ (closedAp cx _) (closedAp cy _) (q u v cu cv r)
  | poly _ ih =>
    rw [R,poly]
    intro i u v cu cv
    apply ih
    intro us vs f
    exact a (codeAt i::u::us) (codeAt i::v::vs) fun _ _ cx cy q =>
      f _ _ (closedAp (closedAp cx _) _) (closedAp (closedAp cy _) _)
        ((poly _ _ _ _ _).mp q i u v cu cv)

end F17.Positions
