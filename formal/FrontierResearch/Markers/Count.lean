import FrontierResearch.Markers.Shape

/-! The finite count concerns only the nonzero choices on the spine. -/
namespace F17.Markers
open Pure.Model
open Positions (check bit total σ)
open Tags (ap codes)
open Fibre (Pred Rel Body Few arrow fewArrow)

theorem bitFew : Few bit.rel := Positions.few (.var 0)
theorem totalFew : Few total.rel := ⟨[fun _ => True],fun _ => List.mem_singleton.mpr rfl⟩

def many (k : Nat) (r : Rel) : Rel := fun x y =>
  ∀ i, i < k → r (ap x (codes.get (i+1))) (ap y (codes.get (i+1)))

theorem manyFew (k) {r} (h : Few r) : Few (many k r) := by
  obtain ⟨rs,e⟩ := h
  let lift (i : Nat) (p : Pred) := fun y => p (ap y (codes.get (i+1)))
  let s := (List.range k).flatMap (fun i => rs.map (lift i))
  refine ⟨Fibre.meets s,fun x => ?_⟩
  let f (i : Fin k) := lift i.val (r (ap x (codes.get (i.val+1))))
  have a : many k r x = (fun y => ∀ i, f i y) :=
    funext fun _ => propext ⟨fun u i => u i.val i.isLt,fun u i v => u ⟨i,v⟩⟩
  rw [a]
  exact Fibre.inter f (fun i => List.mem_flatMap.mpr
    ⟨_,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨_,e _,rfl⟩⟩)

def both (r s : Rel) : Rel :=
  fun x y => r (ap x (codes.get 0)) (ap y (codes.get 0)) ∧ s x y

theorem bothFew {r s} (a : Few r) (b : Few s) : Few (both r s) := by
  obtain ⟨rs,e⟩ := a
  obtain ⟨ss,f⟩ := b
  exact ⟨rs.flatMap (fun p => ss.map (fun q y => p (ap y (codes.get 0)) ∧ q y)),
    fun x => List.mem_flatMap.mpr
      ⟨_,e (ap x (codes.get 0)),List.mem_map.mpr ⟨_,f x,rfl⟩⟩⟩

theorem split (k t) :
    full k (P t) = both (arrow total.rel (full k t)) (many k (arrow bit.rel (full k t))) := by
  funext x y
  simp only [P,full,check,Positions.weaken]
  apply propext
  constructor
  · intro h
    exact ⟨h 0 total (Or.inl rfl),fun i hi => h (i+1) bit (Or.inr ⟨hi,rfl⟩)⟩
  · intro h i c e
    cases i with
    | zero => exact fun u v cu cv _ => h.1 u v cu cv trivial
    | succ i =>
      rcases e with bad|⟨a,rfl⟩
      · contradiction
      · exact h.2 i a

theorem domainFew (k) {a} (p : Body a) : Few (full k a) := by
  induction p with
  | var => exact bitFew
  | arr _ _ h g => exact fewArrow h g
  | poly _ h =>
    rw [split]
    exact bothFew (fewArrow totalFew h) (manyFew k (fewArrow bitFew h))

theorem finite (k) {t} (p : Shape t) : Few (privateOnly k t) := by
  induction p with
  | var => exact bitFew
  | arr h _ _ ih => exact fewArrow (domainFew k h) ih
  | all _ ih => exact manyFew k ih

end F17.Markers
