import FrontierResearch.Growth.Policy

/-! Test the maps separately for each number, with only finitely
many requests for each positive token. -/
namespace F17.Growth
open Pure.Model
open Diagonal (key code)
open Tags (ap bot token point absD constFin finAp eval closedAbs)
open Tags.Boundary (finId)
open Finite (reserved)

def guard (j : D) (d : Nat) := ∀ i ∈ reserved, seen i (ap j (probe i none)) d

def fires (n : Ty) (w t j u : D) (d : Nat) :=
  t (key n) ∧ guard j d ∧ ap u w (token d)

def advance (n : Ty) (w t j u : D) : D := fun a =>
  point (token 0) a ∨ ∃ d, fires n w t j u d ∧ point (token (d+1)) a

theorem guardFin {j} (b : Tags.Fin j) (x d) :
    FiniteAt x (fun y => guard (j y) d) :=
  Joins.every reserved (fun i y => seen i (ap (j y) (probe i none)) d)
    (fun i => finAp (finAp (finAp b (constFin (probe i none))) (constFin (code i)))
      (constFin (handler none)) x (token d))

theorem advanceFin (n w) {t j u} (a : Tags.Fin t) (b : Tags.Fin j) (c : Tags.Fin u) :
    Tags.Fin (fun x => advance n w (t x) (j x) (u x)) := by
  rintro x v (e|⟨d,p,g⟩)
  · exact ⟨[],by simp [Fits],fun _ _ => .inl e⟩
  obtain ⟨l,f,r⟩ := both (a x (key n))
    (both (guardFin b x d) (finAp c (constFin w) x (token d))) p
  exact ⟨l,f,fun y h => .inr ⟨d,r y h,g⟩⟩

theorem advanceClosed (n w t j u) : Closed (advance n w t j u) := by
  rintro a b e (z|⟨d,k,h⟩)
  · exact .inl (Ent.trans z e)
  exact .inr ⟨d,k,Ent.trans h e⟩

def stage (n w t j) := absD (fun u => absD (fun _ => advance n w t j u))
def step (n w) := absD (fun t => absD (stage n w t))

theorem outer (n w) : Tags.Fin (fun t => absD (stage n w t)) :=
  fun x a => advanceFin n w finId (constFin (hull (dom a))) (constFin (hull (dom (cod a))))
    x (cod (cod (cod a)))

theorem middle (n w t) : Tags.Fin (stage n w t) :=
  fun x a => advanceFin n w (constFin t) finId (constFin (hull (dom a))) x (cod (cod a))

theorem inner (n w t j) : Tags.Fin (fun u => absD (fun _ => advance n w t j u)) :=
  fun x a => advanceFin n w (constFin t) (constFin j) finId x (cod a)

theorem stepClosed (n w) : Closed (step n w) :=
  closedAbs (outer _ _) (fun _ _ => closedAbs (middle _ _ _) (fun _ _ =>
    closedAbs (inner _ _ _ _) (fun _ _ => closedAbs (constFin _)
      (fun _ _ => advanceClosed _ _ _ _ _))))

theorem runStep (n w) {t j u p} (a : Closed t) (b : Closed j) (c : Closed u) (d : Closed p) :
    ap (ap (ap (ap (step n w) t) j) u) p = advance n w t j u := by
  rw [step,eval (outer _ _) a,eval (middle _ _ _) b,stage,eval (inner _ _ _ _) c,
    eval (constFin _) d]

def bounded (x : D) := ∃ b, ∀ d, b ≤ d → ¬ x (token d)

theorem nextBound {n w t j u} (h : ∃ b, ∀ d, b ≤ d → ¬ fires n w t j u d) :
    bounded (advance n w t j u) := by
  obtain ⟨b,g⟩ := h
  refine ⟨b+1,?_⟩
  rintro d a (p|⟨k,v,r⟩)
  · have e : 0 = d := Tags.unique p
    omega
  have e : k+1 = d := Tags.unique r
  exact g k (by omega) v

end F17.Growth
