import FrontierResearch.Halving.Descent

namespace F17.Halving
open Pure.Model Square
open Tags (bot cb ap codes closedAp absD closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Fibre (two goodTwo hi)
open Numerals (numeral loop countClosed computes)

variable {W : Policy}

theorem exactOnCounts (w : TagsOK W) (p : Instances.Passes W testType test) (i j) :
    same W i j ↔ i = j := by
  have bound (n i j : Nat) (a : i ≤ n) (b : j ≤ n) (r : same W i j) : i = j := by
    induction n generalizing i j with
    | zero => omega
    | succ n ih =>
      by_cases z : n = 0
      · exact small w r (by omega) (by omega)
      obtain ⟨l,h⟩ := pairHalves w p r
      have first := ih _ _ (by omega) (by omega) l
      have last := ih _ _ (by omega) (by omega) h
      omega
  refine ⟨bound (i+j) i j (by omega) (by omega),?_⟩
  rintro rfl
  exact diagonal _ _

theorem infinite (w : TagsOK W) (p : Instances.Passes W testType test) :
    ¬ Fibre.Few (pairRel W) := by
  intro f
  obtain ⟨i,j,l,e⟩ := Fibre.repeatRow f numeral
  have a : same W i j := (congrFun e _).mpr (diagonal W j)
  exact Nat.ne_of_lt l ((exactOnCounts w p _ _).mp a)

/-- A positive control from the unrestricted policy of C014. -/
theorem positive :
    TagsOK (Fibre.policy True) ∧ Instances.Passes (Fibre.policy True) testType test := by
  refine ⟨⟨Fibre.zero _ _,⟨total,by unfold Fibre.policy three; exact ⟨by decide,.inr (.inl rfl)⟩⟩,
    ⟨total,by unfold Fibre.policy three; exact ⟨by decide,.inr (.inl rfl)⟩⟩⟩,?_⟩
  exact fun x h => typing (W := Fibre.policy True) (ξ := fun _ => bot)
    (ρ := fun j _ => x j) (σ := Instances.start) typed (Fibre.zero True) (fun _ => cb) (fun j _ => h j)
    (fun _ => ⟨0,Fibre.zero _ _,rfl⟩) (by intro i t v; simp at v)

theorem fails {l} (ok : Instances.TableOK l) (m) :
    ¬ Instances.Passes (Rectangles.allow m l) testType test := by
  intro p
  have tags : TagsOK (Rectangles.allow m l) :=
    ⟨⟨by unfold three; decide,.inl ok.low⟩,
     ⟨total,by unfold Rectangles.allow three; exact ⟨by decide,.inl ok.top⟩⟩,
     ⟨total,by unfold Rectangles.allow three; exact ⟨by decide,.inl ok.top⟩⟩⟩
  apply infinite tags p
  obtain ⟨R,f,e⟩ := Rectangles.smallType m ok Six.natural (ρ := Instances.start)
    (fun _ => Instances.readyLeast.1)
  have eq : pairRel (Rectangles.allow m l) = R :=
    funext fun x => funext fun y => propext (e (two x y))
  rwa [eq]

end F17.Halving
