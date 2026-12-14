import FrontierResearch.LimitChoices.Controls

/-! The original readers preserve intersections. Using the limit
implication for them would already contradict their real constructors. -/
namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (Can ap initial closedAp)
open PredicateChoices (term)

def reads (W : Policy) (R : Ty) (q : Can) (p : D) :=
  holds W R (Tags.extendAt 0 q initial) p

def cover (W : Policy) (n : Ty) (L : Nat → Can) :=
  ∀ x, Closed x → (∀ i, (L i).holds x) → (J W n).holds x

open FiniteSpecialisation in
theorem readers (d M) {L R : Nat → Can}
    (u : Probes.limit Joint.make ≤ d) (v : Probes.limit Binary.make ≤ d) (w : 1 ≤ d)
    (kl : cover (menu d M) Joint.N L) (kr : cover (menu d M) Binary.N R)
    {x y} (cx : Closed x) (cy : Closed y)
    (px : ∀ i, reads (menu d M) (Joint.P a) (L i) x)
    (py : ∀ i, reads (menu d M) (Binary.F a) (R i) y) :
    (J (menu d M) Joint.N).holds (ap (raw Joint.N Joint.make) x) ∧
    (J (menu d M) Binary.N).holds (ap (raw Binary.N Binary.make) y) := by
  have g := narrow d M u v
  constructor
  · apply term Joint.N g (baseOpen _ _ _ w) (fun _ h => h.2.2.1) Joint.types.1 x cx
    intro i oi q l z cz t
    rw [weaken]
    apply kl _ (closedAp (closedAp cx _) _)
    exact fun j => px j i oi q l z cz t
  apply term Binary.N g (baseOpen _ _ _ w) (fun _ h => h.2.2.2) Binary.types.1 y cy
  intro z cz t
  apply kr _ (closedAp cy _)
  exact fun j => py j z cz (by rwa [fixed (show bit.ok 0 from BooleanPairing.okB) _ _ initial])

end F17.LimitChoices
