import FrontierResearch.ExactResources.Count
import FrontierResearch.ExactResources.Weight

/-! A concrete countable web. There is a term token of every integer
weight. Type tokens have any prescribed integer weights. -/
namespace F17.ExactResources


abbrev D := Int × Nat
def degree (x : D) := x.1

variable {A : Type}

def weighed (s : Slot A Nat) (f : A → Int) : Slot A D where
  code l p := (degree p - weight f l,s.code l p.2)
  arg p := s.arg p.2
  result p := (degree p + weight f (s.arg p.2),s.result p.2)
  left l p := s.left l p.2
  right l p := by
    change (p.1 - weight f l + weight f (s.arg (s.code l p.2)),s.result (s.code l p.2)) = p
    rw [s.left,s.right,Int.sub_add_cancel]
  eta p := by
    change (p.1 + weight f (s.arg p.2) - weight f (s.arg p.2),s.code (s.arg p.2) (s.result p.2)) = p
    rw [s.eta,Int.add_sub_cancel]

noncomputable def web (labels : Nat → Int) : Web where
  D := D
  L := Nat
  tm := weighed (Classical.choice (existsSlot (counted integers naturals))) degree
  ty := weighed (Classical.choice (existsSlot naturals)) labels

noncomputable def signed (labels : Nat → Int) : Grade (web labels) where
  term := degree
  label := labels
  app _ _ := Int.sub_add_cancel _ _
  inst _ _ := Int.sub_add_cancel _ _

theorem nontrivial (labels : Nat → Int) (z : Int) :
    ∃ p : (web labels).D, (signed labels).term p = z :=
  ⟨(z,0),rfl⟩

end F17.ExactResources
