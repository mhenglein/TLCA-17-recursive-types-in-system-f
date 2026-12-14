import FrontierResearch.RigidAnswer.Game

namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (bot cb ap cp absD closedAbs constFin closedAp eval finAp)
open Tags.Boundary (finId)
open ExactStep (record fields finite)

def node (i : Nat) (p q : D) := record (code (.var i)) p q bot

/-- These are conditions on whole graphs. No graph tests equality. -/
def rules (z y x : D) : Prop :=
  (∀ p q, z = node 0 p q → (y = bot → x = p) ∧ (y ≠ bot → x = q)) ∧
  (∀ p q, z = node 1 p q → x = p ∨ x = q) ∧
  (∀ f, z = node 2 f bot → x = ap f y) ∧
  (∀ f, z = node 3 f bot → ∃ u, Closed u ∧ x = ap f u)

theorem n0 (p q y x) :
    rules (node 0 p q) y x ↔ (y = bot → x = p) ∧ (y ≠ bot → x = q) := by
  refine ⟨fun h => h.1 _ _ rfl,fun h => ⟨?_,?_,?_,?_⟩⟩
  · intro a b eq; obtain ⟨_,rfl,rfl,_⟩ := fields eq; exact h
  all_goals intros; rename_i eq; have := distinct eq; contradiction

theorem n1 (p q y x) : rules (node 1 p q) y x ↔ x = p ∨ x = q := by
  refine ⟨fun h => h.2.1 _ _ rfl,fun h => ⟨?_,?_,?_,?_⟩⟩
  · intro _ _ eq; have := distinct eq; contradiction
  · intro a b eq; obtain ⟨_,rfl,rfl,_⟩ := fields eq; exact h
  all_goals intros; rename_i eq; have := distinct eq; contradiction

theorem n2 (f y x) : rules (node 2 f bot) y x ↔ x = ap f y := by
  refine ⟨fun h => h.2.2.1 _ rfl,fun h => ⟨?_,?_,?_,?_⟩⟩
  · intro _ _ eq; have := distinct eq; contradiction
  · intro _ _ eq; have := distinct eq; contradiction
  · intro u eq; obtain ⟨_,rfl,_⟩ := fields eq; exact h
  · intro _ eq; have := distinct eq; contradiction

theorem n3 (f y x) : rules (node 3 f bot) y x ↔ ∃ u, Closed u ∧ x = ap f u := by
  refine ⟨fun h => h.2.2.2 _ rfl,fun h => ⟨?_,?_,?_,?_⟩⟩
  · intro _ _ eq; have := distinct eq; contradiction
  · intro _ _ eq; have := distinct eq; contradiction
  · intro _ eq; have := distinct eq; contradiction
  · intro u eq; obtain ⟨_,rfl,_⟩ := fields eq; exact h

def op (E : D) (i : Nat) (p q) := game E (node i p q)
theorem opFin (E i) {p q} (a : Tags.Fin p) (b : Tags.Fin q) :
    Tags.Fin (fun x => op E i (p x) (q x)) :=
  gameFin E (finite (constFin _) a b (constFin _))

variable {L : Table} {E : D} {J : D → Prop} {p q f : D}
  (m : increasing L) (h : Reflect (answer rules L) J E)
include m h

theorem both (a : Closed p) (b : Closed q) :
    J (op E 0 p q) ↔ J p ∧ J q := by
  rw [op, play m h (show Closed (node 0 p q) from closedRec _ a b cb)]
  simp only [n0]
  constructor
  · intro v
    obtain ⟨x,_,j,r,_⟩ := v bot cb
    obtain ⟨y,_,k,_,s⟩ := v (node 0 bot bot) (closedRec _ cb cb cb)
    exact ⟨r rfl ▸ j, s (ExactStep.present _ _ _ _) ▸ k⟩
  · rintro ⟨j,k⟩ y _
    by_cases c : y = bot
    · exact ⟨p,a,j,fun _ => rfl,fun v => (v c).elim⟩
    · exact ⟨q,b,k,fun v => (c v).elim,fun _ => rfl⟩

theorem either (a : Closed p) (b : Closed q) :
    J (op E 1 p q) ↔ J p ∨ J q := by
  rw [op, play m h (show Closed (node 1 p q) from closedRec _ a b cb)]
  simp only [n1]
  constructor
  · intro v
    obtain ⟨x,_,j,rfl|rfl⟩ := v bot cb
    · exact .inl j
    · exact .inr j
  · rintro (j|k) y _
    · exact ⟨p,a,j,.inl rfl⟩
    · exact ⟨q,b,k,.inr rfl⟩

theorem every (a : Closed f) :
    J (op E 2 f bot) ↔ ∀ y, Closed y → J (ap f y) := by
  rw [op, play m h (show Closed (node 2 f bot) from closedRec _ a cb cb)]
  simp only [n2]
  constructor
  · intro v y cy
    obtain ⟨x,_,j,rfl⟩ := v _ cy
    exact j
  · exact fun v y cy => ⟨_,closedAp a _,v y cy,rfl⟩

theorem someArg (a : Closed f) :
    J (op E 3 f bot) ↔ ∃ y, Closed y ∧ J (ap f y) := by
  rw [op, play m h (show Closed (node 3 f bot) from closedRec _ a cb cb)]
  simp only [n3]
  constructor
  · intro v
    obtain ⟨x,_,j,y,cy,rfl⟩ := v bot cb
    exact ⟨y,cy,j⟩
  · rintro ⟨y,cy,j⟩ _ _
    exact ⟨_,closedAp a y,j,y,cy,rfl⟩

end F17.RigidAnswer
