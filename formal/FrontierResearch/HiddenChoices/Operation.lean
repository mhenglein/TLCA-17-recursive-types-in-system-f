import FrontierResearch.HiddenChoices.Readers

namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code)
open FiniteSpecialisation (a)

/-- The body of the quantified iterator step at index k. -/
def tail (k : Nat) := Ty.arr (.arr a (.var (k+1))) (.arr (P a) (.var (k+1)))
def argument (k l d : Nat) (b : Ty) := apart l d b ∨ b = .var k ∨ b = P (.var k)
def operation (k l d : Nat) : Ty → Prop
  | .var i => i = k
  | .arr a b => argument k l d a ∧ operation k l d b
  | .all b => b = tail k ∨ operation (k+1) (l+1) d b

theorem more {k l d b} (p : reader k l d b) : operation k l d b := by
  induction b generalizing k l with
  | var => exact p
  | arr _ _ _ ih => exact ⟨Or.inl p.1,ih p.2⟩
  | all _ ih => exact Or.inr (ih p)

variable {W : Policy} {k l d : Nat} {σ τ : Assignment} {s t u : Palette} {x y : Row} {b : Ty}

theorem atReader (k : Nat) (W τ x) :
    holds W (P (.var k)) τ x ↔ reads W (τ k) x := by
  change (∀ i : Ty, i.ok 0 → ∀ q, W i q → ∀ z, good z → q.holds z →
    holds W (Ty.liftAt 0 (.var k)) (extendAt 0 q τ) (supply x i z)) ↔ _
  simp only [weaken,holds,reads]

theorem transferArg (a : argument k l d b) (g : equalAway l d σ τ)
    (r : σ k = V s u) (p : τ k = V s t) (c : contains u t)
    (v : holds W b σ x) : holds W b τ x := by
  rcases a with a|rfl|rfl
  · rwa [← unaffected W a g]
  · simp only [holds,r,p] at v ⊢
    exact enlarge c v
  rw [atReader,r] at v
  rw [atReader,p]
  exact fun i o q h y z j => enlarge c (v i o q h y z j)

theorem imitateArg (w : finite W) (a : argument k l d b) (g : equalAway l d σ τ)
    (r : σ k = V s u) (p : τ k = V t u) (h : good x) (v : holds W b σ x) :
    ∃ y, good y ∧ agrees x y ∧ holds W b τ y := by
  rcases a with a|rfl|rfl
  · exact ⟨x,h,sameRow _,by rwa [← unaffected W a g]⟩
  · simp only [holds,r,p] at v ⊢
    exact shiftInput v h t
  rw [atReader,r] at v
  simp only [atReader,p]
  exact shiftReader w h v _

/-- Follow a result path to one output, keeping the actual
arguments. Membership of the original head is not a premise. -/
def reaches (W : Policy) : Ty → Assignment → Row → Palette
  | .var _, _, x => fun r => shows r x
  | .arr a b, σ, x => fun r =>
    ∃ y, good y ∧ holds W a σ y ∧ reaches W b σ (act x y) r
  | .all b, σ, x => fun r =>
    ∃ i : Ty, i.ok 0 ∧ ∃ q, W i q ∧ reaches W b (extendAt 0 q σ) (act x (diag (code i))) r

theorem holdsAt {r} (a : operation k l d b) (v : σ k = V s u)
    (h : holds W b σ x) (e : reaches W b σ x r) : u r := by
  induction b generalizing k l σ x with
  | var i =>
    change i = k at a
    subst i; rw [holds,v] at h
    exact present h e
  | arr _ _ _ ih =>
    obtain ⟨z,c,w,p⟩ := e
    exact ih a.2 v (h z c w) p
  | all b ih =>
    obtain ⟨i,o,q,m,p⟩ := e
    rcases a with a|a
    · subst b
      obtain ⟨f,c,y,z,g,j,u'⟩ := p
      have r' : (σ k).holds _ := h i o q m f c y z g j
      rw [v] at r'
      exact present r' u'
    exact ih a (show extendAt 0 q σ (k+1) = _ from v) (h i o q m) p

end F17.HiddenChoices
