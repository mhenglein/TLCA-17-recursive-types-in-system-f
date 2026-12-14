import FrontierResearch.ChildChoices.Cost

/-! If the demand bags obey an additive rectangle identity, then
activation propagates across the rectangle. Pricing forces the
same additive identity at the terminal variable. -/
namespace F17.ChildChoices
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
variable {m : Policy} {X U : Test} {K : Test → Prop} {x y z : Node}
variable {e d : Tm} {f : Node → Node}
variable {B C : Matrix} {r : Node → Node}

variable {v : SetD} {b : Node → Node} {R : Test} {S Y : SetD}
open TraceSubsets (passed sameName inside monotone)
open scoped ChargedTests
open ChargedTests (guarded rigid fixed basic market freeRates forces price Prices bill amount Plan standard)
open ExactResources (weight weightZero weightOne weightSum singleNe)
open EmptyPath (emptyPath)

open EmptyPath (absent step emptySlot)
variable {a₀ a₁ a₂ a₃ : Node} {l : Policy} {σ : Assign}


def square : Ty → Node → Node → Node → Node → Prop
  | .var _, _, _, _, _ => True
  | .arr _ t, p, q, r, s =>
    forest.tm.arg p + forest.tm.arg s = forest.tm.arg q + forest.tm.arg r ∧
    square t (forest.tm.result p) (forest.tm.result q) (forest.tm.result r) (forest.tm.result s)
  | .all t, p, q, r, s =>
    square t (forest.ty.result p) (forest.ty.result q) (forest.ty.result r) (forest.ty.result s)

theorem sumFits {u w : Bag Node} : fits Y (u+w) ↔ fits Y u ∧ fits Y w := by
  obtain ⟨l,rfl⟩ := listRep u
  obtain ⟨k,rfl⟩ := listRep w
  rw [ExactResources.appendB]
  simp only [fitsAt,List.mem_append]
  constructor
  · intro h;exact ⟨fun x p => h x (.inl p),fun x p => h x (.inr p)⟩
  rintro ⟨h,k⟩ x (e|e)
  · exact h x e
  exact k x e

theorem activeAcross (d : Drive l t σ v b R) (s : square t a₀ a₁ a₂ a₃)
    (p : absent a₁) (u : v a₀) (h : v a₃) : v a₁ := by
  induction d generalizing a₀ a₁ a₂ a₃ with
  | var => trivial
  | @arrow _ t _ x _ _ _ _ _ ih =>
    rw [square] at s
    have e : fits x (forest.tm.arg a₀ + forest.tm.arg a₃) := sumFits.mpr ⟨u.1,h.1⟩
    rw [s.1,sumFits] at e
    exact ⟨e.1,ih s.2 (EmptyPath.step p) u.2 h.2⟩
  | poly _ _ ih =>
    exact ⟨by rw [(emptySlot p).1];exact fitsEmpty _,
      ih s (emptySlot p).2 u.2 h.2⟩

def plan (w : Web) (g : w.D → Int) : (t : Ty) → Plan w t
  | .var _ => ()
  | .arr a b => (fun _ => standard w a,plan w g b)
  | .all a => (g,plan w g a)

noncomputable abbrev debt (g : Node → Int) (t : Ty) :=
  bill (freeRates forest) t (plan forest g t)

theorem equalSum (d : Drive l t σ v b R) (s : square t a₀ a₁ a₂ a₃)
    (w₀ : absent a₀) (w₁ : absent a₁) (w₂ : absent a₂) (w₃ : absent a₃)
    (g : Node → Int) {k} (o : t.ok k) (p : Prices forest) (e : ∀ i, i < k → p i = g) :
    debt g t p a₀ + debt g t p a₃ + g (b a₁) + g (b a₂) =
    debt g t p a₁ + debt g t p a₂ + g (b a₀) + g (b a₃) := by
  induction d generalizing a₀ a₁ a₂ a₃ k p with
  | var σ i =>
    simp only [debt,bill,e i o,id_eq]
    omega
  | @arrow a t _ _ _ _ _ _ _ ih =>
    rw [square] at s
    have u := ih s.2 (EmptyPath.step w₀) (EmptyPath.step w₁)
      (EmptyPath.step w₂) (EmptyPath.step w₃) o.2 p e
    let f := fun z => bill (freeRates forest) a (standard forest a) p z
    have m := congrArg (weight f) s.1
    rw [weightSum,weightSum] at m
    unfold f at m
    simp only [debt,bill,plan,Function.comp_apply] at u ⊢
    have r (a b c d : Int) : a-b+(c-d) = a+c-(b+d) := by omega
    have c (a b w x y z k : Int) (j : a+w+x = b+y+z) :
        a-k+w+x = b-k+y+z := by omega
    rw [r,r,m]
    exact c _ _ _ _ _ _ _ u
  | poly _ _ ih =>
    have j : ∀ i, i < k+1 → front g p i = g := by
      rintro (_|i) h
      · rfl
      exact e i (by omega)
    have a := ih s (emptySlot w₀).2 (emptySlot w₁).2 (emptySlot w₂).2 (emptySlot w₃).2 o _ j
    simp only [debt,bill,plan,Function.comp_apply]
    rw [if_pos (emptySlot w₀).1,if_pos (emptySlot w₁).1,if_pos (emptySlot w₂).1,if_pos (emptySlot w₃).1]
    exact a


theorem debtZero (r : rigid forest t x) (g) :
    debt g t (ChargedTests.zeros forest) x = 0 :=
  ((price r (freeRates forest) (plan forest g t) 0).mp ((r _).mpr rfl)).symm

theorem terminal (o : t.ok 0) (d : Drive l t σ v b R) (s : square t a₀ a₁ a₂ a₃)
    (w₀ : absent a₀) (w₁ : absent a₁) (w₂ : absent a₂) (w₃ : absent a₃)
    (r₀ : rigid forest t a₀) (r₁ : rigid forest t a₁)
    (r₂ : rigid forest t a₂) (r₃ : rigid forest t a₃)
    (l : a₀.1 ≠ a₂.1) : b a₁ = b a₀ := by
  classical
  let g : Node → Int := fun x => if x = b a₀ then 1 else 0
  have a := equalSum d s w₀ w₁ w₂ w₃ g o (ChargedTests.zeros _) (by simp)
  rw [debtZero r₀,debtZero r₁,debtZero r₂,debtZero r₃] at a
  have b₂ : b a₂ ≠ b a₀ := by
    intro e
    apply l
    rw [← sameName d a₀,← sameName d a₂,e]
  unfold g at a
  rw [if_neg b₂,if_pos rfl] at a
  split at a
  · assumption
  split at a <;> omega

end F17.ChildChoices
