import FrontierResearch.KeyChanges.Construct

/-! Keep the fixed address of the changed terminal. Every
use of it retains the same old and new terminal keys. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open SuccessorStep (SetD SetL Test Assign Policy J base arr allT sub call atType needs interp)
open MarkerChanges (Diff plus contra result choiceAt)
variable {m : Policy} {U R : Test} {σ : Assign} {X Y : SetD}


inductive Use (m : Policy) (x y : Node) (w : Bag Nat) (Y : SetD) (R : Test) :
    Bool → (Nat → Bag Nat) → Ty → Node → Node → List Bool → SetD → Assign → Prop where
  | here {i α σ} : α i = w → w ≠ 0 → σ i = R →
      Use m x y w Y R false α (.var i) x y [] Y σ
  | poly {p α u v a r l X σ L Q : _} :
      Diff p (interp m (.all a) σ) X (forest.ty.code l u) (forest.ty.code l v) →
      m.permits L Q → fits L l →
      Use m x y w Y R p (front l α) a u v r (atType X L) (front Q σ) →
      Use m x y w Y R p α (.all a) (forest.ty.code l u) (forest.ty.code l v) (true::r) X σ
  | left {p α u v a c r k q X σ o : _} :
      Diff p (interp m (.arr a c) σ) X (forest.tm.code (single u+k) q)
        (forest.tm.code (single v+k) q) →
      (∀ i, o i → needs X i ∨ member i k) →
      Use m x y w Y R (!p) α a u v r o σ →
      Use m x y w Y R p α (.arr a c) (forest.tm.code (single u+k) q)
        (forest.tm.code (single v+k) q) (false::r) X σ
  | right {p α u v a c r k X σ o : _} :
      Diff p (interp m (.arr a c) σ) X (forest.tm.code k u) (forest.tm.code k v) →
      (interp m a σ).holds o → fits o k →
      Use m x y w Y R p α c u v r (call X o) σ →
      Use m x y w Y R p α (.arr a c) (forest.tm.code k u)
        (forest.tm.code k v) (true::r) X σ

theorem route (a : End x y w p α t u v r) (h : Diff p (interp m t σ) X u v) :
    ∃ Y R, Use m x y w Y R p α t u v r X σ ∧ Diff false R Y x y := by
  induction a generalizing σ X with
  | here e l =>
    rw [interp] at h
    exact ⟨_,_,.here e l rfl,h⟩
  | @poly p α a u v r l _ ih =>
    have c := h
    rw [interp] at c
    cases p
    · obtain ⟨_,_,t,g,f,n⟩ := choiceAt c.1 c.2
      obtain ⟨_,_,o,e⟩ := ih (σ:=front _ σ) (X:=atType X _) ⟨f,n⟩
      exact ⟨_,_,.poly h t g o,e⟩
    obtain ⟨_,_,t,g,f,n⟩ := choiceAt c.2 c.1
    obtain ⟨_,_,o,e⟩ := ih (σ:=front _ σ) (X:=atType X _) ⟨n,f⟩
    exact ⟨_,_,.poly h t g o,e⟩
  | @left p α a c u v r k q _ ih =>
    have d := h
    rw [interp] at d
    cases p
    · obtain ⟨y,s,g,n⟩ := contra d.1 d.2
      obtain ⟨_,_,o,e⟩ := ih (σ:=σ) (X:=y) ⟨n,g⟩
      exact ⟨_,_,.left h s o,e⟩
    obtain ⟨y,s,g,n⟩ := contra d.2 d.1
    obtain ⟨_,_,o,e⟩ := ih (σ:=σ) (X:=y) ⟨g,n⟩
    exact ⟨_,_,.left h s o,e⟩
  | @right p α a c u v r k _ ih =>
    have d := h
    rw [interp] at d
    cases p
    · obtain ⟨y,t,g,f,n⟩ := result d.1 d.2
      obtain ⟨_,_,o,e⟩ := ih (σ:=σ) (X:=call X y) ⟨f,n⟩
      exact ⟨_,_,.right h t g o,e⟩
    obtain ⟨y,t,g,f,n⟩ := result d.2 d.1
    obtain ⟨_,_,o,e⟩ := ih (σ:=σ) (X:=call X y) ⟨n,f⟩
    exact ⟨_,_,.right h t g o,e⟩


theorem allowed (a : Use m x y w Y R p α t u v r X σ)
    (g : ∀ i, α i = w → ∃ L, m.permits L (σ i) ∧ fits L w) :
    ∃ L, m.permits L R ∧ fits L w := by
  induction a with
  | @here i α σ e _ f =>
    rw [← f];exact g i e
  | left _ _ _ j => exact j g
  | right _ _ _ _ j => exact j g
  | poly _ p h _ j =>
    apply j
    rintro (_|i) e
    · exact ⟨_,p,by rw [← e];exact h⟩
    exact g i e

end F17.KeyChanges
