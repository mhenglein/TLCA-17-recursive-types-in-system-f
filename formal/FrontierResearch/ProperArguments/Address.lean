import FrontierResearch.ProperArguments.Projection

/-! Select one occurrence in the argument before choosing
any failing rows. A change of verdict is required at each step. -/
namespace F17.ProperArguments
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project after)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
open ChildChoices (up low plain plainLow noMark typeCopy applyCopy pull
  markers mark full every lower diag gates column point gateOut entry missing outside)
variable {m : Policy} {K L : Test → Prop} {X U V : Test} {e d : Tm} {f : Node → Node}
variable {σ : Assign} {x y z : SetD}
variable {r : Frame t}
open ChildChoices (test below)

variable {p : Bool}
open ChildChoices (stamp inject Matrix targets source gate entry markAt)

variable {b u : Ty} {k : Nat} {ρ : Nat → Nat} {D : Rows → Rows}

abbrev Address := List Bool
variable {τ : Assign} {a' : Address}

def addresses : Ty → List Address
  | .var _ => [[]]
  | .arr a b => (addresses a).map (false :: ·) ++ (addresses b).map (true :: ·)
  | .all b => addresses b

def failedAt (p : Bool) (Q R : Test) (y : SetD) := ¬ (if p then R else Q).holds y
def legalAt (p : Bool) (Q R : Test) (y : SetD) := (if p then R else Q).holds y

theorem connect {P Q R S : Test} (h : loses (arr P Q) (arr R S) x) :
    ∃ y, sub y (needs x) ∧
     ((¬ S.holds (call x y)) ∧ loses R P y ∨ R.holds y ∧ loses Q S (call x y)) := by
  have bad : ¬ ∀ y, R.holds y → S.holds (call x y) := h.2
  obtain ⟨y,a⟩ := Classical.not_forall.mp bad
  obtain ⟨v,n⟩ := Classical.not_imp.mp a
  have u := R.smaller (x:=trim x y) (fun _ c => c.1) v
  rw [← trimmed x y] at n
  refine ⟨trim x y,fun _ c => c.2,?_⟩
  by_cases e : P.holds (trim x y)
  · exact .inr ⟨u,h.1 _ e,n⟩
  exact .inl ⟨n,u,e⟩

theorem linked {P Q R S : Test} (h : diff p (arr P Q) (arr R S) x) :
    ∃ y, sub y (needs x) ∧
     (failedAt p Q S (call x y) ∧ diff (!p) P R y ∨
      legalAt p P R y ∧ diff p Q S (call x y)) := by
  cases p <;> exact connect h

inductive Guided (m : Policy) (W : SetD) :
    Nat → Bool → Ty → Address → Assign → Assign → SetD → Prop where
  | here {k σ τ : _} : loses (σ k) (τ k) W → Guided m W k true (.var k) [] σ τ W
  | left {k p s t f x r σ τ : _} :
      diff p (interp m (.arr s t) σ) (interp m (.arr s t) τ) f →
      sub x (needs f) → failedAt p (interp m t σ) (interp m t τ) (call f x) →
      Guided m W k (!p) s r σ τ x →
      Guided m W k p (.arr s t) (false :: r) σ τ f
  | right {k p s t f x r σ τ : _} :
      diff p (interp m (.arr s t) σ) (interp m (.arr s t) τ) f →
      sub x (needs f) → legalAt p (interp m s σ) (interp m s τ) x →
      Guided m W k p t r σ τ (call f x) →
      Guided m W k p (.arr s t) (true :: r) σ τ f
  | poly {k p t f L X r σ τ : _} :
      diff p (interp m (.all t) σ) (interp m (.all t) τ) f →
      m.permits L X → Guided m W (k+1) p t r (front X σ) (front X τ) (atType f L) →
      Guided m W k p (.all t) r σ τ f

theorem guided (e : extendsAt σ τ k) (h : diff p (interp m t σ) (interp m t τ) x) :
    ∃ r ∈ addresses t, ∃ W, Guided m W k p t r σ τ x := by
  induction t generalizing σ τ k p x with
  | var i =>
    rw [interp,interp] at h
    by_cases g : i = k
    · subst i;cases p
      · exact False.elim (h.2 (e.2 x h.1))
      exact ⟨[],by simp [addresses],x,.here h⟩
    rw [e.1 _ g] at h
    cases p <;> exact False.elim (h.2 h.1)
  | arr a b ih jh =>
    have g := h
    rw [interp,interp] at g
    obtain ⟨y,d,⟨c,w⟩|⟨c,w⟩⟩ := linked g
    · obtain ⟨r,u,Y,v⟩ := ih e w
      exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨_,u,rfl⟩),Y,.left h d c v⟩
    obtain ⟨r,u,Y,v⟩ := jh e w
    exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,u,rfl⟩),Y,.right h d c v⟩
  | all b ih =>
    have g := h
    rw [interp,interp] at g
    obtain ⟨L,X,c,d⟩ := sameAll g
    have f : extendsAt (front X σ) (front X τ) (k+1) := by
      refine ⟨?_,e.2⟩
      rintro (_|i) a
      · rfl
      exact e.1 _ (by omega)
    obtain ⟨r,u,Y,v⟩ := ih f d
    exact ⟨_,u,Y,.poly h c v⟩

theorem guidedFacts (h : Guided m y k p t a' σ τ x) :
    Observe y k p t x ∧ loses (σ k) (τ k) y ∧ diff p (interp m t σ) (interp m t τ) x := by
  induction h with
  | here e => exact ⟨.here _,e,e⟩
  | left h c _ _ ih => exact ⟨.left c ih.1,ih.2.1,h⟩
  | right h c _ _ ih => exact ⟨.right c ih.1,ih.2.1,h⟩
  | poly h _ _ ih => exact ⟨.poly ih.1,ih.2.1,h⟩


def spans (U : Test) (P : Rows → Prop) (ρ : Nat → Nat) :=
  ∀ Y, allBad U Y → ∃ Z, (∀ i, Z (ρ i) = Y i) ∧ P Z

theorem chooseOne {R : A → Rows → Prop} {l : List A}
    (h : spans (J m t) (fun Z => ∃ r ∈ l, R r Z) ρ) :
    ∃ r ∈ l, ∃ ψ : Nat → Nat, spans (J m t) (R r) (ρ ∘ ψ) := by
  induction l generalizing ρ with
  | nil =>
    obtain ⟨_,_,_,u,_⟩ := h _ (trials m t 0)
    contradiction
  | cons r l ih =>
    by_cases v : spans (J m t) (R r) (ρ ∘ fun i => 2*i)
    · exact ⟨r,.head _,_,v⟩
    obtain ⟨Y,u⟩ := Classical.not_forall.mp v
    obtain ⟨p,q⟩ := Classical.not_imp.mp u
    have w : spans (J m t) (fun Z => ∃ r ∈ l, R r Z) (ρ ∘ fun i => 2*i+1) := by
      intro B b
      obtain ⟨Z,c,a,o,y⟩ := h _ (mixed p b)
      refine ⟨Z,fun i => (c _).trans (oddRow _ _ i),a,?_,y⟩
      rcases List.mem_cons.mp o with rfl|z
      · exact False.elim (q ⟨Z,fun i => (c _).trans (evenRow _ _ i),y⟩)
      exact z
    obtain ⟨r',g,j,a⟩ := ih w
    exact ⟨r',.tail _ g,(fun i => 2*i+1) ∘ j,a⟩

noncomputable def atAddressIn (ambient : Policy) (m : Policy) (t : Ty) (e f b k σ x) (r : Address) (Z : Rows) :=
  ∃ W, Guided ambient W k false b r (add k (widen m t e f Z) σ)
    (add k (J (several m) t) σ) x

noncomputable abbrev atAddress (m t) := atAddressIn (outer m t) m t

theorem commonAt {ambient : Policy} (h : recordAt ambient m t e f b k σ x ρ) :
    ∃ r ∈ addresses b, ∃ φ, recordAt ambient m t e f b k σ x φ ∧
      spans (J m t) (atAddressIn ambient m t e f b k σ x r) φ := by
  have p : spans (J m t) (fun Z => ∃ r ∈ addresses b, atAddressIn ambient m t e f b k σ x r Z) ρ := by
    intro Y u
    obtain ⟨Z,q,l⟩ := h.2 Y u
    exact ⟨Z,q,guided (m:=ambient) (t:=b) (x:=x) (p:=false)
      (larger k (J (several m) t) (pack t e f Z) σ) ⟨h.1,l⟩⟩
  obtain ⟨r,q,ψ,v⟩ := chooseOne (R:=atAddressIn ambient m t e f b k σ x) p
  refine ⟨r,q,_,⟨h.1,?_⟩,v⟩
  intro Y u
  obtain ⟨Z,z,W,w⟩ := v Y u
  exact ⟨Z,z,(guidedFacts w).2.2.2⟩

theorem common (h : recorded m t e f b k σ x ρ) :
    ∃ r ∈ addresses b, ∃ φ, recorded m t e f b k σ x φ ∧
      spans (J m t) (atAddress m t e f b k σ x r) φ :=
  commonAt h

end F17.ProperArguments
