import FrontierResearch.TraceSubsets.Deletion

/-! A single omitted candidate contains every proper subset
of the selected family, so the new observation is exact. -/
namespace F17.TraceSubsets
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
variable {q r : SeqD} {i n : Nat} {m : Test → Prop} {e d : Tm} {f : Node → Node}

variable {σ : Assign} {x : SetD} {C : Test}

def lost (q : SeqD) (t : Ty) (x : SetD) (σ : Assign) (C : Test) :=
  (∀ X, allowedX q X → (interp (narrow q) t (front X σ)).holds x) ∧
  ¬ (interp (narrow q) t (front C σ)).holds x

theorem excluded (h : lost q t x σ C) : ¬ allowedX q C := fun g => h.2 (h.1 C g)

theorem smallerPassed (h : lost q t x σ C) (i) : C.holds (remove q i) :=
  Classical.byContradiction fun g => excluded h (.inr (.inr ⟨i,g⟩))

theorem extraAt (h : lost q t x σ C) {y} (a : allowedX q (enlarge C y)) :
    ∃ z, Observe z 0 true t x ∧ sub z y ∧ ¬ C.holds z := by
  have e : extendsAt (front (enlarge C y) σ) (front C σ) 0 := by
    refine ⟨?_,fun _ k => .inl k⟩
    rintro (_|i) k
    · contradiction
    rfl
  obtain ⟨z,u,b,k⟩ := observe (p:=true) (m:=narrow q) (t:=t) (f:=x) e ⟨h.1 _ a,h.2⟩
  exact ⟨z,u,Or.resolve_left b k,k⟩

theorem exactly (h : lost q t x σ C) : Observe (family q) 0 true t x := by
  obtain ⟨z,u,b,k⟩ := extraAt h (y:=family q) (.inl (.inr fun _ e => e))
  have a : z = family q := by
    funext p;apply propext
    refine ⟨b p,?_⟩
    rintro ⟨i,rfl⟩
    apply Classical.byContradiction
    intro g
    apply k
    apply C.smaller _ (smallerPassed h i)
    intro y e
    obtain ⟨j,rfl⟩ := b y e
    exact ⟨j,fun v => g (v ▸ e),rfl⟩
  rwa [← a]

theorem outsider (h : lost q t x σ C) {v} (g : ¬ family q v) :
    Observe (one v) 0 true t x := by
  obtain ⟨y,u,d,b⟩ := extraAt h (y:=one v) (.inr (.inl ⟨v,g,.inr fun _ e => e⟩))
  have a : y v := by
    apply Classical.byContradiction;intro n
    apply b
    apply C.smaller _ C.empty
    intro z k
    exact n ((show z = v from d z k) ▸ k)
  have e : y = one v := by
    funext z;apply propext
    exact ⟨d z,fun w => (show z = v from w).symm ▸ a⟩
  rwa [← e]

def proper (q : SeqD) (x : SetD) := sub x (family q) ∧ ¬ sub (family q) x

theorem unique (g : ¬ allowedX q C) (x) : C.holds x ↔ proper q x := by
  constructor
  · intro e
    refine ⟨fun z b => Classical.byContradiction (fun d =>
      g (.inr (.inl ⟨z,d,C.smaller ?_ e⟩))),fun h => g (.inl (C.smaller h e))⟩
    intro y u;exact (show y = z from u).symm ▸ b
  intro h
  obtain ⟨y,u⟩ := Classical.not_forall.mp h.2
  obtain ⟨⟨i,rfl⟩,n⟩ := Classical.not_imp.mp u
  have b : C.holds (remove q i) :=
    Classical.byContradiction fun v => g (.inr (.inr ⟨i,v⟩))
  apply C.smaller _ b
  intro z k
  obtain ⟨j,rfl⟩ := h.1 _ k
  exact ⟨j,fun l => n (l ▸ k),rfl⟩

def avoid (C : Test) (z : SetD) (a : ∃ p, z p) : Test where
  holds x := C.holds x ∧ ¬ sub z x
  empty := ⟨C.empty,fun g => by obtain ⟨p,b⟩ := a;exact g p b⟩
  smaller e h := ⟨C.smaller e h.1,fun b => h.2 (fun p k => e _ (b p k))⟩

theorem negative (h : lost q t x σ C) (i) :
    ∃ z, Observe z 0 false t x ∧ sub (remove q i) z ∧ C.holds z := by
  let B := avoid C (remove q i) ⟨_,i+1,Nat.succ_ne_self _,rfl⟩
  have a : allowedX q B := .inr (.inr ⟨i,fun u => u.2 (fun _ k => k)⟩)
  have e : extendsAt (front C σ) (front B σ) 0 := by
    refine ⟨?_,fun _ k => k.1⟩
    rintro (_|j) k
    · contradiction
    rfl
  obtain ⟨z,u,b,k⟩ := observe (p:=false) (m:=narrow q) (t:=t) (f:=x) e ⟨h.1 _ a,h.2⟩
  exact ⟨z,u,Classical.byContradiction fun n => k ⟨b,n⟩,b⟩

theorem omittedAt (h : lost q t x σ C) (i) :
    ∃ z, Observe z 0 false t x ∧ C.holds z ∧ ∀ j, z (q j) ↔ j ≠ i := by
  obtain ⟨z,u,b,k⟩ := negative h i
  refine ⟨z,u,k,fun j => ⟨?_,fun g => b _ ⟨j,g,rfl⟩⟩⟩
  intro a u
  subst j
  apply excluded h
  left
  apply C.smaller _ k
  rintro _ ⟨j,rfl⟩
  by_cases d : j = i
  · exact d.symm ▸ a
  exact b _ ⟨j,d,rfl⟩

theorem deletions (h : lost q t x σ C) (i) :
    Observe (remove q i) 0 false t x := by
  obtain ⟨z,u,c,g⟩ := omittedAt h i
  have e : z = remove q i := by
    funext p;apply propext
    constructor
    · intro b
      obtain ⟨j,rfl⟩ := ((unique (excluded h) _).mp c).1 _ b
      exact ⟨j,(g j).mp b,rfl⟩
    rintro ⟨j,b,rfl⟩;exact (g j).mpr b
  rwa [← e]

end F17.TraceSubsets
