import FrontierResearch.SuccessorStep.Site

/-! The two policies agree even on infinite sets if one
exact leaf never reaches a type-variable occurrence. -/
namespace F17.SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}

variable {p : Bool} {x y f v : SetD} {i : Nat} {L : SetL}

def avoids (i : Nat) : Ty → Node → Prop
  | .var _, z => z ≠ leaf i
  | .arr a b, z => (∀ u, member u (forest.tm.arg z) → avoids i a u) ∧
      avoids i b (forest.tm.result z)
  | .all b, z => avoids i b (forest.ty.result z)

def misses (i : Nat) (t : Ty) (f : SetD) := ∀ z, f z → avoids i t z

theorem missLeft (g : misses i (.arr s t) f) (d : sub x (needs f)) : misses i s x := by
  intro u e
  obtain ⟨z,h,r⟩ := d _ e
  exact (g _ h).1 _ r

theorem missRight (g : misses i (.arr s t) f) : misses i t (call f x) := by
  rintro z ⟨k,h,_⟩
  have e := (g _ h).2
  rwa [forest.tm.right] at e

theorem missAll (g : misses i (.all t) f) : misses i t (atType f L) := by
  rintro z ⟨k,h,_⟩
  have e := g _ h
  rwa [avoids,forest.ty.right] at e

theorem unobserved {k} (h : Observe (trial i) k p t f) : ¬ misses i t f := by
  induction h with
  | here k => exact fun g => g _ rfl rfl
  | left e _ ih => exact fun g => ih (missLeft g e)
  | right _ _ ih => exact fun g => ih (missRight g)
  | poly _ ih => exact fun g => ih (missAll g)

theorem covers (a : Reach v p t f) (i) : ¬ misses i t f := by
  induction a with
  | stop h => exact fun g => unobserved (h.trials i) (missAll g)
  | left e _ ih => exact fun g => ih (missLeft g e)
  | right _ _ ih => exact fun g => ih (missRight g)
  | poly _ ih => exact fun g => ih (missAll g)

theorem unchanged (d : misses i t f) (σ v) :
    (interp baseline t σ).holds f ↔ (interp (filtered v) t σ).holds f := by
  constructor
  · intro a
    apply Classical.byContradiction;intro h
    exact covers (locate (p:=true) (σ:=σ) (v:=v) (t:=t) (f:=f) ⟨a,h⟩) i d
  intro a
  apply Classical.byContradiction;intro h
  exact covers (locate (p:=false) (σ:=σ) (v:=v) (t:=t) (f:=f) ⟨a,h⟩) i d

def finite (x : SetD) := ∃ l : List Node, ∀ z, x z → z ∈ l

theorem listMax (l : List Node) (P : Node → Nat → Prop)
    (h : ∀ z, ∃ b, ∀ i, b ≤ i → P z i) :
    ∃ b, ∀ i, b ≤ i → ∀ z ∈ l, P z i := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨u,e⟩ := h a
    obtain ⟨w,g⟩ := ih
    refine ⟨max u w,fun i a z d => ?_⟩
    rcases List.mem_cons.mp d with rfl|s
    · exact e i (by omega)
    exact g i (by omega) z s

theorem eventually (t : Ty) (z : Node) : ∃ b, ∀ i, b ≤ i → avoids i t z := by
  induction t generalizing z with
  | var k =>
    refine ⟨z.1+1,fun i h e => ?_⟩
    have a : z.1 = i := congrArg Prod.fst e
    omega
  | arr a t ih jh =>
    obtain ⟨l,k⟩ := listRep (forest.tm.arg z)
    obtain ⟨u,e⟩ := listMax l (fun z i => avoids i a z) ih
    obtain ⟨w,g⟩ := jh (forest.tm.result z)
    refine ⟨max u w,fun i h => ⟨?_,g i (by omega)⟩⟩
    rw [← fitsMembers,← k,fitsAt]
    exact e i (by omega)
  | all t ih => exact ih _

theorem missing (t) (h : finite f) : ∃ i, misses i t f := by
  obtain ⟨l,g⟩ := h
  obtain ⟨b,u⟩ := listMax l (fun z i => avoids i t z) (eventually t)
  exact ⟨b,fun z a => u _ (Nat.le_refl _) _ (g z a)⟩

theorem finiteSame (h : finite f) (t σ v) :
    (interp baseline t σ).holds f ↔ (interp (filtered v) t σ).holds f :=
  unchanged (missing t h).choose_spec σ v

theorem allParts {e r} (a : Embeds 0 (T t) t e r) (h : sub f (encoded e r)) (q : finite f) :
    (J (filtered (encoded e r)) t).holds f :=
  (finiteSame q t base _).mp ((J baseline t).smaller h (ordinary a))

end F17.SuccessorStep
