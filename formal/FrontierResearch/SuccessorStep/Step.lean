import FrontierResearch.SuccessorStep.Input

/-! A legal step under the restricted menu. Its answer cannot
be closed both under zero and under successor. -/
namespace F17.SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}

def answer : Test where
  holds o := ¬ ∀ i, o (leaf i)
  empty h := h 0
  smaller e h p := h (fun i => e _ (p i))

theorem codeEq (w : Slot A B) {k l x y} (e : w.code k x = w.code l y) :
    k = l ∧ x = y := by
  have u := congrArg w.arg e
  have v := congrArg w.result e
  rw [w.left,w.left] at u
  rw [w.right,w.right] at v
  exact ⟨u,v⟩

noncomputable def emit (l k : Bag Node) (z : Node) : Node :=
  forest.ty.code (single 1) (forest.tm.code l (forest.tm.code k (forest.tm.code 0 z)))

noncomputable def step (v : SetD) : SetD := fun q =>
  q = emit 0 0 (leaf 0) ∨ ∃ i l k,
    q = emit (single (forest.tm.code l (leaf i))) (single (forest.tm.code k (leaf i)))
      (leaf (i+1)) ∧ fits (trial i) l ∧ fits v k

noncomputable def out (g : SetD) L j u p :=
  call (call (call (atType g L) j) u) p

theorem output {v L j u p z} :
    out (step v) L j u p z ↔
      L 1 ∧ (z = leaf 0 ∨ ∃ i, z = leaf (i+1) ∧ call j (trial i) (leaf i) ∧ call u v (leaf i)) := by
  constructor
  · rintro ⟨b,⟨c,⟨d,⟨e,h,le⟩,jd⟩,uc⟩,_⟩
    rcases h with h|⟨i,l,k,h,r,s⟩
    · obtain ⟨rfl,h1⟩ := codeEq forest.ty h
      exact ⟨(fitsOne _ _).mp le,.inl (codeEq forest.tm (codeEq forest.tm
        (codeEq forest.tm h1).2).2).2⟩
    obtain ⟨rfl,h1⟩ := codeEq forest.ty h
    obtain ⟨rfl,h2⟩ := codeEq forest.tm h1
    obtain ⟨rfl,h3⟩ := codeEq forest.tm h2
    exact ⟨(fitsOne _ _).mp le,.inr ⟨i,(codeEq forest.tm h3).2,
      ⟨l,(fitsOne _ _).mp jd,r⟩,⟨k,(fitsOne _ _).mp uc,s⟩⟩⟩
  rintro ⟨e,rfl|⟨i,rfl,⟨l,jl,r⟩,⟨k,uk,s⟩⟩⟩
  · exact ⟨0,⟨0,⟨0,⟨single 1,.inl rfl,(fitsOne _ _).mpr e⟩,fitsEmpty _⟩,
      fitsEmpty _⟩,fitsEmpty _⟩
  exact ⟨0,⟨_,⟨_,⟨single 1,.inr ⟨i,l,k,rfl,r,s⟩,(fitsOne _ _).mpr e⟩,
    (fitsOne _ _).mpr jl⟩,(fitsOne _ _).mpr uk⟩,fitsEmpty _⟩

theorem nextOutput {v L j u p i} (h : out (step v) L j u p (leaf (i+1))) :
    call j (trial i) (leaf i) ∧ call u v (leaf i) := by
  rcases (output.mp h).2 with e|⟨i',e,r⟩
  · cases e
  cases e
  exact r

theorem legal (v t) :
    (handler (filtered v) (J (filtered v) t) answer).holds (step v) := by
  intro L X q j hj u hu p _ all
  rcases mark q (output.mp (all 0)).1 with e|⟨i,f⟩
  · exact hu v e (fun i => (nextOutput (all (i+1))).2)
  exact noLeaf _ t (hj _ f) i (nextOutput (all (i+1))).1

theorem impossible {v d} (h : call d v = input d) :
    ¬ answer.holds (call (atType (input d) (nothing _)) (step v)) := by
  intro c
  apply c
  intro i
  induction i with
  | zero =>
    rw [inputAt]
    exact output.mpr ⟨rfl,.inl rfl⟩
  | succ i ih =>
    rw [inputAt]
    apply output.mpr
    refine ⟨rfl,.inr ⟨i,rfl,?_,?_⟩⟩
    · rw [idAt];rfl
    rw [backAt,h];exact ih

theorem fails {e r} (h : Embeds 0 (T t) t e r) :
    ¬ (J (filtered (encoded e r)) t).holds (encoded e r) := by
  let v := encoded e r
  intro b
  have d := program h.decode (filtered v)
  rw [layerJ] at d
  have k : call (closed r) v = input (closed r) := inverse h _
  have y := d v b
  rw [k] at y
  exact impossible k (y _ _ ((filtered v).all answer) _ (legal v t))

end F17.SuccessorStep
