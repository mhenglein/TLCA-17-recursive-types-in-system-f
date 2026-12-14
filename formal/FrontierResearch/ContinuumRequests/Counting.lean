import FrontierResearch.ContinuumRequests.Menu

/-! Code finite lists of main graphs with their type and binder
depth. No enumeration of assignments, rows or predicates is made. -/
namespace F17.ContinuumRequests
open Pure.Model
open Diagonal (code key hit)
open Tags (bot cb cp)

def pack (t : Ty) (n : Nat) (x y : Index) : Index :=
  ⟨ExactStep.record (code t) (code (.var n)) x.val y.val,
    Halving.packClosed (Halving.packClosed (cp _) (cp _)) (Halving.packClosed x.2 y.2)⟩

theorem unpack {t u n m x y a b} (v : pack t n x y = pack u m a b) :
    t = u ∧ n = m ∧ x = a ∧ y = b := by
  obtain ⟨e,f,g,h⟩ := ExactStep.fields (congrArg Subtype.val v)
  have same {i j} (p : code i = code j) : i = j :=
    (hit _ _).mp (p.symm ▸ (show code j (key j) from Ent.refl))
  exact ⟨same e,Ty.var.inj (same f),Subtype.ext g,Subtype.ext h⟩

def nil : Index := ⟨bot,cb⟩
abbrev Entry := Ty × Nat × Index

def label : List Entry → Index
  | [] => nil
  | (a,d,x)::l => pack a d x (label l)

theorem distinct {l m} (h : label l = label m) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons p _ =>
      rcases p with ⟨t,n,x⟩
      exact False.elim (ExactStep.present _ _ _ _ (congrArg Subtype.val h.symm))
  | cons p l ih =>
    rcases p with ⟨t,n,x⟩
    cases m with
    | nil => exact False.elim (ExactStep.present _ _ _ _ (congrArg Subtype.val h))
    | cons p m =>
      rcases p with ⟨u,k,y⟩
      obtain ⟨rfl,rfl,rfl,e⟩ := unpack h
      rw [ih e]

abbrev Family := Palette → Prop
def sparse (a : Family) := ∃ f : Index → Family,
  (∀ i s t, f i s → f i t → s = t) ∧ ∀ s, a s → ∃ i, f i s

theorem atMostOne {a : Family} (u : ∀ s t, a s → a t → s = t) : sparse a :=
  ⟨fun _ => a,fun _ => u,fun _ h => ⟨nil,h⟩⟩

theorem enumerate (f : List Entry → Palette) : sparse (fun s => ∃ l, f l = s) := by
  refine ⟨fun i s => ∃ l, label l = i ∧ f l = s,?_,?_⟩
  · rintro i s t ⟨l,rfl,rfl⟩ ⟨m,h,rfl⟩
    rw [distinct h]
  · rintro _ ⟨l,rfl⟩
    exact ⟨_,l,rfl,rfl⟩

theorem union {a b} (ha : sparse a) (hb : sparse b) : sparse (fun s => a s ∨ b s) := by
  obtain ⟨f,u,p⟩ := ha
  obtain ⟨g,v,q⟩ := hb
  refine ⟨fun i s => (∃ j, pack I 0 j nil = i ∧ f j s) ∨
    (∃ j, pack I 1 j nil = i ∧ g j s),?_,?_⟩
  · rintro _ s t (⟨j,rfl,h⟩|⟨j,rfl,h⟩) (⟨k,e,l⟩|⟨k,e,l⟩)
    · exact u j _ _ h ((unpack e).2.2.1 ▸ l)
    · have := (unpack e).2.1; omega
    · have := (unpack e).2.1; omega
    · exact v j _ _ h ((unpack e).2.2.1 ▸ l)
  · rintro s (h|h)
    · obtain ⟨j,r⟩ := p s h
      exact ⟨_,Or.inl ⟨j,rfl,r⟩⟩
    · obtain ⟨j,r⟩ := q s h
      exact ⟨_,Or.inr ⟨j,rfl,r⟩⟩

theorem outside {a} (h : sparse a) : ∃ s, ¬ a s := by
  obtain ⟨f,u,p⟩ := h
  let s : Palette := fun i => ¬ ∃ t, f i t ∧ t i
  refine ⟨s,fun k => ?_⟩
  obtain ⟨i,q⟩ := p s k
  have n : ¬ s i := fun v => v ⟨s,q,v⟩
  exact n (fun ⟨t,r,v⟩ => n (u i t s r q ▸ v))

end F17.ContinuumRequests
