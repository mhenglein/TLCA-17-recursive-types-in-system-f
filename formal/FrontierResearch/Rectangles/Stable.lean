import FrontierResearch.Rectangles.Spine

/-! The receiving binder can ask for every small test at every tag.
Consequently fixed types with these binders have the same meaning
for every choice of extra entries in the finite list. -/
namespace F17.Rectangles
open Pure.Model Square Fibre Instances

def stable (m : Nat) : Ty → Prop
  | .var _ => True
  | .arr a b => stable m a ∧ stable m b
  | .all b => receiver m b ∧ stable m b

variable {m : Nat} {l k : List Can}

theorem smallTest (ok : TableOK l) {i} (h : three i)
    {q} (a : q = total ∨ Extra m least q) : allow m l i q := by
  rcases a with rfl|e
  · exact ⟨h,.inl ok.top⟩
  · exact ⟨h,.inr e⟩

theorem compare (u : TableOK l) (v : TableOK k) {t} (h : stable m t) (ρ x) :
    holds (allow m l) t ρ x ↔ holds (allow m k) t ρ x := by
  induction t generalizing ρ x with
  | var => rfl
  | arr a b ha hb => simp only [holds,ha h.1,hb h.2]
  | all b ih =>
    constructor
    · intro f i c w
      apply atReceiver h.1 (entry v w)
      exact fun q a => (ih h.2 _ _).mp (f i q (smallTest u w.1 a))
    · intro f i c w
      apply atReceiver h.1 (entry u w)
      exact fun q a => (ih h.2 _ _).mpr (f i q (smallTest v w.1 a))

def entries (m : Nat) (us : List Ty) :=
  first ++ us.map (fun t => interp (allow m first) t Instances.start)

theorem entriesOK (m us) : TableOK (entries m us) := by
  refine ⟨List.mem_append_left _ firstOK.low,List.mem_append_left _ firstOK.top,?_⟩
  intro c a
  rcases List.mem_append.mp a with p|p
  · exact firstOK.all _ p
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp p
    exact complete firstOK t (fun _ => readyLeast)

theorem fixedEntry {us t} (a : t ∈ us) (h : stable m t) :
    interp (allow m (entries m us)) t Instances.start ∈ entries m us := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨t,a,?_⟩
  unfold interp; congr 1
  funext x
  exact propext (compare firstOK (entriesOK _ _) h Instances.start x)

end F17.Rectangles
