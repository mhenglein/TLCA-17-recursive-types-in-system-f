import FrontierResearch.LocalCharges.Clean

/-! The relabeling does not touch the source if the new
name is absent, even in raw slots beneath a variable. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
variable {s t b : Ty} {e d : Tm} {p : Bool} {u v x y z : Node} {r : List Bool}
  {w : Bag Nat} {k : Bag Node}


open TraceRelabeling (Ranked ty tm size rebuild build flat flatRespects flatOne flatAdd)
open MarkerChanges (fold unfoldAt hit mass massSum massOne countL countT)

theorem unchanged {A : Type} (l : Bag A) {f : A → Nat} {g : A → Bag A}
    (h : mass f l = 0) (k : ∀ q, member q l → f q = 0 → g q = single q) :
    flat g l = l := by
  obtain ⟨m,rfl⟩ := listRep l
  have v : ∀ q ∈ m, f q = 0 → g q = single q := fun q b => k q ⟨_,rfl,b⟩
  clear k
  induction m with
  | nil => rfl
  | cons q m i =>
    rw [← consB,massSum,massOne] at h
    rw [← consB,flatAdd,flatOne,v _ List.mem_cons_self (by omega),
      i (by omega) (fun q b => v q (List.mem_cons_of_mem _ b))]

theorem fixedIndex {A : Type} {sz : A → Nat} (r : Ranked A sz)
    (f : A → Nat → Nat) (g : A → Nat → Bag A)
    (a : ∀ q n, f q n = 0 → g q (sz q) = single q)
    (b : ∀ q n, f q n = 0 → n = 0 ∨ ∀ i, g q i = single q)
    (n) (k : fold r f n = 0) : rebuild r g n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases r.smaller n with ⟨h,l⟩|⟨_,h⟩
    · rw [unfoldAt] at k
      rw [build,ih _ h (by omega)]
      have e : flat (fun q => g q (rebuild r g (sz q))) (r.s.arg n) = r.s.arg n := by
        apply unchanged _ (f:=fun q => f q (fold r f (sz q))) (by omega)
        intro q c d
        rcases b _ _ d with o|o
        · rw [ih _ (l _ c) o];exact a _ _ d
        exact o _
      rw [e,r.s.eta]
    rw [rebuild,dif_neg (by omega)]

theorem fixedName (n) (g : countL 3 n = 0) : TraceRelabeling.names recolor n = n := by
  apply fixedIndex ty (fun q _ => hit 3 q) (fun q _ => recolor q) _ _ _ g
  · intro q _ h
    have : q ≠ 3 := by rintro rfl;contradiction
    simp only [recolor,if_neg this]
  intro q _ h
  have : q ≠ 3 := by rintro rfl;contradiction
  exact .inr (fun _ => by simp only [recolor,if_neg this])

theorem original (h : count 3 x = 0) : wash.term x = x := by
  rw [count] at h
  refine Prod.ext rfl (Prod.ext (fixedName _ (by omega)) ?_)
  apply fixedIndex tm (fun q i => countL 3 q.2.1 + i) (TraceRelabeling.children id recolor)
    _ _ _ (show countT 3 x.2.2 = 0 by omega)
  · intro q n a
    rw [TraceRelabeling.children,fixedName _ (by omega)];rfl
  intro q n a;exact .inl (by omega)

theorem fresh (h : count 3 x = 0) (q : trace forest e d x v) :
    trace forest e d x (wash.term v) := by
  have a := TraceRelabeling.maps wash q
  rwa [original h] at a

end F17.LocalCharges
