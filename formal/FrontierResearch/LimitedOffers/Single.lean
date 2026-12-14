import FrontierResearch.LimitedOffers.Tips

/-! Whichever label a request uses, at least one of the two extensions supplies no new assignment for its hidden type. -/
namespace F17.LimitedOffers
open SwappedModels (front)
open ExactResources (Bag bag single Pred nothing fits fitsOne fitsEmpty trace)
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M)
open ChoiceUnions (Tree World Tip Mark persistent Policy label key keyOK base y d markedOK
  reaches here below last chain later variance fromHere same included arr allT layer handler
  payload test interp need use omitArg useAt atLabel)
open EarlierChoice (box)
variable {s : Ty} {i : Nat}

open EmptyPath (requests)

def quiet (i : Nat) (x : Node) :=
  ∀ L X, (menu i).permits L X → fits L (forest.ty.arg x) →
    ∃ K, (menu 0).permits K X ∧ fits K (forest.ty.arg x)

theorem eitherQuiet (x) : quiet 1 x ∨ quiet 2 x := by
  have h (i : Nat) (a : fits (label i) (forest.ty.arg x) → forest.ty.arg x = 0) :
      quiet i x := by
    rintro L X ⟨p,rfl|⟨j,rfl,b|⟨rfl,_⟩⟩⟩ v
    · exact ⟨_,(menu 0).all _ p,v⟩
    · exact ⟨_,chosen (.inl b),v⟩
    exact ⟨_,(menu 0).all _ p,by rw [a v];exact fitsEmpty _⟩
  by_cases e : fits (label 1) (forest.ty.arg x)
  · right
    apply h
    intro w
    apply Classical.byContradiction
    intro k
    obtain ⟨j,b⟩ := ChoiceUnions.hasItem k
    have u : j = 1 := (fitsMembers _ _).mp e j b
    have r : j = 2 := (fitsMembers _ _).mp w j b
    exact absurd (u.symm.trans r) (by decide)
  exact Or.inl (h 1 (fun v => False.elim (e v)))

def gain (i : Nat) (s : Ty) (x : Node) :=
  test (menu i) s none x ∧ ¬test (menu 0) s none x

def distinguishes (s : Ty) (x : Node) :=
  test (menu 1) s none x ∧ test (menu 2) s none x ∧ ¬test (menu 0) s none x

noncomputable def maps (x : Node) := forest.tm.arg (forest.ty.result x)
def uses (i : Nat) (s : Ty) (x : Node) :=
  ∃ r, member r (maps x) ∧ gain i s (forest.tm.result r)

theorem usable {x} (v : quiet i x) (h : ¬uses i s x) (A j) :
    field (menu 0) (test (menu 0) s) A j x →
    field (menu i) (test (menu i) s) A j x := by
  intro b L X u k w f m l g z
  obtain ⟨K,c,t⟩ := v L X u k
  apply b K X c t w f _ l g (included (thin i X _ _ g) z)
  refine (fitsMembers _ _).mpr ?_
  intro r a n d p
  have y := (fitsMembers _ _).mp m r a n d p
  cases n with
  | none => exact Classical.byContradiction fun e => h ⟨r,a,y,e⟩
  | some t => exact (sameAt i s t _).mp y

theorem cause (o : s.ok 0) {q} (d : gain i (box s) q) :
    ∃ x, member x (requests forest q) ∧ (¬quiet i x ∨ uses i s x) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨w,e⟩ := d
  apply e
  rw [shape _ o,pack] at w ⊢
  intro L A u k j g m
  apply w L A (overlap i _ _ u) k j g
  refine (fitsMembers _ _).mpr ?_
  intro x a
  have y := Classical.byContradiction fun b => n ⟨x,a,Or.inl b⟩
  exact usable y (fun v => n ⟨x,a,Or.inr v⟩) _ _ ((fitsMembers _ _).mp m x a)

theorem event (o : s.ok 0) (h : Stable s) {q} (d : gain i (box s) q) :
    ∃ x, member x (requests forest q) ∧ ¬quiet i x := by
  obtain ⟨x,g,v|⟨r,_,b,f⟩⟩ := cause o d
  · exact ⟨_,g,v⟩
  exact False.elim (f (h i _ (here _) _ b))

theorem different (o : s.ok 0) (h : Stable s) {q} (d : distinguishes (box s) q) :
    ∃ x y, member x (requests forest q) ∧ member y (requests forest q) ∧
      ¬quiet 1 x ∧ ¬quiet 2 y ∧ x ≠ y := by
  obtain ⟨x,a,b⟩ := event (i := 1) o h (q := q) ⟨d.1,d.2.2⟩
  obtain ⟨z,e,f⟩ := event (i := 2) o h (q := q) ⟨d.2.1,d.2.2⟩
  refine ⟨x,z,a,e,b,f,?_⟩
  rintro rfl
  exact (eitherQuiet x).elim b f

theorem needsTwo (o : s.ok 0) (h : Stable s) {q}
    (d : distinguishes (box s) q) :
    ∀ x, requests forest q ≠ single x := by
  intro x b
  obtain ⟨u,v,g,k,_,_,n⟩ := different o h d
  rw [b,PairedTraces.atOne] at g k
  exact n (g.trans k.symm)

end F17.LimitedOffers
