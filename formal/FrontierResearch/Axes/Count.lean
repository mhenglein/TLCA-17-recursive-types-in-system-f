import FrontierResearch.Axes.Probe

/-! Count universal positions by transporting the associated primes. -/
namespace F17.Axes
open Pure.Model
open Tags (count token)

def slots : Ty → List Nat
  | .var _ => []
  | .arr _ b => (slots b).map Nat.succ
  | .all b => 0 :: (slots b).map Nat.succ

theorem length (t) : (slots t).length = count t := by
  induction t <;> simp_all [slots,count]

theorem index (t i) : i ∈ slots t ↔ binder t i := by
  induction t generalizing i with
  | var _ => simp [slots,binder]
  | arr _ _ _ ih | all _ ih =>
    cases i <;> simp [slots,binder,ih]

theorem nodupMap {l : List Nat} (h : l.Nodup) {f : Nat → Nat}
    (a : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons n l ih =>
    obtain ⟨x,y⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih y (fun i s j t => a i (.tail _ s) j (.tail _ t))⟩
    intro p
    obtain ⟨j,m,r⟩ := List.mem_map.mp p
    exact x (a j (.tail _ m) n (.head _) r ▸ m)

theorem noDup (t) : (slots t).Nodup := by
  induction t with
  | var _ => exact .nil
  | arr _ _ _ ih => exact nodupMap ih (fun _ _ _ _ => Nat.succ.inj)
  | all _ ih =>
    exact List.nodup_cons.mpr ⟨by simp,nodupMap ih (fun _ _ _ _ => Nat.succ.inj)⟩

theorem distinct {i j} (h : E i = E j) : i = j :=
  (has _ _).mp (show E i (token j) from h.symm ▸ (has j j).mpr rfl)

def Carries (a b) (f : D → D) := ∀ x, Closed x → Pass a x → Pass b (f x)
def Moves (a : Ty) (f : D → D) := ∀ i, binder a i → ∃ j, f (E i) = E j

/-- Only the action on E values at binder positions is required.
An inverse on all values supplies this action, a left inverse need not. -/
theorem positions {a b f} {g : D → D} (c : Carries a b f) (left : ∀ {x}, Closed x → g (f x) = x)
    (move : Moves a f) : count a ≤ count b := by
  have all (i) : ∃ j, i ∈ slots a → f (E i) = E j := by
    by_cases w : i ∈ slots a
    · obtain ⟨j,r⟩ := move i ((index _ _).mp w)
      exact ⟨j,fun _ => r⟩
    · exact ⟨0,fun h => False.elim (w h)⟩
  let m (i) := Classical.choose (all i)
  have r (i) : i ∈ slots a → f (E i) = E (m i) := Classical.choose_spec (all i)
  have d : ((slots a).map m).Nodup := nodupMap (noDup a) (by
    intro i u j v e
    apply distinct
    rw [← left (primeE i).closed,← left (primeE j).closed,r i u,r j v,e])
  have s : (slots a).map m ⊆ slots b := by
    intro k t
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp t
    apply (index _ _).mpr
    apply (detects _ _).mp
    rw [← r i h]
    exact c _ (primeE i).closed ((detects _ _).mpr ((index _ _).mp h))
  simpa only [List.length_map,length] using d.length_le_of_subset s

theorem le {a b f g} (e : Iso f g) (c : Carries a b f) : count a ≤ count b := by
  apply positions c e.left
  intro i _
  obtain ⟨j,_,v⟩ := e.paired i
  exact ⟨j,v⟩

theorem same {a b f g} (e : Iso f g) (c : Carries a b f) (d : Carries b a g) :
    count a = count b := Nat.le_antisymm (le e c) (le e.symm d)

end F17.Axes
