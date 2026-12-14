import FrontierResearch.FamilyPrices.Exceptions

/-! Extract one path in the finite type that carries arbitrarily many shared tokens across a sequence. The invocation and the output may change. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

variable {t : Ty} {k : Nat} {b : W.D}

theorem bothWays : Large W k t b ↔ ¬bounded W k t b := by
  refine ⟨?_,locate⟩
  intro l
  induction l with
  | found h m =>
    intro u
    obtain ⟨f,j⟩ := u.1 h
    obtain ⟨x,v,no⟩ := m f
    obtain ⟨i,e⟩ := j x v
    exact no i e
  | arg e _ ih => exact fun h => ih (h.1 _ e)
  | ret _ ih => exact fun h => ih h.2
  | body _ ih => exact fun h => ih h.2

def sites : Ty → List (List Bool)
  | .var _ => []
  | .arr s t => (sites s).map (false :: ·) ++ (sites t).map (true :: ·)
  | .all t => [] :: (sites t).map (true :: ·)

def atPath (W : Web) (k : Nat) : Ty → W.D → List Bool → Prop
  | .var _, _, _ => False
  | .arr _ _, _, [] => False
  | .arr s _, b, false :: i => ∃ z, member z (W.tm.arg b) ∧ atPath W k s z i
  | .arr _ t, b, true :: i => atPath W k t (W.tm.result b) i
  | .all t, b, [] => W.ty.arg b = 0 ∧ ¬ small W k t (W.ty.result b)
  | .all _, _, false :: _ => False
  | .all t, b, true :: i => atPath W k t (W.ty.result b) i

theorem existsPath (l : Large W k t b) : ∃ i ∈ sites t, atPath W k t b i := by
  induction l with
  | found h m =>
    refine ⟨[],List.mem_cons_self,h,?_⟩
    rintro ⟨f,e⟩
    obtain ⟨x,v,z⟩ := m f
    obtain ⟨j,u⟩ := e x v
    exact z _ u
  | arg e _ ih =>
    obtain ⟨i,z,y⟩ := ih
    exact ⟨false::i,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,z,rfl⟩)),_,e,y⟩
  | ret _ ih =>
    obtain ⟨i,z,y⟩ := ih
    exact ⟨true::i,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,z,rfl⟩)),y⟩
  | body _ ih =>
    obtain ⟨i,z,y⟩ := ih
    exact ⟨true::i,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,z,rfl⟩),y⟩

theorem weakenPath {n i} (o : k ≤ n) (h : atPath W n t b i) : atPath W k t b i := by
  induction t generalizing b i with
  | var j => exact False.elim h
  | arr s t f g =>
    rcases i with _|⟨_|_,i⟩
    · exact False.elim h
    · obtain ⟨z,v,e⟩ := h
      exact ⟨z,v,f e⟩
    exact g h
  | all t f =>
    rcases i with _|⟨_|_,i⟩
    · refine ⟨h.1,?_⟩
      rintro ⟨g,e⟩
      apply h.2
      refine ⟨fun j => if v : j.val < k then g ⟨j.val,v⟩ else b,?_⟩
      intro x u
      obtain ⟨j,z⟩ := e x u
      exact ⟨⟨j.val,by omega⟩,by simpa [j.isLt] using z⟩
    · exact False.elim h
    exact f h

theorem commonPath {A : Type} (l : List A) (F : A → Nat → Prop)
    (a : ∀ i n k, k ≤ n → F i n → F i k)
    (u : ∀ k, ∃ i ∈ l, F i k) : ∃ i ∈ l, ∀ k, F i k := by
  induction l with
  | nil => simpa using u 0
  | cons i l ih =>
    by_cases e : ∀ k, F i k
    · exact ⟨i,List.mem_cons_self,e⟩
    obtain ⟨n,j⟩ := Classical.not_forall.mp e
    have v (k) : ∃ z ∈ l, F z k := by
      obtain ⟨z,y,r⟩ := u (n+k)
      rcases List.mem_cons.mp y with rfl|g
      · exact False.elim (j (a _ _ n (by omega) r))
      exact ⟨z,g,a _ _ k (by omega) r⟩
    obtain ⟨z,y,r⟩ := ih v
    exact ⟨z,List.mem_cons_of_mem _ y,r⟩

theorem position {e d} (h : Covered t e d) {w : Nat → Web} {p : ∀ i, (w i).D}
    (v : ∀ i, Level (w i) e d false i (p i)) :
    ∃ i ∈ sites t, ∀ k, ∃ n, k ≤ n ∧ atPath (w n) k t (p n) i := by
  apply commonPath
  · rintro i n k c ⟨m,z,y⟩
    exact ⟨m,Nat.le_trans c z,weakenPath c y⟩
  intro k
  obtain ⟨n,y⟩ := eventually h k
  obtain ⟨i,z,u⟩ := existsPath (y (n+k) (by omega) _ _ (v (n+k)))
  exact ⟨i,z,n+k,by omega,u⟩

end F17.FamilyPrices
