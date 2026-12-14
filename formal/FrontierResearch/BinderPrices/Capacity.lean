import FrontierResearch.BinderPrices.Retain

/-! At the Church type every guarded positive mixed profile
must use the outer binder or a separate H input. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (nextNode ask skip require start Jty)
open AddressPrices (source)
open ChargedTests (freeRates)
open TraceRelabeling (Y endAt Node forest leaf)
open MarkedObservations (member)

def Active (r : Profile w) (t : Ty) (p : w.D) := w.ty.arg p ≠ 0 ∧ matchesAt r t p

theorem different {s p k l x y a b} (r : Active (together w k x y) s p)
    (q : Active (together w l a b) s p) : k = l := by
  classical
  apply Classical.byContradiction
  intro d
  have h := r.2 (focus w k)
  have m := q.2 (focus w k)
  have o := massPositive _ r.1
  have z : (together w k x y).val (focus w k) = (together w l a b).val (focus w k) :=
    Int.eq_of_mul_eq_mul_left (by omega : mass (w.ty.arg p) ≠ 0) (h.symm.trans m)
  simp [together,focus,Ne.symm d,atZeroRate] at z

theorem nonneg (f : A → Int) (h : ∀ x, 0 ≤ f x) (l) : 0 ≤ weight f l := by
  obtain ⟨s,rfl⟩ := listRep l
  induction s with
  | nil => exact Int.le_refl _
  | cons _ _ i =>
    rw [← consB,weightSum,weightOne]
    exact Int.add_nonneg (h _) i

theorem noDomain {x y : w.D} (n : x ≠ y) (k i p) :
    ¬ Active (together w k x y) (.arr (.var 0) (.var (i+1))) p := by
  classical
  rintro ⟨o,r⟩
  have l := r (point w y)
  have b := massPositive _ o
  have u := nonneg (point w y).term
    (fun j => by unfold point;dsimp;split <;> decide) (w.tm.arg (w.ty.result p))
  rw [amount,occurrences,occurrences] at l
  change scale (together w k x y) * ((0 - weight (point w y).term _) -
    weight (fun _ => 0) _) = _ at l
  rw [ChargedTests.labelZero] at l
  simp [scale,together,point,n] at u l
  omega

def layerBody := Ty.arr (RAlg (Y.liftAt 0) a) a
def outer := Ty.arr (.arr (T Y) Y) Y

theorem onlyRoot {x y : w.D} (n : x ≠ y) (k p)
    (h : has (together w k x y) true (T Y) p) :
    Active (together w k x y) layerBody p := by
  simp [T,Y,RAlg,P,Ty.liftAt,a,has] at h
  rcases h with h|⟨_,_,q,_,v,r⟩
  · exact h
  exact False.elim (noDomain n k 0 q ⟨v,r⟩)

noncomputable def pick (w : Web) (defaultLabel : w.L) (s : Site w) : w.L := by
  classical
  exact if h : ∃ k, ∃ x y : w.D, Active (together w k x y) s.1 s.2
    then Classical.choose h else defaultLabel

theorem picked {k x y} {s : Site w}
    (a : Active (together w k x y) s.1 s.2) (u) :
    pick w u s = k := by
  classical
  have h : ∃ k, ∃ x y : w.D, Active (together w k x y) s.1 s.2 := ⟨k,x,y,a⟩
  rw [pick,dif_pos h]
  obtain ⟨_,_,j⟩ := Classical.choose_spec h
  exact different j a

noncomputable def headSites (w : Web) (q : w.D) : List (Site w) := by
  classical
  exact if w.ty.arg q = 0 then [] else [(outer,q)]

noncomputable def inputs (w : Web) (q) :=
  (members (w.tm.arg (w.ty.result q))).flatMap fun h => members (w.tm.arg h)

noncomputable def locations (w : Web) (q) :=
  headSites w q ++ (inputs w q).map (fun z => (layerBody,z))

theorem siteOf {x y : w.D} (n : x ≠ y) (k q)
    (h : has (together w k x y) true Jty q) :
    ∃ s ∈ locations w q, Active (together w k x y) s.1 s.2 := by
  classical
  rw [Jty,has] at h
  rcases h with ⟨_,o,r⟩|r
  · exact ⟨(outer,q),List.mem_append.mpr (.inl (by rw [headSites,if_neg o];simp)),o,r⟩
  rw [has] at r
  rcases r with j|⟨v,l,j⟩
  · exact False.elim j
  rw [has] at j
  rcases j with j|⟨p,d,j⟩
  · exact False.elim j
  exact ⟨(layerBody,p),List.mem_append.mpr (.inr
    (List.mem_map.mpr ⟨p,List.mem_flatMap.mpr ⟨v,l,d⟩,rfl⟩)),onlyRoot n _ _ j⟩

def covers (w : Web) (q : w.D) (k : w.L) :=
  ∃ x y : w.D, x ≠ y ∧ has (together w k x y) true Jty q

theorem lower (u : w.L) (q : w.D) (l : List w.L) (d : l.Nodup)
    (h : ∀ k ∈ l, covers w q k) : l.length ≤ (locations w q).length := by
  have e : l ⊆ (locations w q).map (pick w u) := by
    intro k t
    obtain ⟨x,y,v,z⟩ := h k t
    obtain ⟨s,i,j⟩ := siteOf v k _ z
    exact List.mem_map.mpr ⟨s,i,picked j u⟩
  simpa using d.length_le_of_subset e

end F17.BinderPrices
