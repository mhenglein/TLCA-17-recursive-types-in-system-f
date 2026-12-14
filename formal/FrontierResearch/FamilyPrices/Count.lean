import FrontierResearch.FamilyPrices.Stacks

/-! Explicit cutoffs at every proposed carrier. One output has a single invocation with more shared tokens than an arbitrary bound. -/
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

open MarkedObservations (Heads iterate)
open FiniteSpecialisation.Relative (T)
variable {H K : Heads} {t : Ty} {e d : Tm} {f : H.w.D → H.w.D} {g : K.w.D → K.w.D}

theorem tooMany {V W : Web} {k n} {a : V.D} {b : Fin (n+1) → W.D}
    (φ : Fin (n+1) → W.D → Bool)
    (pr : ∀ i r, read (paint V W (φ i)) t (init V W) (b i) a r ↔ r = (i.val : Int))
    (size : (book V k t).length ≤ n) : ∃ i, ¬bounded W k t (b i) := by
  apply Classical.byContradiction
  intro no
  have hit (i : Fin (n+1)) :
      ∃ j : Fin (book V k t).length, ∀ r, (book V k t).get j (blank V k) a r ↔ r = (i.val : Int) := by
    have h : bounded W k t (b i) := Classical.byContradiction fun u => no ⟨i,u⟩
    obtain ⟨z,v,y⟩ := finite V W k t (φ i) (b i) h
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp v
    exact ⟨j,by rw [y]; exact pr i⟩
  obtain ⟨j,y⟩ := Classical.skolem.mp hit
  have inj : Function.Injective j := by
    intro i l e
    have z := (y i i.val).mpr rfl
    rw [e,y] at z
    exact Fin.ext (by omega)
  have nodup : ((List.finRange (n+1)).map j).Nodup :=
    (List.nodup_finRange _).map j (fun _ _ ne eq => ne (inj eq))
  have u := nodup.length_le_of_subset
    (show (List.finRange (n+1)).map j ⊆ List.finRange (book V k t).length from
      fun _ _ => List.mem_finRange _)
  simp only [List.length_map,List.length_finRange] at u
  omega

theorem grows (h : Embeds 0 (T t) t e d) (a : ∀ p, trace H.w e d p (f p)) (k n : Nat)
    (size : (book H.w k t).length ≤ n) :
    ¬bounded H.w k t (iterate H t f n) := by
  have pr (i : Fin (n+1)) (r) := tally h (H := H) (K := H) a a i.val n (init H.w H.w) r
  obtain ⟨_,u⟩ := tooMany (V := H.w) (W := H.w) (a := iterate H t f n)
    (b := fun _ => iterate H t f n) (fun i => mark H (2*i.val))
    (fun i r => by rw [pr,Nat.min_eq_left (show i.val ≤ n by omega)]) size
  exact u

inductive Large (W : Web) (k : Nat) : Ty → W.D → Prop where
  | found {b t} : W.ty.arg b = 0 → (∀ f : Fin k → W.D, ∃ x, shared W t (W.ty.result b) x ∧
      ∀ i, f i ≠ x) → Large W k (.all t) b
  | arg {b z u t} : member z (W.tm.arg b) → Large W k u z → Large W k (.arr u t) b
  | ret {b u t} : Large W k t (W.tm.result b) → Large W k (.arr u t) b
  | body {t b} : Large W k t (W.ty.result b) → Large W k (.all t) b

theorem locate {k} {b : W.D} (h : ¬ bounded W k t b) : Large W k t b := by
  induction t generalizing b with
  | var i => exact False.elim (h trivial)
  | arr u t x y =>
    by_cases a : bounded W k t (W.tm.result b)
    · obtain ⟨z,j⟩ := Classical.not_forall.mp (fun v => h ⟨v,a⟩)
      exact .arg (Classical.byContradiction fun n => j (fun v => False.elim (n v)))
        (x (fun v => j (fun _ => v)))
    exact .ret (y a)
  | all t y =>
    by_cases a : bounded W k t (W.ty.result b)
    · have z : W.ty.arg b = 0 :=
        Classical.byContradiction fun n => h ⟨fun v => False.elim (n v),a⟩
      refine .found z ?_
      intro f
      apply Classical.byContradiction
      intro no
      apply h
      refine ⟨fun _ => ⟨f,?_⟩,a⟩
      exact fun x v => Classical.byContradiction fun q => no ⟨x,v,fun i e => q ⟨i,e⟩⟩
    exact .body (y a)

end F17.FamilyPrices
