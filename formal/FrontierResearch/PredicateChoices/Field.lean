import FrontierResearch.PredicateChoices.Diagonal

namespace F17.PredicateChoices.Field
open Pure.Model Diagonal
open Tags (ap absD bot cb cp closedAbs closedAp constFin finAp eval extendAt)
open Tags.Boundary (finId)
open Joins (identity ci)
open FiniteSpecialisation (a)
open CarrierAmplification (copyAt)

def compare (d : Nat) (x y : D) := record 0 x (code (tag d 0)) identity (payloadAt 0 y)

theorem compareGood (d) {x y} (u : Closed x) (v : Closed y) : Closed (compare d x y) :=
  good _ u (cp _) (Halving.packClosed ci (payloadGood _ v))

theorem compareFin (d) {x y} (u : Tags.Fin x) (v : Tags.Fin y) :
    Tags.Fin (fun w => compare d (x w) (y w)) :=
  recordFin 0 u (constFin _) (constFin _) (payloadFin 0 v)

theorem compareAt (d r A) {x y} (u : Closed x) :
    (U d r A).holds (compare d x y) ↔ x ≠ y := by
  unfold compare
  rw [shape (z := ⟨x,u⟩)]
  constructor
  · exact fun k e => k ⟨rfl,rfl,congrArg (payloadAt 0) e.symm⟩
  rintro k ⟨_,_,e⟩
  have j := congrArg (fun f => ap (ap f (code vv)) bot) e
  simp only [payloadAt,copyAt _ _ cb] at j
  exact k (equal j).2.1.symm

theorem bin {W d M} (w : exactLabels W d M) (u : ∀ q, W vv q) (A z σ) :
    holds W (FiniteSpecialisation.Binary.K a) (extendAt 0 (U d 1 A) σ)
      (binary (z : Value).1) ↔ ¬ win M z 0 A := by
  let τ := extendAt 0 (U d 1 A) σ
  rw [← choices w u 0 A z τ]
  constructor
  · rintro h ⟨q,t,s,l⟩
    let p := absD fun _ => prompt z.1
    have v : Closed p := closedAbs (constFin _) fun _ _ => good _ z.2 cb cb
    have b := h _ (legal d 0) q t identity ci (by
      intro x a k
      rw [Joins.identity,eval finId a]
      exact s _ a k) p v (by
        intro x a _
        unfold p
        rw [eval (constFin _) a]
        exact (constant τ u).mp l)
    have eq : replace p = payloadAt 0 z.1 := by
      unfold replace p
      rw [eval (constFin _) cb]
      rfl
    rw [runBinary _ (show Closed (code (tag d 0)) from cp _) ci v,eq] at b
    exact misses _ _ _ _ z b
  intro g i _ q t f v y p a l
  rw [runBinary _ (show Closed (code i) from cp _) v a]
  apply (shape (z := z)).mpr
  rintro ⟨rfl,rfl,e⟩
  apply g
  refine ⟨q,t,?_,?_⟩
  · intro x b c
    have k := y x b c
    rw [Joins.identity,eval finId b] at k
    exact k
  rw [← e,replace]
  exact (constant τ u).mpr (l bot cb (basic _ _ _))

def field (k : D) := absD fun _ => absD fun g => ap g k

theorem fieldGood (k) : Closed (field k) :=
  closedAbs (constFin _) fun _ _ => closedAbs (finAp finId (constFin _))
    fun _ h => closedAp h k

theorem fieldFin {k} (u : Tags.Fin k) : Tags.Fin (fun x => field (k x)) :=
  fun x t => finAp (constFin (hull (dom (cod t)))) u x (cod (cod t))

theorem reads (W d A σ P K) {k} (v : Closed k) :
    let τ := extendAt 0 (U d 1 A) σ
    holds W (.arr P (.arr (.arr K a) a)) τ (field k) ↔ holds W K τ k := by
  intro τ
  constructor
  · intro t
    apply Classical.byContradiction
    intro g
    let r := fun x => compare d x k
    have u : Tags.Fin r := compareFin _ finId (constFin _)
    have l : Closed (absD r) := closedAbs u fun _ x => compareGood d x v
    have p := t bot cb (basic _ _ _) _ l (by
      intro x b h
      rw [eval u b]
      apply (compareAt d 1 A b).mpr
      rintro rfl; exact g h)
    rw [field,eval (constFin _) cb,eval (finAp finId (constFin _)) l,eval u v] at p
    exact (compareAt d 1 A v).mp p rfl
  intro z x b _ y w p
  rw [field,eval (constFin _) b,eval (finAp finId (constFin _)) w]
  exact p k v z

end F17.PredicateChoices.Field
