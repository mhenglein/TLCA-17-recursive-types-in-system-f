import FrontierResearch.Joins.Failure

/-! Retain variables and one closed literal. Rigidity matters even
for substitutions where the inserted type is itself open. -/
namespace F17.Finite
open Pure.Model Diagonal
open F17.Stream (liftClosed putClosed)

def pick (n : Ty) : Ty → Ty
  | .var i => .var i
  | a => if a = n then n else other n

theorem same (n : Ty) : pick n n = n := by cases n <;> simp [pick]

theorem compound {a} (h : ¬ ∃ j, a = Ty.var j) (n) :
    pick n a = if a = n then n else other n := by
  cases a with
  | var i => exact False.elim (h ⟨i,rfl⟩)
  | _ => rfl

theorem up {n} (o : Ty.ok 0 n) (a k) :
    pick n (Ty.liftAt k a) = (pick n a).liftAt k := by
  by_cases v : ∃ j, a = Ty.var j
  · obtain ⟨i,rfl⟩ := v; rfl
  have m : ¬ ∃ j, a.liftAt k = Ty.var j := by cases a <;> simp_all [Ty.liftAt]
  have q : a.liftAt k = n ↔ a = n := by
    constructor
    · intro e
      have p := Ty.cancel a n k
      rw [e,putClosed (larger o k)] at p
      exact p.symm
    · rintro rfl; exact liftClosed (larger o _)
  rw [compound m,compound v]
  simp only [q]
  split
  · exact (liftClosed (larger o _)).symm
  · exact (liftClosed (larger (differs _).1 _)).symm

theorem reflects {n a} (o : Ty.ok 0 n) (r : rigid n) (v : ¬ ∃ j, a = Ty.var j)
    (k b) : Ty.put k b a = n ↔ a = n := by
  refine ⟨fun e => ?_, by rintro rfl; exact putClosed (larger o k) b⟩
  let t := fill (base n) b 0
  let τ := fun i => if i = k then t else other n
  have g : legal τ := by
    intro i; unfold τ; split
    · exact filledClosed (legalBase _) _ _
    · exact (differs _).1
  have q : insert k (code t) (coded (base n)) = coded τ := by
    funext j
    simp only [Pure.Model.insert,coded,base,τ]
    by_cases u : j = k <;> simp [u]
  have f := tagPut a b k (coded (base n))
  rw [e,packed (legalBase _),literal o,packed (legalBase _),q,packed g] at f
  exact r a ⟨v,τ,g,(hit _ _).mp (show code (fill τ a 0) (key n) from f ▸ Ent.refl)⟩

theorem put {n} (o : Ty.ok 0 n) (r : rigid n) (a k b) :
    pick n (Ty.put k b a) = Ty.put k (pick n b) (pick n a) := by
  by_cases v : ∃ j, a = Ty.var j
  · obtain ⟨i,rfl⟩ := v
    by_cases u : i < k <;> by_cases e : i = k <;> simp [pick,Ty.put,u,e]
  have m : ¬ ∃ j, Ty.put k b a = Ty.var j := by cases a <;> simp_all [Ty.put]
  rw [compound m,compound v]
  simp only [reflects o r v]
  split
  · exact (putClosed (larger o _) _).symm
  · exact (putClosed (larger (differs _).1 _) _).symm

theorem collision :
    let n := Ty.arr vv vv
    let t := Ty.arr (.var 0) (.var 0)
    n.ok 0 ∧ Ty.put 0 vv t = n ∧ pick n (Ty.put 0 vv t) ≠ Ty.put 0 (pick n vv) (pick n t) := by
  simp [Ty.ok,Ty.put,pick,other,vv]

end F17.Finite
