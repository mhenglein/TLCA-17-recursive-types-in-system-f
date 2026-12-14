import FrontierResearch.SwappedModels.Initial

/-! For any tree of bits, the encoded value recognizes the leaf
reached by following the direction stored at each internal node. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

open FiniteSpecialisation.Relative (T a)

def value (t : Ty) (e : Tm) : Nat → D
  | 0 => start t
  | n+1 => mapTerm e (fill zero (n+1) (probe n)) (n+1)

theorem valueClosed (t e n) : Closed (value t e n) := by
  cases n with
  | zero => exact startClosed _
  | succ n => exact mappedValid _ (fillValid vz _ (probeClosed n)) _

def except (y : D) : Can := ⟨fun x => x = bot ∨ x ≠ y,.inl rfl⟩
def atSide (y : D) (b : Bool) (i : Bool) := if i = b then except y else total

theorem one {t e d} (p : Embeds 0 (T t) t e d) (n R b) {z} (cz : Closed z) (v : z ≠ bot) :
    J (n+1) (branch n R (atSide z b)) t (value t e (n+1)) ↔ J n (R b) t z := by
  rw [value,amplifies p]
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    apply h
    intro i x _ k
    by_cases r : i = b
    · subst i
      rw [atSide,if_pos rfl]
      exact Or.inr fun e => bad (e ▸ k)
    rw [atSide,if_neg r]
    trivial
  intro h g
  have a := g b z cz h
  rw [atSide,if_pos rfl] at a
  exact a.elim v (fun f => f rfl)

abbrev Bits := Path → Bool

def follow : Nat → Bits → Bool
  | 0, f => f []
  | n+1, f => follow n (sub [f []] f)

def tree (t : Ty) (e : Tm) : Nat → Bits → Plan
  | 0, f => leaf (f [])
  | n+1, f => branch n (fun b => tree t e n (sub [b] f)) (atSide (value t e n) (f []))

theorem dark (n) : follow n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n h => exact h

theorem read {t e d} (p : Embeds 0 (T t) t e d) (n) (f : Bits) :
    J n (tree t e n f) t (value t e n) ↔ follow n f = true := by
  induction n generalizing f with
  | zero => exact bitAt p.target _
  | succ n ih =>
    have live : value t e n ≠ bot := by
      intro g
      have h := ih (fun _ => false)
      rw [dark,g] at h
      exact Bool.false_ne_true (h.mp (Can.base _))
    rw [tree,one p _ _ _ (valueClosed t e n) live,follow,ih]

theorem nonempty {t e d} (p : Embeds 0 (T t) t e d) (n) : value t e n ≠ bot := by
  intro g
  have h := read p n (fun _ => false)
  rw [dark,g] at h
  exact Bool.false_ne_true (h.mp (Can.base _))

theorem pointer {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    ∀ n f, J n (tree t e n f) t (value t e n) ↔ follow n f = true :=
  read (CarrierAmplification.Full.split o c h law)

end F17.SwappedModels
