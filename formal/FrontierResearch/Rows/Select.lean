import FrontierResearch.Rows.Pack

/-! Select the first input of maximal depth and ignore the rest.
When the input list is empty the selector need not carry information. -/
namespace F17.Rows
open Pure.Model
open Diagonal (code)
open Finite (words)
open Tags (ap absD eval cp cb bot constFin closedAbs)
open Tags.Boundary (finId)

def ignoreAll : List Path → D → D
  | [], y => absD (fun _ => y)
  | _ :: l, y => absD (fun _ => ignoreAll l y)

theorem ignoredFin (l) {f} (h : Tags.Fin f) : Tags.Fin (fun y => ignoreAll l (f y)) := by
  induction l with
  | nil => exact fun x u => h x (cod u)
  | cons _ _ ih => exact fun x u => ih x (cod u)

theorem ignoredClosed (l) {y} (h : Closed y) : Closed (ignoreAll l y) := by
  induction l with
  | nil => exact closedAbs (constFin _) (fun _ _ => h)
  | cons _ _ ih => exact closedAbs (constFin _) (fun _ _ => ih)

theorem ignored {W q l fs} (u : All W q l fs) (y : Row) {x} (h : good x) :
    act (give (fun j => ignoreAll l (y j)) fs) x = y := by
  induction l generalizing fs with
  | nil =>
    cases fs with
    | nil => exact funext fun j => eval (constFin _) (h j)
    | cons => contradiction
  | cons p l ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have e : act (fun j => ignoreAll (p::l) (y j)) f = fun j => ignoreAll l (y j) :=
        funext fun j => eval (constFin _) (u.1 j)
      rw [give,e,ih u.2.2]

def takeAt (s : Ty) : List Path → D
  | [] => bot
  | p :: l => if most l ≤ depth p then absD (fun f => ignoreAll l (read p s f))
      else absD (fun _ => takeAt s l)

def select (l s) := absD (fun _ => takeAt s l)

theorem takeClosed (s l) : Closed (takeAt s l) := by
  induction l with
  | nil => exact cb
  | cons p l ih =>
    rw [takeAt]; split
    · exact closedAbs (ignoredFin _ (readFin _ _ finId))
        (fun _ c => ignoredClosed _ (readClosed _ _ c))
    exact closedAbs (constFin _) (fun _ _ => ih)

theorem selectClosed (l s) : Closed (select l s) :=
  closedAbs (constFin _) (fun _ _ => takeClosed _ _)

theorem selects {W k q l fs s x} (a : Alphabet W k) (m : s ∈ words k (most l))
    (u : All W q l fs) (h : good x) : q.holds (act (give (diag (takeAt s l)) fs) x) := by
  induction l generalizing fs with
  | nil =>
    cases fs with
    | nil => rw [give,takeAt,actBot]; exact q.base
    | cons => contradiction
  | cons p l ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      rw [takeAt,give]; split
      next b =>
        have e : act (diag (absD (fun g => ignoreAll l (read p s g)))) f =
            fun j => ignoreAll l (read p s (f j)) :=
          funext fun j => eval (ignoredFin _ (readFin _ _ finId)) (u.1 j)
        rw [e,ignored u.2.2 (fun j => read p s (f j)) h]
        rw [most,Nat.max_eq_left b] at m
        exact reads a u.2.1 m
      next b =>
        have e : act (diag (absD (fun _ => takeAt s l))) f = diag (takeAt s l) :=
          funext fun j => eval (constFin _) (u.1 j)
        rw [e]
        rw [most,Nat.max_eq_right (by omega)] at m
        exact ih m u.2.2

theorem startSelect (l s t) : act (diag (select l s)) (diag (code t)) = diag (takeAt s l) :=
  funext fun _ => eval (constFin _) (show Closed (code t) from cp _)

theorem selectPasses {W k l s} (a : Alphabet W k) (v : s ∈ words k (most l)) (σ) :
    holds W (query l) σ (diag (select l s)) := by
  rw [queryTest]
  intro t _ q _ fs u x c _
  rw [startSelect]; exact selects a v u c

end F17.Rows
