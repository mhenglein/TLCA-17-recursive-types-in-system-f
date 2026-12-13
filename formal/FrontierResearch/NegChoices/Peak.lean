import FrontierResearch.NegChoices.Grammar

/-! Positive slots read out one answer. A negative slot uses a
fixed test. Its polymorphic case must also deal with noncodes. -/
namespace F17.NegChoices
open Pure.Model Arrays
open Diagonal (code)
open Rows (Below same)
open Growth (constant constClosed extend extendClosed union unionFin extendFin constantFin)
open Tags (bot ap absD cb cp closedAp closedAbs eval finAp constFin)
open Tags.Boundary (finId)

def away (l : List Ty) (x : D) := ∀ a ∈ l, ∃ u, x u ∧ ¬ code a u

theorem finiteAway (l x) : FiniteAt x (away l) := by
  apply finiteList (p := fun a y => ∃ u, y u ∧ ¬ code a u)
  rintro a ⟨u,v,e⟩
  exact ⟨[u],by simpa [Fits] using v,fun _ h => ⟨u,h _ (by simp),e⟩⟩

def reply (l : List Ty) (y t : D) : D :=
  absD (fun _ => union y (fun _ => away l t))

theorem replyFin (l y) : Tags.Fin (reply l y) :=
  fun t z => unionFin (constFin y) (g := fun v _ => away l v)
    (fun x _ => finiteAway l x) t (cod z)

theorem replyClosed (l t) {y} (c : Closed y) : Closed (reply l y t) :=
  closedAbs (constFin _) (fun _ _ _ _ e v => v.imp (c e) id)

/-- Count the term arguments, including type abstractions in the model. -/
def spine : Tree → Growth.Form
  | .base => .atom
  | .arr _ t => .fn .atom (spine t)
  | .poly t => .fn .atom (.fn .atom (spine t))

mutual
  def peak (k : Lists) : Tree → Row
    | .base => diag bot
    | .arr s t => fun j => absD (fun x =>
        union (constant (spine t) (extend (index j) (look k s j x))) (peak k t j))
    | .poly t => fun j => absD (reply (k j.1) (peak k t j))

  def look (k : Lists) : Tree → Slot → D → D
    | .base, _, x => x
    | .arr s t, j, x => look k t j (ap x (peak k s j))
    | .poly _, _, _ => bot
end

def answer (k : Lists) (p : Tree) (x : Row) : Row := fun j => look k p j (x j)

theorem lookFin (k p j) {f} (v : Tags.Fin f) : Tags.Fin (fun x => look k p j (f x)) := by
  induction p generalizing f with
  | base => exact v
  | arr _ _ _ ih => exact ih (finAp v (constFin _))
  | poly => exact constFin _

theorem lookClosed (k p j) {x} (v : Closed x) : Closed (look k p j x) := by
  induction p generalizing x with
  | base => exact v
  | arr _ _ _ ih => exact ih (closedAp v _)
  | poly => exact cb

theorem peakFin (k s t j) : Tags.Fin (fun x =>
    union (constant (spine t) (extend (index j) (look k s j x))) (peak k t j)) :=
  unionFin (constantFin _ (extendFin _ (lookFin _ _ _ finId))) (constFin _)

theorem peakGood (k p) : good (peak k p) := by
  induction p with
  | base => exact goodBot
  | arr s t _ ih =>
    intro j
    apply closedAbs (peakFin k s t j)
    intro x h a b e v
    exact v.imp (constClosed _ (extendClosed (lookClosed k s j h) _) e) (ih j e)
  | poly t ih =>
    exact fun j => closedAbs (replyFin _ _) (fun x _ => replyClosed _ x (ih j))

theorem arrowAt {k s t j x} (v : Closed x) :
    ap (peak k (.arr s t) j) x =
      union (constant (spine t) (extend (index j) (look k s j x))) (peak k t j) :=
  eval (peakFin k s t j) v

theorem atType {k p j y x} (t : Closed y) (c : Closed x) :
    ap (ap (peak k (.poly p) j) y) x =
      union (peak k p j) (fun _ => away (k j.1) y) := by
  rw [peak,eval (replyFin _ _) t,reply,eval (constFin _) c]

theorem atLetter {k p j i x} (v : i ∈ k j.1) (c : Closed x) :
    ap (ap (peak k (.poly p) j) (code i)) x = peak k p j := by
  rw [atType (show Closed (code i) from cp _) c]
  funext a
  exact propext ⟨fun h => h.elim id (fun y =>
    let ⟨_,b,d⟩ := y i v; False.elim (d b)),Or.inl⟩

end F17.NegChoices
