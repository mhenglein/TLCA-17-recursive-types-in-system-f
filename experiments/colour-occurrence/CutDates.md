# Track previous choice and exterior bounds along a branch

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Stock

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- The list contains the pairs (next choice, next exterior)
    at earlier heads on this branch. -/
abbrev Dates := List (Nat × Nat)
def Under (n : Nat) : A → Prop
  | .rx i a => i < n ∧ Under i a
  | .arr a b => Under n a ∧ Under n b
  | .all a => Under n a
  | _ => True

def AtDate (n j : Nat) (past : Dates) (a : A) :=
  Below j a ∧ Under n a ∧ ∀ cut ∈ past, Quiet cut.1 cut.2 a

theorem belowQuiet {j a} (h : Below j a) (n) : Quiet n j a := by
  induction a with
  | rx _ _ ih => exact ⟨fun _ => h,ih h⟩
  | arr _ _ l r => exact ⟨l h.1,r h.2⟩
  | all _ g => exact g h
  | _ => trivial

theorem raiseBelow {i j a} (h : Below i a) (le : i ≤ j) : Below j a := by
  induction a with
  | ext => exact Nat.lt_of_lt_of_le h le
  | all _ g | rx _ _ g => exact g h
  | arr _ _ l r => exact ⟨l h.1,r h.2⟩
  | idx => trivial

theorem raiseUnder {i j a} (h : Under i a) (le : i ≤ j) : Under j a := by
  induction a with
  | rx => exact ⟨Nat.lt_of_lt_of_le h.1 le,h.2⟩
  | all _ g => exact g h
  | arr _ _ l r => exact ⟨l h.1,r h.2⟩
  | _ => trivial

theorem dateRules (n j past) : Rules (AtDate n j past) := by
  constructor
  · exact fun _ => ⟨trivial,trivial,fun _ _ => trivial⟩
  · intro _ _ x y
    exact ⟨⟨x.1,y.1⟩,⟨x.2.1,y.2.1⟩,fun c m => ⟨x.2.2 c m,y.2.2 c m⟩⟩
  · exact fun h => h

theorem nextDate {n m j k past a} (nm : n ≤ m) (jk : j ≤ k)
    (h : AtDate n j past a) : AtDate m k ((n,j)::past) a := by
  refine ⟨raiseBelow h.1 jk,raiseUnder h.2.1 nm,?_⟩
  intro cut w
  rcases List.mem_cons.mp w with rfl|mem
  · exact belowQuiet h.1 _
  · exact h.2.2 _ mem

structure Dated (n j : Nat) (ds : Dates) (s t : FirstPass.Env) (v : FirstPass.V) : Prop where
  le : ∀ z ∈ ds, z.1 ≤ n ∧ z.2 ≤ j
  left : Shelf (AtDate n j ds) s
  right : Shelf (AtDate n j ds) t
  start : Stored (AtDate n j ds) v

theorem Dated.old {n j ds s t v} (h : Dated n j ds s t v) {b}
    (cut : b ∈ (n,j)::ds) : Stored (Quiet b.1 b.2) v := by
  apply h.start.map
  intro a h
  rcases List.mem_cons.mp cut with rfl|e
  · exact belowQuiet h.1 _
  · exact h.2.2 _ e

theorem dateClock {n j ds s t v} (h : Dated n j ds s t v) (k : Nat) :
    Clock (fun i => AtDate i k ((n,j)::ds)) n := by
  constructor
  · intro i l a y
    refine ⟨y.1,⟨Nat.lt_succ_self _,y.2.1⟩,?_⟩
    intro cut e
    refine ⟨fun lt => ?_,y.2.2 cut e⟩
    have b : cut.1 ≤ n := by
      rcases List.mem_cons.mp e with rfl|r
      · exact Nat.le_refl _
      · exact (h.le cut r).1
    omega
  · exact fun le _ x => ⟨x.1,raiseUnder x.2.1 le,x.2.2⟩
  · exact fun _ => dateRules _ _ _

theorem Dated.pass {s t v j n ds i c m past k b hist l d o}
    {a : D v} {deck : Deck l} (h : Dated n j ds s t v)
    (run : Run (z:=.ref i c) n m past k b hist a (entry s j d) (.ref o) deck) :
    let P := AtDate k (j+width d) ((n,j)::ds)
    Pending P l ∧ Pending P (enter s j d) ∧ Shelf P s ∧ Shelf P t := by
  have r := dateClock h (j+width d)
  have e := fun a (x : AtDate n j ds a) =>
    nextDate (Nat.le_refl n) (Nat.le_add_right j (width d)) x
  have en := enteringStock (d:=d) (j:=j) (r.legal n) (h.left.map e)
    (fun _ _ lt => ⟨lt,trivial,fun _ _ => trivial⟩)
  have tail := (stockRun r run (Nat.le_refl _) (h.start.map e) en).2
  have ext := r.grows (history run).1
  exact ⟨tail,en.map ext,(h.left.map e).map ext,(h.right.map e).map ext⟩

theorem Dated.child {s t v j n ds i c m past k b hist l d o z u}
    {a : D v} {deck : Deck l} {x : D z} (h : Dated n j ds s t v)
    (run : Run (z:=.ref i c) n m past k b hist a (entry s j d) (.ref o) deck)
    (sel : Selected deck u x) :
    Dated k (j+width d) ((n,j)::ds) (through t l u) (through s (enter s j d) u) z := by
  obtain ⟨p,q,r,w⟩ := h.pass run
  refine ⟨?_,Pending.onPath w p u,Pending.onPath r q u,Pending.get sel p⟩
  intro a h'
  have lo := (history run).1
  rcases List.mem_cons.mp h' with rfl|e
  · exact ⟨lo,Nat.le_add_right _ _⟩
  · have bnd := h.le a e
    constructor <;> omega

theorem beginDate (u v e d) : Dated 0 1 [] base base (root u v e d) := by
  let P := AtDate 0 1 []
  have z : P (.ext 0) := ⟨Nat.zero_lt_succ _,trivial,by simp⟩
  have b : Shelf P base := fun _ => z
  have closedCode : ∀ m, Stored P (close m) := fun _ => ⟨b,fun _ => z⟩
  have appCode : ∀ {x y}, Stored P x → Stored P y → Stored P (applyV x y) := by
    intro x y f a
    refine ⟨b,?_⟩
    rintro (_|_)
    · exact a
    · exact f
  exact ⟨by simp,b,b,appCode (closedCode d)
    ⟨b,b,appCode (closedCode e) (Shelf.read (dateRules 0 1 []) b 0 u)⟩⟩

end Colour117
````
