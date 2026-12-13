import FrontierResearch.Rows.Select

/-! Supply one argument for each path. The first letter is
selected outside the list. A nonempty list encodes its suffix. -/
namespace F17.Rows
open Pure.Model
open Diagonal (code)
open Finite (words joinCode consFin)
open Tags (ap absD eval cp cb bot constFin closedAp finAp)
open Tags.Boundary (finId)

def samples (a : Ty) (l : List Path) : List Row :=
  l.map fun p j => pack p (prefixAt j (code a))

theorem samplePasses (a l W) : All W palette l (samples a l) := by
  induction l with
  | nil => exact trivial
  | cons p l ih =>
    refine ⟨fun j => packClosed _ (prefixPos _ _),supplies _ _ (fun _ => prefixPos _ _) ?_,ih⟩
    intro s
    simp only [prefixAt,joinCode,color]
    exact .inr ⟨_,rfl⟩

def feed (j : Slot) (a : D) : List Path → D → D
  | [], z => z
  | p :: l, z => feed j a l (ap z (pack p (prefixAt j a)))

theorem applied (z a l) :
    give z (samples a l) = fun j => feed j (code a) l (z j) := by
  induction l generalizing z with
  | nil => rfl
  | cons p l ih =>
    exact ih (act z (fun j => pack p (prefixAt j (code a))))

theorem feedFin (j l) {a z} (h : Tags.Fin a) (u : Tags.Fin z) :
    Tags.Fin (fun x => feed j (a x) l (z x)) := by
  induction l generalizing z with
  | nil => exact u
  | cons p l ih =>
    exact ih (finAp u (packFin _ (y := fun x => prefixAt j (a x))
      (fun s => componentFin _ (consFin h (constFin s)))))

theorem feedClosed (j a l) {z} (h : Closed z) : Closed (feed j a l z) := by
  induction l generalizing z with
  | nil => exact h
  | cons p l ih => exact ih (closedAp h _)

theorem ignoreFeed (a l y) :
    ap (feed none a l (ignoreAll l y)) bot = y := by
  induction l with
  | nil => exact eval (constFin _) cb
  | cons p l ih =>
    rw [feed,ignoreAll,eval (constFin _) (packClosed _ (prefixPos _ _)),ih]

theorem recover {k l s} (v : s ∈ words k (most l)) (b : l ≠ []) (a) :
    ap (feed none (code a) l (takeAt s l)) bot = code (.arr a s) := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rw [takeAt,feed]; split
    next e =>
      rw [most,Nat.max_eq_left e] at v
      rw [eval (ignoredFin _ (readFin _ _ finId)) (packClosed _ (prefixPos _ _)),
        ignoreFeed,packRead v (prefixPos _ _),prefixAt,joinCode]
      rfl
    next e =>
      rw [most,Nat.max_eq_right (by omega)] at v
      have n : l ≠ [] := by intro g; subst l; simp [most] at e
      rw [eval (constFin _) (packClosed _ (prefixPos _ _)),ih v n]

end F17.Rows
