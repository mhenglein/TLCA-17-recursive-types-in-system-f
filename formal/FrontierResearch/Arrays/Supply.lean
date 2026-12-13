import FrontierResearch.Arrays.Selector

/-! One word per copy gives uniform support one, regardless
of the choice of letters in different copies. -/
namespace F17.Arrays
open Pure.Model
open Tags (bot cb eval constFin)
open Diagonal (code hit vv)
open Rows (paint prefixAt prefixPos pack packClosed color feed)
open Finite (joinCode positive)

theorem row (s : Letters) (n) :
    full.holds n (fun j => paint (s j.1) j.2) := by
  let b : Stage := ⟨fun m => [s m],1,fun _ => by simp⟩
  refine ⟨always (fun m => ⟨Rows.low (x := paint (s m)) (.inr ⟨_,rfl⟩),?_⟩),b,always ?_⟩
  · intro i h
    have e := (hit (s m) i).mp h
    subst i
    simp only [paint,if_true]; exact Ent.refl
  · intro m i v u
    have e : i ≠ s m := by simpa [b] using v
    simp only [paint,if_neg e]
    exact fun h => h

theorem supplies (p W n) {f : Slot → D → D} (h : ∀ j, positive (f j))
    (v : ∀ s : Letters, full.holds n (fun j => f j (code (s j.1)))) :
    passes W full p n (fun j => pack (path p) (f j)) := by
  induction p generalizing f n with
  | stop => exact v (fixed vv)
  | arg t p ih =>
    intro m _ x c _
    have e : act (fun j => pack (path (.arg t p)) (f j)) x =
        fun j => pack (path p) (f j) :=
      funext fun j => eval (constFin _) (c j)
    rw [e]
    exact ih m h v
  | neg t p ih =>
    intro m _ x c _
    have e : act (fun j => pack (path (.neg t p)) (f j)) x =
        fun j => pack (path p) (f j) :=
      funext fun j => eval (constFin _) (c j)
    rw [e]
    exact ih m h v
  | poly p ih =>
    intro m _ t _ _ _ k _ x c _
    have e : act (act (fun j => pack (path (.poly p)) (f j)) (markTag t)) x =
        fun j => pack (path p) (fun z => f j (Finite.cons (code (t j.1)) z)) :=
      funext fun j => Rows.packAt _ (h j) _ (c j)
    rw [e]
    apply ih k (fun j => Finite.next (h j) _)
    intro s; simp only [joinCode]
    exact v (fun m => .arr (t m) (s m))

def samples (a : Letters) (l : List Path) : List Row :=
  l.map fun p j => pack (path p) (prefixAt j.2 (code (a j.1)))

theorem samplePasses (a l W n) : All W full n l (samples a l) := by
  induction l with
  | nil => exact trivial
  | cons p l ih =>
    refine ⟨fun j => packClosed _ (prefixPos _ _),supplies _ _ _ (fun _ => prefixPos _ _) ?_,ih⟩
    intro s
    simp only [prefixAt,joinCode]
    have z (j : Slot) : Rows.component j.2 (code (.arr (a j.1) (s j.1))) =
        paint (.arr (a j.1) (s j.1)) j.2 := congrFun (color _) j.2
    simp only [z]
    exact row (fun m => .arr (a m) (s m)) _

theorem feeding (z a l) :
    give z (samples a l) = fun j => feed j.2 (code (a j.1)) (paths l) (z j) := by
  induction l generalizing z with
  | nil => rfl
  | cons p l ih =>
    exact ih (act z (fun j => pack (path p) (prefixAt j.2 (code (a j.1)))))

end F17.Arrays
