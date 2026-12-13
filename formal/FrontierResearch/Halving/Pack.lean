import FrontierResearch.Six.Infinite
import FrontierResearch.Rectangles.Bound

/-! Use two distinct tags to read two Church numerals. These are semantic
values in the existing graph model. They need not be System F programs. -/
namespace F17.Halving
open Pure.Model Square
open Tags (bot cb ap codes closedAp absD closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Fibre (two goodTwo hi)
open Numerals (numeral loop countClosed computes)

def NRel (W : Policy) (x : Row) := holds W Six.natural Instances.start x
def PRel (W : Policy) (x : Row) := holds W (P Six.natural) Instances.start x

def pack (a b : D) := joinD (Instances.input 0 a) (Instances.input 1 b)

theorem packClosed {a b} (ha : Closed a) (hb : Closed b) : Closed (pack a b) :=
  cj (Instances.inputClosed _ ha) (Instances.inputClosed _ hb)

theorem readPack (a b i) {u} (hu : Closed u) :
    obs (pack a b) i u = if i = 1 then a else if i = 2 then b else bot := by
  unfold pack obs
  rw [combine,combine]
  change joinD (obs _ i u) (obs _ i u) = _
  rw [Instances.atInput _ _ _ hu,Instances.atInput _ _ _ hu]
  funext k
  by_cases hi : i = 1
  · subst i; simp [Fibre.Window.select,joinD,bot]
  by_cases hj : i = 2
  · subst i; simp [Fibre.Window.select,joinD,bot]
  simp [Fibre.Window.select,joinD,bot,hi,hj]

theorem inputFin (n) {f} (h : Tags.Fin f) : Tags.Fin (fun y => Instances.input n (f y)) := by
  intro x a e
  obtain ⟨us,g,v⟩ := h x (cod (cod a)) e.2
  exact ⟨us,g,fun y b => ⟨e.1,v y b⟩⟩

theorem packFin {f g} (h : Tags.Fin f) (k : Tags.Fin g) :
    Tags.Fin (fun y => pack (f y) (g y)) := by
  rintro x a (e|e)
  · obtain ⟨us,t,v⟩ := inputFin 0 h x a e
    exact ⟨us,t,fun y b => Or.inl (v y b)⟩
  · obtain ⟨us,t,v⟩ := inputFin 1 k x a e
    exact ⟨us,t,fun y b => Or.inr (v y b)⟩

variable {W : Policy}

theorem packed {a b} (ha : NRel W a) (hb : NRel W b) :
    PRel W (fun j => pack (a j) (b j)) := by
  intro i c _ x gx _
  rw [weaken]
  have e : act (act (fun j => pack (a j) (b j)) (diag (codes.get i))) x =
      if i = 1 then a else if i = 2 then b else diag bot := by
    funext j
    change obs (pack _ _) _ (x j) = _
    rw [readPack _ _ _ (gx j)]
    split <;> first | rfl | (split <;> rfl)
  rw [e]
  split
  · exact ha
  split
  · exact hb
  exact basic _ _ _

theorem readTag {i} (w : ∃ c, W i c) {p} (r : PRel W p) :
    NRel W (atTag p i (diag bot)) := by
  obtain ⟨c,h⟩ := w
  have u := r i c h (diag bot) (fun _ => cb) c.base
  rw [weaken] at u
  exact u

end F17.Halving
