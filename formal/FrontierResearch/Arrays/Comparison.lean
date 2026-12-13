import FrontierResearch.Arrays.Simple

/-! An arbitrary degree-zero budget can be added to a later stage.
For the reverse implication work off the entire offset and stage. -/
namespace F17.Arrays
open Growth (Form lookFin strict)
open Rows (apBelow same)

theorem fromArg {s t f x m i} (c : good x)
    (a : off (extract s x) m i) (b : off (extract (.fn s t) f) m i) :
    off (extract t (act f x)) m i := by
  have p := strict (i := 0) (p := s) (c (m,some i)) a
  exact fun y h => b y ((lookFin t (some 0) Tags.Boundary.finId).mono
    (apBelow (same (f (m,some i))) p) h)

theorem changeTime {p n m x} (u : accepts full p n x) : accepts full p m x := by
  induction p generalizing x m n with
  | atom => exact u
  | fn s t a b =>
    intro r _ y v h
    exact b (u n (stay _) y v (a h))

theorem compareAt (p : Form) {b n x} (c : good x) :
    accepts (band b) p n x ↔ accepts full p n x ∧ limits (plus b n.sets) (extract p x) := by
  induction p generalizing n x with
  | atom => exact Iff.rfl
  | fn s t a d =>
    constructor
    · intro h
      refine ⟨?_,((tests (bandStable b) _).2 h).2⟩
      intro r _ y v g
      obtain ⟨m,e⟩ := ((tests fullStable _).2 g).2
      have u : accepts (band b) s (join n m) y :=
        (a v).mpr ⟨changeTime g,grow e (fun _ _ z =>
          List.mem_append_right _ (List.mem_append_right _ z))⟩
      exact changeTime ((d (goodAct c y)).mp (h _ (advance n m) y v u)).1
    · rintro ⟨h,l⟩ r e y v g
      have z := (a v).mp g
      exact (d (goodAct c y)).mpr ⟨h _ e y v z.1,(z.2.and (shift e l)).imp
        (fun _ w i a => fromArg v (w.1 i a) (w.2 i a))⟩

end F17.Arrays
