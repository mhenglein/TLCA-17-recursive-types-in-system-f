import FrontierResearch.NegChoices.Peak

/-! Passing tests need only finite sums and saturation. At a choice
of type the result on every legal letter is exactly the inner test. -/
namespace F17.NegChoices
open Pure.Model Arrays
open Growth (constant)
open Tags (cp eval constFin)

theorem summed {W q} (v : Stable q) (p) {n f g}
    (h : test W q p n f) (d : test W q p n g) : test W q p n (add f g) := by
  induction p generalizing n f g with
  | base => exact v.sum h d
  | arr _ _ _ ih =>
    intro m e x c u
    rw [appAdd]
    exact ih (h m e x c u) (d m e x c u)
  | poly p ih =>
    intro m e t o b r j a x c u
    rw [appAdd,appAdd]
    exact ih (h m e t o b r j a x c u) (d m e t o b r j a x c u)

theorem constTest {W q} (p) {n y} (h : Can.holds q n y) :
    test W q p n (fun j => constant (spine p) (y j)) := by
  induction p generalizing n with
  | base => exact h
  | arr s t _ ih =>
    intro m e x c _
    have eq : act (fun j => constant (spine (.arr s t)) (y j)) x =
        fun j => constant (spine t) (y j) := funext fun j => eval (constFin _) (c j)
    rw [eq]; exact ih (q.later e h)
  | poly t ih =>
    intro m e a _ _ _ l b x c _
    have eq : act (act (fun j => constant (spine (.poly t)) (y j)) (markTag a)) x =
        fun j => constant (spine t) (y j) := by
      funext j
      simp only [act,spine,constant]
      rw [eval (constFin _) (show Closed (markTag a j) from cp _),eval (constFin _) (c j)]
    rw [eq]; exact ih (q.later (move e b) h)

theorem tests {W k q} (a : Alphabet W k) (v : Stable q) (p) :
    (polar false p → ∀ n, test W q p n (peak k p)) ∧
    (polar true p → ∀ {n x}, test W q p n x → q.holds n (answer k p x)) := by
  induction p with
  | base => exact ⟨fun _ => q.base,fun _ {_ _} h => h⟩
  | arr s t l r =>
    constructor
    · intro z n m _ x c h
      have e : act (peak k (.arr s t)) x =
          add (fun j => constant (spine t) (saturate (answer k s x) j)) (peak k t) :=
        funext fun j => arrowAt (c j)
      rw [e]
      exact summed v t (constTest _ (v.sat (l.2 z.1 h))) (r.1 z.2 m)
    intro z n f h
    exact r.2 z.2 (h n (stay _) _ (peakGood k s) (l.1 z.1 n))
  | poly t ih =>
    constructor
    · intro z n
      apply (freeTerm a).mpr
      intro m _ b u x c
      have e : act (act (peak k (.poly t)) (markTag b)) x = peak k t :=
        funext fun j => atLetter (u j.1) (c j)
      rw [e]; exact ih.1 z.2 m
    intro z; cases z.1

end F17.NegChoices
