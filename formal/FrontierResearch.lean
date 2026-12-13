import FrontierResearch.Split
import FrontierResearch.Model
import FrontierResearch.Erase

/-! Named results and controls. Only the hypothesis of the proposed
embedding is used. Its existence is not established. -/
namespace FrontierResearch
open F17 F17.Tm

theorem separation : ¬ Pure.Conv (.var 0) (.var 1) := Pure.Model.distinct

theorem constant_test_fails (t : Ty) : ¬ LeftInv (K t) (E t) :=
  fun h => separation (collision (collapse h))

theorem proper_split {n t c d} (h : Embeds n (P t) t c d) :
    Embeds n t t (S t c) (L t d) ∧ ¬ LeftInv (S t c) (L t d) :=
  ⟨selfEmbedding h, fun e => constant_test_fails t (cancelOuter h e)⟩

theorem reverse_control {n t} (h : Ty.ok n t) :
    Embeds n t (P t) (K t) (E t) := reverseEmbedding h

theorem identity_control {n t} (h : Ty.ok n t) :
    Embeds n t t (lam t (var 0)) (lam t (var 0)) := by
  have m : Has n [] (lam t (var 0)) (.arr t t) := .lam h (.var rfl)
  exact ⟨h,h,m,m,(Conv.beta t (var 0) _).trans (Conv.beta t (var 0) (var 0))⟩

/-- Substituting a free type below a quantifier must avoid capture. -/
theorem capture_control :
    Ty.put 0 (.var 0) (.all (.arr (.var 1) (.var 0))) =
      .all (.arr (.var 1) (.var 0)) := rfl

theorem negative_control : ¬ Conv (var 0) (var 1) :=
  fun h => separation (erase_conv h)

end FrontierResearch
