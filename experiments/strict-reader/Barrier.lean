import Descent

/- A diagnostic using a fresh open argument after an earlier reception.
   This does not construct the diagnostic visit from a recursor law. -/
open F17 FirstPass
namespace Cut17.Numbered.Shadow.StrictReader

theorem noActiveMaximum {t d : Ty} {x : Site} {b : Visit t d}
    {w : Word} (mem : Written d w) (best : ∀ v, Written t v → v ≤ w)
    (below : Within x.ty t) (bind : Binder x.ty x.pos) (base : Based b) :
    ¬ Active x b := by
  intro act
  have ready : Ready (some x) b := ⟨base,fun _ eq => by cases eq; exact act⟩
  rcases transferWord mem ready with add | ⟨v,good,ahead⟩
  · exact best _ (.inside below (add 1 (.one bind))) (longer w 1)
  · exact List.le_trans (ahead [1]) (best _ (.inside below good)) (longer w 1)

/-- This version only needs a single maximal letter, with no word-nesting test. -/
theorem noOldTallest {t : Ty} {x : Site} {n : Nat} (path : Tall x n)
    (best : ∀ y : Site, Within y.ty t → ∀ m, Tall y m → m ≤ n)
    {b : Visit t x.ty} (p : Stop b) {f r} (lay : Layout t p.k p.hist f)
    (first : First t p.hist 0 r) (lt : r < b.n) :
    ¬ Count p 0 r x.pos := by
  intro odd
  obtain ⟨m,h,_,gain⟩ := fullLength path p lay first odd
  have earlier := Nat.lt_of_lt_of_le lt (history p.run).1
  exact Nat.not_le.mpr (gain lt) (best _ (lay.below _ earlier) _ h)

#print axioms noActiveMaximum
#print axioms noOldTallest
end Cut17.Numbered.Shadow.StrictReader

namespace Cut17.Numbered.Shadow.StrictReader

/-- If an older component carries a fresh binder, there is room for
    the whole word of a selector below its root, even on reuse. -/
theorem childLetter {x : Site} {n} (h : Tall x n) (long : 1 < n) :
    ∃ u, Owns x u ∧ Written u [1] := by
  induction h with
  | one _ => exact False.elim (Nat.lt_irrefl _ long)
  | same a _ ih =>
    obtain ⟨u,own,word⟩ := ih long
    exact ⟨u,.same a own,word⟩
  | down v tail _ =>
    obtain ⟨u,own,sub⟩ := v.owns
    exact ⟨u,own,.inside sub (.single (.one tail.bind))⟩

theorem repair {t : Ty} {x : Site} {n : Nat} (path : Tall x n)
    {b : Visit t x.ty} (p : Stop b) {f r} (lay : Layout t p.k p.hist f)
    (first : First t p.hist 0 r) (lt : r < b.n) (odd : Count p 0 r x.pos)
    {w : Word} (small : w = [] ∨ w = [1]) : Reply t (some (f r)) w := by
  obtain ⟨m,h,_,gain⟩ := fullLength path p lay first odd
  obtain ⟨u,own,word⟩ := childLetter h (Nat.lt_of_le_of_lt path.bound.1 (gain lt))
  rcases small with rfl|rfl
  · exact nilReply _ _
  · exact Or.inl (fun _ height => .join height own word)

#print axioms repair
end Cut17.Numbered.Shadow.StrictReader
