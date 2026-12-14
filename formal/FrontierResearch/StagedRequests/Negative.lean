import FrontierResearch.StagedRequests.Change
import FrontierResearch.StagedRequests.Union

namespace F17.StagedRequests
open Growth FiniteSpecialisation.Relative
open Diagonal (vv)
open Tags (bot cb)
namespace Negative

def outside (x : Pure.Model.D) : Row
  | none => x
  | some _ => fun _ => True

def left := outside bot
def right := outside (fun _ => True)

theorem diff : left ≠ right := fun e =>
  show False from (show left none .ground from e.symm ▸ (show right none .ground from trivial))

theorem rejected (x m) : ¬ full.holds m (outside x) := by
  rintro ⟨_,b,h⟩
  exact h b (Nat.le_refl _) .ground trivial

theorem goodLeft : good left := by
  intro j
  cases j with
  | none => exact cb
  | some => exact fun _ _ _ h => h

theorem goodRight : good right := by
  intro j
  cases j <;> exact fun _ _ _ h => h

def other (q : Can) := q = extra left ∨ q = extra right ∨ ∃ b, q = band b
def test (t : Ty) (q : Can) :=
  (t = letter 0 → other q) ∧ (t = letter 1 → q = full)
def more (t : Ty) (q : Can) := test t q ∨ t = letter 0 ∧ q = full

theorem separate : letter 0 ≠ letter 1 := fun h => Nat.zero_ne_one (injective h)
theorem available : free test := by
  simp [free,test,letter,Probes.spare,Probes.line,I,vv]

theorem availableMore : free more :=
  ⟨fun q => .inl (available.1 q),fun q => .inl (available.2 q)⟩

theorem change : Change test more lower := by
  refine ⟨fun _ _ v => .inl v,?_⟩
  intro t σ m y g i h q v
  rcases v with v|⟨rfl,rfl⟩
  · exact h _ v
  have use (u) (p : other u) := h u ⟨fun _ => p,fun e => False.elim (separate e)⟩
  rcases g with s|s
  · exact meet diff s (use _ (.inl rfl)) (use _ (.inr (.inl rfl)))
  exact bands s (fun b => use _ (.inr (.inr ⟨b,rfl⟩)))

theorem yes (m) : represented more (letter 0) (letter 1) m := by
  refine ⟨full,.inr ⟨rfl,rfl⟩,fun k _ x _ => ⟨fun p => ⟨full,.inl ⟨?_,fun _ => rfl⟩,p⟩,?_⟩⟩
  · exact fun e => False.elim (separate e.symm)
  rintro ⟨q,u,h⟩
  rcases u with u|⟨e,_⟩
  · rwa [u.2 rfl] at h
  exact separate e.symm |>.elim

theorem no (m) : ¬ represented test (letter 0) (letter 1) m := by
  rintro ⟨q,u,h⟩
  have eq (x) (c : good x) : q.holds m x ↔ full.holds m x := by
    rw [h m (Nat.le_refl _) x c]
    constructor
    · rintro ⟨v,z,p⟩
      rwa [z.2 rfl] at p
    exact fun p => ⟨full,⟨fun e => False.elim (separate e.symm),fun _ => rfl⟩,p⟩
  rcases u.1 rfl with rfl|rfl|⟨b,rfl⟩
  · exact rejected _ _ ((eq _ goodLeft).mp (.inr rfl))
  · exact rejected _ _ ((eq _ goodRight).mp (.inr rfl))
  let i := m+b
  have r := (eq _ (replyGood (Diagonal.code (letter i)))).mpr (replyPasses _ _)
  exact r.2 i (Nat.le_refl _) .ground ⟨i,Pure.Model.Ent.refl,rfl⟩

end Negative

theorem negative {n e d} (h : Embeds 0 (T n) n e d) : ¬ check lower true n := by
  intro g
  have t := (observes h (allowedLetter 0) (allowedLetter 1) Negative.availableMore).mpr
    (Negative.yes 0)
  have z := (move Negative.change _ _ _ _).1 g t
  exact Negative.no 0 ((observes h (allowedLetter 0) (allowedLetter 1) Negative.available).mp z)

end F17.StagedRequests
