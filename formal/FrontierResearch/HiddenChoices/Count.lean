import FrontierResearch.HiddenChoices.Trace

/-! Cover the active colors under a map by the colors at its
actual upper bounds. A fixed main input costs one more color. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code key)
open Tags (bot cb)
open Classical

def related (q : Can) (f : Row) (s u : Palette) :=
  ∀ x, good x → q.holds x → Accepts s u (act f x)
def agrees (x y : Row) := x .main = y .main ∧ x guard = y guard
def few (q : Can) (f : Row) (u : Palette) (n : Nat) :=
  (∀ x, good x → q.holds x → Trace u (act f x)) ∧
  ∃ l : List Colour, l.length ≤ n ∧
    ∀ x, good x → q.holds x → ∀ i, chosen i (act f x) → i ∈ l

variable {q : Can} {s u : Palette} {f : Row} {n : Nat}

theorem smallSet (b : bounded n q) (h : related q f s u) : few q f u (n+1) := by
  obtain ⟨l,e,g⟩ := b
  refine ⟨fun x c v => traceOf (h x c v),hue (act f (diag bot)) ::
    l.map (fun x => hue (act f x)),?_,?_⟩
  · simpa using e
  intro x c v i m
  rcases g.2 x c v with rfl|⟨y,w,t⟩
  · exact List.mem_cons.mpr (.inl (readHue (traceOf (h _ c v)) m).symm)
  have z := traceOf (h y (g.1 _ w).1 (g.1 _ w).2)
  exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨y,w,readHue z (chooseUp (above t _) m)⟩))

theorem addNull (b : few q f u n) {r : Can}
    (h : ∀ x, good x → r.holds x →
      q.holds x ∨ (x .main = bot ∧ Trace u (act f x))) : few r f u (n+1) := by
  obtain ⟨g,l,e,p⟩ := b
  refine ⟨fun x c v => (h x c v).elim (g x c) And.right,
    hue (act f (diag bot))::l,by simpa using e,?_⟩
  intro x c v i m
  rcases h x c v with a|⟨a,w⟩
  · exact List.mem_cons.mpr (.inr (p _ c a _ m))
  refine List.mem_cons.mpr (.inl ((readHue w m).symm.trans (hueEq ?_)))
  simp only [act,a,diag]

theorem missing {l : List Colour} (b : l.length ≤ 7) : ∃ i, i ∉ l := by
  apply Classical.byContradiction
  intro h
  have sub : List.finRange 8 ⊆ l := fun {i} _ => Classical.byContradiction fun p => h ⟨i,p⟩
  have z := (List.nodup_finRange 8).length_le_of_subset sub
  simp at z
  omega

theorem replaceAt (c : good f) (p : few q f u n) (e : n ≤ 7) (s) :
    ∃ g, good g ∧ agrees f g ∧ related q g s u := by
  obtain ⟨v,l,b,r⟩ := p
  obtain ⟨i,t⟩ := missing (Nat.le_trans b e)
  exact ⟨rewire f i,wired c _,⟨rfl,rfl⟩,
    fun x g h => omitColour g (v x g h) (fun z => t (r x g h i z)) s⟩

end F17.HiddenChoices
