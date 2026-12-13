import FrontierResearch.Rows.Palette

/-! In coordinate i, every permitted B argument after deletion is
bottom. For a polymorphic input use the greatest value instead. -/
namespace F17.Rows
open Pure.Model
open Diagonal (code)
open Tags (bot cb cp)
open Fibre (hi)

def Safe (W : Policy) (p : Path) (f : Row) (i : Ty) :=
  ∀ g, accepts W palette p g → Below (g (some i)) (f (some i)) → accepts W (omitOne i) p g

theorem count {k W} (a : Alphabet W k) {p f} (h : accepts W palette p f) :
    ∃ z : List Ty, z.length ≤ k.length ^ depth p ∧ ∀ i ∉ z, Safe W p f i := by
  induction p generalizing f with
  | stop =>
    have aux : ∃ z : List Ty, z.length ≤ 1 ∧ ∀ i ∉ z, f (some i) = bot := by
      rcases (show palette.holds f from h) with rfl|⟨t,rfl⟩
      · exact ⟨[],by simp,fun _ _ => rfl⟩
      exact ⟨[t],by simp,fun i b => by simp [paint,show i ≠ t by simpa using b]⟩
    obtain ⟨z,b,e⟩ := aux
    refine ⟨z,by simpa [depth] using b,?_⟩
    intro i v g u r
    refine ⟨u,?_⟩
    rw [e i v] at r
    exact funext fun t => propext ⟨r t,fun x => False.elim x⟩
  | arg p ih =>
    obtain ⟨z,b,e⟩ := ih (h _ (fun _ => cb) palette.base)
    refine ⟨z,b,?_⟩
    intro i v g u r x c w
    apply e i v _ (u _ c w.1)
    exact apBelow r (by rw [w.2]; exact same _)
  | poly p ih =>
    let next (t) := act (act f (diag (code t))) (diag hi)
    have allT : ∀ t ∈ k, ∃ z : List Ty, z.length ≤ k.length ^ depth p ∧
        ∀ i ∉ z, Safe W p (next t) i :=
      fun t m => ih (h _ (a.valid t m) _ (a.total _ m) (diag hi) (fun _ => cp _) trivial)
    obtain ⟨z,b,e⟩ := collect (P := fun t i => Safe W p (next t) i) allT
    refine ⟨z,by rw [depth,Nat.pow_succ,Nat.mul_comm];exact b,?_⟩
    intro i v g u r t o q s x c w
    apply e i v t (a.only t q s) _ (u _ o _ s x c w)
    exact apBelow (apBelow r (same _)) (fun t _ => Square.greatest t)

end F17.Rows
