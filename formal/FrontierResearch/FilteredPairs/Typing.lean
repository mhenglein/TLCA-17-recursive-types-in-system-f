import FrontierResearch.FilteredPairs.Policy

namespace F17.Layered.PairLaw.Filtered
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp)
open Diagonal (legal Assign coded code fill filledClosed valid packed envEq)
open FiniteSpecialisation (a)

def matchesPairs (c j σ π δ μ ν) (Γ : List Ty) (s ρ : Env) :=
  ∀ i a, Γ[i]? = some a → holds c j a σ π δ μ ν (s i) (ρ i)

theorem compatible {c j τ ζ σ π δ μ ν} (u : choices c j τ ζ σ π δ μ ν) (k) :
    Refine.Compatible 0 k ζ μ ν := by
  intro i _
  obtain ⟨r,tag,h⟩ := u i
  refine ⟨r,tag,?_⟩
  rcases h.1.2.1 with eq|⟨l,eq,_⟩ <;> omega

theorem typing {c j k Γ m t} (p : Has k Γ m t)
    {τ ζ σ π δ μ ν ρ s} (l : legal τ) (u : choices c j τ ζ σ π δ μ ν)
    (ev : Eventually π δ) (y : Valid ρ) (g : Both π δ Γ ζ s)
    (b : Good μ Γ ζ s) (r : Refine.Matches 0 μ ν Γ s)
    (pairs : matchesPairs c j σ π δ μ ν Γ s ρ) :
    holds c j t σ π δ μ ν (Tags.val m ζ s) (val m (coded τ) ζ ρ s) := by
  induction p generalizing τ ζ σ π δ μ ν ρ s with
  | var e => exact pairs _ _ e
  | app _ hx f x =>
    exact f l u ev y g b r pairs _ (Tags.closedVal _ g.left.g g.left.r)
      (g.left.get _ _ _ hx) (g.get _ _ _ hx) (b.get _ _ _ hx)
      (Refine.typing hx b (compatible u _) r)
      _ (closed _ (valid τ) g.left.g y g.left.r) (x l u ev y g b r pairs)
  | lam _ _ f =>
    intro x cx px qx bx dx z cz pz
    rw [lam _ _ _ _ _ _ cx cz,ReplyRange.arg _ _ _ _ cx]
    apply f l u ev (y.pushD cz) (g.tm _ cx px qx) (b.tm _ cx bx)
    · rintro (_|i) t e
      · simp at e; subst t; exact dx
      exact r i t e
    rintro (_|i) t e
    · simp at e; subst t; exact pz
    exact pairs i t e
  | @inst k Γ f a b' e _ ih =>
    obtain ⟨i,tagEq,perm⟩ := assign l u ev a
    rw [val,Tags.val,packed l,substitute,tagEq]
    exact ih l u ev y g b r pairs _ (filledClosed l _ _) _ _ _ _ _ _ perm
  | gen _ ih =>
    intro t ot i d e X Y q w
    rw [gen _ _ _ _ _ (codes.valid i) (show Closed (code t) from cp _),envEq,
      Tags.val,Tags.eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) (codes.valid i)]
    apply ih _ _ (extend ev w.1.1) y (g.ty i d e) (BottomChild.Both.ty ⟨b,b⟩ i a X).right
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [Refine.weaken]; exact r j b x
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [weaken]; exact pairs j b x
    · intro j; cases j with
      | zero => exact ot
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact ⟨i,rfl,w⟩
      | succ j => exact u j

theorem closedTerm {m t} (h : Has 0 [] m t) (c j) :
    holds c j t initial seed init seed seed (lowerRaw m) (raw FiniteSpecialisation.Joint.N m) := by
  refine typing h (Diagonal.legalBase _) ?_ ⟨0,fun _ _ => rfl⟩ ce ⟨start,fun _ => start⟩ start
    (by intro i a e; simp at e) (by intro i a e; simp at e)
  exact fun _ => ⟨0,rfl,free _ _,by intro eq; contradiction⟩

end F17.Layered.PairLaw.Filtered
