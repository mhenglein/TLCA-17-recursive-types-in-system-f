import FrontierResearch.FreshField.Term

/-! The second reading cannot follow an infinite sequence of literal
N calls. Building a syntactic trace from the open equation is separate. -/
namespace F17.FiniteSpecialisation.Joint.Fresh
open Tm Pure.Model Diagonal ProperSubtree
open Tags (cp cb bot ap initial)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def compound : Sites := fun u _ => ¬ ∃ i, u = Ty.var i
theorem allowed (W : Policy) : permits W compound := by
  intro a b τ σ f h k v p
  obtain ⟨j,rfl⟩ := Classical.byContradiction v
  exact p _ (filledClosed h _ _) _ (k j)

theorem safeUses {m} (h : onlyVars m = true) (k Γ) : ¬ contains compound k Γ m := by
  induction m generalizing k Γ with
  | var => exact id
  | lam _ _ ih => exact ih h _ _
  | gen _ ih => exact ih h _ _
  | app _ _ u v =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    exact fun a => a.elim (u x _ _) (v y _ _)
  | inst _ a ih =>
    cases a with
    | var j =>
      rintro (q|⟨_,_,n⟩)
      · exact ih h _ _ q
      · exact n ⟨j,rfl⟩
    | _ => contradiction

def w := start N shadow
def W := FiniteWatch.V N [] w

theorem available (q) : W (other N) q := fun e => False.elim ((differs N).2 e)
theorem passes : holds W N initial w := by
  have t : holds W shape initial (raw N param) :=
    typing (allowed W) typed (safeUses uses _ _) (legalBase N) (fun _ => available _)
      Stream.Raw.valid (by intro i u e; simp at e)
  have p := t (other N) (differs _).1 Tags.tiny (available _)
    bot cb (basic _ _ _) bot cb (basic _ _ _) bot cb (basic _ _ _)
  rw [fixed closedN W _ initial] at p
  have eq : tag (other N) (coded (base N)) = code (other N) := by
    rw [packed (legalBase N),literal (differs _).1]
  unfold w start raw shadow
  rw [val,val,val,val,val,eq]
  exact p

def watch := FiniteWatch.observe []
def step := watch.step N w
def root (r) := ap (watch.call N shadow r) w

theorem atN {j u p} (c : Closed j) (b : Closed u) (e : Closed p) :
    ap (ap (ap (ap step (code N)) j) u) p = grow (ap u w) := by
  rw [step,watch.invoke N w (show Closed (code N) from cp _) c b e]
  exact watch.success ⟨Ent.refl,by intro i h; contradiction⟩ w u

theorem accessible {r} (hr : Has 0 [] r (RType N)) : answer.holds (root r) := by
  have k : accepts W W := FiniteWatch.complete closedN rigidN passes
  have s : watch.separates W N w :=
    FiniteWatch.separates (h := H a) (by intro i h; contradiction)
  exact watch.accessible (f := P a) (available _) passes
    (ProperSubtree.typed k (available Tags.tiny) hr) s

theorem noTrace {r} (hr : Has 0 [] r (RType N)) (z : Nat → Pure.Model.D)
    (first : z 0 = root r) (next : ∀ i, z i = grow (z (i+1))) : False :=
  OpenResidual.Shadow.noChain z (first.symm ▸ accessible hr) next

end F17.FiniteSpecialisation.Joint.Fresh
