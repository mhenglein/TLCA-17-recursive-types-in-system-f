import FrontierResearch.SwappedModels.Pointer

/-! Both roots have exactly the same two children. The assignment
correspondence complements every bit of an address. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

open FiniteSpecialisation.Relative (T)

def ladder (t : Ty) (e : Tm) : Nat → Bool → Plan
  | 0, b => leaf b
  | n+1, b => branch n (ladder t e n) (atSide (value t e n) b)

theorem separates {t e d} (p : Embeds 0 (T t) t e d) (n) (b) :
    J n (ladder t e n b) t (value t e n) ↔ b = true := by
  induction n generalizing b with
  | zero => exact bitAt p.target _
  | succ n h =>
    rw [ladder,one p n _ b (valueClosed _ _ _) (nonempty p _),h]

def flip (p : Path) := p.map Bool.not
def swap (q : Tree) : Tree := fun p => q (flip p)
def exchange (σ : Assign) : Assign := fun i => swap (σ i)

theorem flipLen (p) : (flip p).length = p.length := List.length_map _
theorem twice (p) : flip (flip p) = p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change (!(!b)) :: flip (flip p) = _
    rw [Bool.not_not,ih]

theorem swapSwap (q) : swap (swap q) = q := funext fun p => congrArg q (twice p)
theorem reversible (σ) : exchange (exchange σ) = σ := funext fun _ => swapSwap _
theorem exchangeFront (q σ) : exchange (front q σ) = front (swap q) (exchange σ) := by
  funext i; cases i <;> rfl
theorem exchangeView (p σ) :
    exchange (view (flip p) σ) = view p (exchange σ) := by
  funext i q; simp [exchange,view,sub,swap,flip]

theorem swapPrivate (t e n b) :
    swap (ladder t e (n+1) b []) = ladder t e (n+1) (!b) [] := by
  funext p
  match p with
  | [] => rfl
  | [i] => cases b <;> cases i <;> rfl
  | _::_::_ => rfl

theorem swapChoice {t e n b x q} (h : choice (n+1) (ladder t e (n+1) b) x q) :
    choice (n+1) (ladder t e (n+1) (!b)) x (swap q) := by
  rcases h with h|⟨k,rfl⟩
  · exact .inl h
  exact .inr ⟨k,swapPrivate _ _ _ _⟩

theorem shared (t e n b c i p) :
    sub (i::p) (ladder t e (n+1) b) = sub (i::p) (ladder t e (n+1) c) := rfl

theorem endpoints (t e n b p) (h : List.length p ≤ n) :
    ∃ j, sub p (ladder t e n b) = ladder t e (n-p.length) j ∧
      sub (flip p) (ladder t e n (!b)) = ladder t e (n-p.length) (!j) := by
  induction p generalizing n b with
  | nil => exact ⟨b,rfl,rfl⟩
  | cons i p ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih n i (by simpa using h)

end F17.SwappedModels
