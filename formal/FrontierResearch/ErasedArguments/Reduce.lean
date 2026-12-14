import FrontierResearch.ErasedArguments.Switch

/-! Reduction rules for the actual open term. No extensionality
assumption on typed terms is needed. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)


def runAt (u k r ξ ρ f) := act (val (trim u k r) ξ ρ) f
def alter (w t f) := runAt t 0 0 empty (args w) f

theorem runValid {ξ ρ} (g : good ξ) (q : good ρ) (u k r f) :
    valid (runAt u k r ξ ρ f) := actValid (validVal _ g q) f

theorem runLeaf (j k r ξ ρ) {f} (c : valid f) :
    runAt (.var j) k r ξ ρ f = f := by
  rw [runAt,trim,lam _ _ _ _ c]
  rfl

theorem runAll (u k r ξ ρ) {f x} (c : valid f) (v : valid x) :
    act (runAt (.all u) k r ξ ρ f) x =
    runAt u (k+1) r (front x ξ) (front f ρ) (act f x) := by
  rw [runAt,trim,lam _ _ _ _ c,SwappedModels.gen _ _ _ v]
  rfl

def keep (w : Window) (r : Nat) (x : Row) : Row :=
  fun j => if on w r j then x j else bot

theorem off {w k ρ} (p : ready w k ρ) {ξ}
    (g : good ξ) (q : good ρ) (a b r) {f} (c : valid f)
    {i} (l : ¬ on w r i) :
    runAt (.arr a b) k r ξ ρ f i = f i := by
  rw [runAt,trim,lam _ _ _ _ c,picked (p.push f) g (q.ext c),if_neg l]
  rfl

theorem fire {w k ρ} (p : ready w k ρ) {ξ}
    (g : good ξ) (q : good ρ) (a b r) {f x} (c : valid f)
    (v : valid x) {i} (l : on w r i) :
    act (runAt (.arr a b) k r ξ ρ f) x i =
    runAt b (k+2) r ξ (front x (front f ρ))
      (act f (keep w (r+1) (runAt a (k+2) (r+1) ξ (front x (front f ρ)) x))) i := by
  have a1 := (p.push f).push x
  have eq : val (choose (k+2) (r+1) a (.app (trim a (k+2) (r+1)) (.var 0))
      (.inst (.var (k+2)) a)) ξ (front x (front f ρ)) =
      keep w (r+1) (runAt a (k+2) (r+1) ξ (front x (front f ρ)) x) := by
    funext j
    rw [picked a1 g ((q.ext c).ext v),atBottom a1]
    rfl
  rw [act]
  rw [runAt,trim,lam _ _ _ _ c,picked (p.push f) g (q.ext c),if_pos l]
  change act (val (.lam a _) ξ (front f ρ)) x i = _
  rw [lam _ _ _ _ v,val,val,eq]
  rfl

theorem applyExt {f z} (i : Nat) (u : valid f) (v : valid z)
    (h : ∀ x, valid x → act f x i = act z x i) : f i = z i := by
  have a := congrFun (etaR u) i
  have b := congrFun (etaR v) i
  exact a.symm.trans ((bindEq h (i+1)).trans b)

theorem keepValid {x} (v : valid x) (w r) : valid (keep w r x) := by
  intro i
  unfold keep
  split
  · exact v i
  exact cb

end F17.ErasedArguments
