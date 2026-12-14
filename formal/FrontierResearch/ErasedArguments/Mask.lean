import FrontierResearch.ErasedArguments.Change

/-! A convenient form of a recursive argument in the reduction
equations. Keep the coordinates above the current threshold. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)


def mask (w r t f) := keep w r (runAt t 0 r empty (args w) f)

theorem masked (w r t x) : valid (mask w r t x) :=
  keepValid (runValid clean (argsGood _) _ _ _ _) _ _

theorem keepAct (w r f x) : act (keep w r f) x = keep w r (act f x) := by
  funext i
  unfold act keep
  split
  · rfl
  exact feedBot _ _

theorem extR {u v} (p : valid u) (q : valid v)
    (h : ∀ x, valid x → act u x = act v x) : u = v :=
  funext fun i => applyExt i p q fun x cx => congrFun (h x cx) i

theorem independent {w k ρ} (p : ready w k ρ) {ξ}
    (g : good ξ) (q : good ρ) (u r) {f} (c : valid f) :
    runAt u k r ξ ρ f = runAt u 0 r empty (args w) f := by
  induction u generalizing k r ξ ρ f with
  | var j => rw [runLeaf _ _ _ _ _ c,runLeaf _ _ _ _ _ c]
  | all b h =>
    apply extR (runValid g q _ _ _ _) (runValid clean (argsGood _) _ _ _ _)
    intro x v
    rw [runAll _ _ _ _ _ c v,runAll _ _ _ _ _ c v,
      h (p.push _) (g.ext v) (q.ext c) _ (actValid c _),
      h ((readyArgs _).push _) (clean.ext v) ((argsGood _).ext c) _ (actValid c _)]
  | arr a b h z =>
    funext i
    by_cases d : on w r i
    · apply applyExt _ (runValid g q _ _ _ _) (runValid clean (argsGood _) _ _ _ _)
      intro x v
      rw [fire p g q _ _ _ c v d,fire (readyArgs w) clean (argsGood _) _ _ _ c v d,
        h ((p.push _).push _) g ((q.ext c).ext v) _ v,
        h (((readyArgs w).push _).push _) clean (((argsGood w).ext c).ext v) _ v,
        z ((p.push _).push _) g ((q.ext c).ext v) _ (actValid c _),
        z (((readyArgs w).push _).push _) clean (((argsGood w).ext c).ext v) _ (actValid c _)]
    rw [off p g q _ _ _ c d,off (readyArgs w) clean (argsGood _) _ _ _ c d]

theorem maskV (w r i) {f} (c : valid f) :
    mask w r (.var i) f = keep w r f := by rw [mask,runLeaf _ _ _ _ _ c]

theorem maskAll (w r b) {f x} (c : valid f) (v : valid x) :
    act (mask w r (.all b) f) x = mask w r b (act f x) := by
  rw [mask,keepAct,runAll _ _ _ _ _ c v,
    independent ((readyArgs w).push _) (clean.ext v) ((argsGood w).ext c) _ _ (actValid c _)]
  rfl

theorem maskArr (w r a b) {f x} (c : valid f) (v : valid x) :
    act (mask w r (.arr a b) f) x = mask w r b (act f (mask w (r+1) a x)) := by
  rw [mask,keepAct,mask]
  funext i
  simp only [keep]
  split
  · rename_i l
    rw [fire (readyArgs w) clean (argsGood w) _ _ _ c v l,
      independent (((readyArgs w).push _).push _) clean (((argsGood w).ext c).ext v) _ _ v,
      independent (((readyArgs w).push _).push _) clean (((argsGood w).ext c).ext v)
        _ _ (actValid c _)]
    rfl
  rfl

theorem twiceMasked (w r t) {f} (c : valid f) :
    mask w r t (mask w r t f) = mask w r t f := by
  induction t generalizing f r with
  | var i =>
    rw [maskV _ _ _ (masked _ _ _ _),maskV _ _ _ c]
    funext i
    unfold keep
    split <;> rfl
  | all b h =>
    apply extR (masked _ _ _ _) (masked _ _ _ _)
    intro x v
    rw [maskAll _ _ _ (masked _ _ _ _) v,maskAll _ _ _ c v,h _ (actValid c _)]
  | arr a b h z =>
    apply extR (masked _ _ _ _) (masked _ _ _ _)
    intro x v
    rw [maskArr _ _ _ _ (masked _ _ _ _) v,maskArr _ _ _ _ c (masked _ _ _ _),h _ v,
      z _ (actValid c _),maskArr _ _ _ _ c v]

end F17.ErasedArguments
