import FrontierResearch.ErasedArguments.Reduce

/-! On every short interval, reinterpret exactly the same parameters
at the levels in the interval. The input is any valid row in that
interpretation, including one that depends on all those levels. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)


theorem localId {w k ρ} (p : ready w k ρ) {ξ}
    (g : good ξ) (q : good ρ) (u r) {f} (c : valid f)
    {i} (l : i ≤ w.span) :
    runAt u k r ξ ρ f i = f i := by
  induction u generalizing k r ξ ρ f i with
  | var j => rw [runLeaf _ _ _ _ _ c]
  | all b h =>
    apply applyExt _ (runValid g q _ _ _ _) c
    intro x v
    rw [runAll _ _ _ _ _ c v]
    exact h (p.push _) (g.ext v) (q.ext c) r (actValid c _) l
  | arr a b h z =>
    by_cases d : on w r i
    · apply applyExt _ (runValid g q _ _ _ _) c
      intro x v
      have p' := (p.push f).push x
      have q' := (q.ext c).ext v
      rw [fire p g q _ _ _ c v d,z p' g q' r (actValid c _) l]
      apply actSame (n := i+1) (fun _ _ => rfl) _ _ (Nat.lt_succ_self _)
      intro j hj
      have d' : on w (r+1) j := by
        unfold on at d ⊢
        rw [Nat.mul_add,Nat.mul_one]
        omega
      rw [keep,if_pos d',h p' g q' _ v (by omega)]
    exact off p g q _ _ _ c d

theorem interval (m n o t) {x} (c : valid x) :
    same (m+1) (alter ⟨m,n,o⟩ t x) x :=
  fun _ l => localId (readyArgs _) clean (argsGood _) _ _ c (Nat.le_of_lt_succ l)

theorem uniform {t} (o : Ty.ok 0 t) (W n w) :
    pass n W (.arr t t) init (val (trim t 0 0) empty (args w)) :=
  typed (program o) clean (argsGood _) (allowedInit _ _) (paramsPass _ _ _)

theorem preserves {t} (o : Ty.ok 0 t) {x} (c : valid x) {W n} (p : pass n W t init x)
    (w) : pass n W t init (alter w t x) :=
  applyAt (uniform o W n w) c p

end F17.ErasedArguments
