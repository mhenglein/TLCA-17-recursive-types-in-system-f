import FrontierResearch.Height.Bound
import FrontierResearch.Hidden.Control

/-! The shape argument of a step need never be used. The input
bottom belongs to every candidate for the hidden type. -/
namespace F17.Interaction
open Tm Pure.Model Tags F17.Height F17.Stream

/-- f represents F(X) under Y and X, with X at index zero. -/
def recursion (n f : Ty) : Ty :=
  .all (.arr (.all (.arr (.arr (.var 0) ((n.liftAt 0).liftAt 0))
    (.arr (.arr (.var 0) (.var 1)) (.arr f (.var 1)))))
    (.arr (n.liftAt 0) (.var 0)))

def ask (r : D) := absD (fun _ => finish r bot)
def loop := absD (fun _ => absD (fun _ => absD ask))

theorem finite : Tags.Fin ask :=
  fun x t => Halving.packFin (constFin Fibre.hi)
    (branchFin Tags.Boundary.finId (constFin bot)) x (cod t)

theorem closedLoop : Closed loop :=
  closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ =>
    closedAbs finite (fun _ h => closedAbs (constFin _) (fun _ _ =>
      Halving.packClosed (cp _) (branchClosed h bot)))))

theorem run {t j r p} (a : Closed t) (b : Closed j) (d : Closed r) (e : Closed p) :
    ap (ap (ap (ap loop t) j) r) p = node (branches r bot) := by
  rw [loop,eval (constFin _) a,eval (constFin _) b,eval finite d,
    ask,eval (constFin _) e]
  rfl

theorem live {n f c r} (hr : Has 0 [] r (recursion n f))
    (law : Algebra.Law n c r) : ap (Raw.value c) bot ≠ bot := by
  let R := ap (ap (Raw.value r) bot) loop
  have cr : Closed R := closedAp (closedAp (closedVal r Raw.valid Raw.valid) _) _
  have typing := fundamental (z := codes) (W := allTags) (σ := initial) hr
    trivial Raw.valid Raw.valid (fun _ => ⟨0,trivial,rfl⟩) (by intro i u h; simp at h)
  have acc : Acc (edge codes allTags) (ap R bot) := by
    apply typing 0 trivial (trees codes allTags) loop closedLoop _ bot cb
    · exact basic _ _ _ _
    intro i _ s j cj _ u cu hu p cp _
    rw [run (codes.valid i) cj cu cp]
    apply build
    intro k _ a ca
    rw [atBranch _ _ _ _ ca,show see codes bot k a = bot by simp [see]]
    exact hu bot cb s.base
  have eq := sound law (Raw.valid.pushD cb) ((Raw.valid.pushD closedLoop).pushD cb)
  have lift (m) : val (Algebra.under m) (push bot Raw.empty)
      (push bot (push loop Raw.empty)) = Raw.value m := by
    unfold Algebra.under Raw.value
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have call : val (Algebra.foldAt r) (push bot Raw.empty)
      (push bot (push loop Raw.empty)) = R := by
    simp only [Algebra.foldAt,val,lift]
    rfl
  let a := n.liftAt 0
  let ξ := push bot Raw.empty
  let ρ := push bot (push loop Raw.empty)
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) bot) =
    ap (ap (ap (ap loop (tag a ξ)) (val (inst ident a) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) bot at eq
  intro h
  rw [call,lift,h,run (closedTag a (Raw.valid.pushD cb))
    (closedVal _ (Raw.valid.pushD cb) ((Raw.valid.pushD closedLoop).pushD cb)) cr cb] at eq
  apply noSelf acc
  refine ⟨?_,0,trivial,bot,cb,?_⟩
  · rw [eq]; exact mark _
  · rw [congrArg field eq,project,atBranch _ _ _ _ cb,show see codes bot 0 bot = bot by simp [see]]
    exact .refl _

end F17.Interaction
