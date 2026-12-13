import FrontierResearch.Hidden.Choice

namespace F17.Hidden
open Tm F17.Stream Pure.Model Positions
open Tags (ap bot cb apBot closedVal)

theorem rawClosed (f) : (project f).bound 0 := by
  simp [project,Tm.bound]

theorem rawRecover (f) {x} (a : Closed x) :
    ap (Raw.value (project f)) (ap (Raw.value (wrap f)) x) = x :=
  Tags.sound (rawInverse f) Raw.valid (Raw.valid.pushD a)

/-- Erasing typing premises alone cannot refute injectivity or force
the constructor to send bottom to bottom. -/
theorem rawTest (f) :
    (∀ x y, Closed x → Closed y →
      ap (Raw.value (wrap f)) x = ap (Raw.value (wrap f)) y → x = y) ∧
    ap (Raw.value (wrap f)) bot ≠ bot := by
  constructor
  · intro x y a b e
    exact (rawRecover f a).symm.trans
      ((congrArg (ap (Raw.value (project f))) e).trans (rawRecover f b))
  · intro h
    have q := compute f cb bigClosed
    rw [h,apBot,apBot,ask,bigAp,bigAp,bigAp] at q
    exact show bot .ground from q.symm ▸ (show big .ground from trivial)

theorem rawProjectFails {f j r} (v : Ty.ok 1 f) (u : Has 0 [] j (sectionTy f))
    (w : Embeds 0 (M f) (arg f) (inst j (M f)) r) :
    ¬ Has 0 [] (project f) (.arr (M f) (arg f)) :=
  fun h => noDecoder u w ⟨argOk v,good v,wrapHas v,h,rawInverse f⟩

/-- A vacuous occurrence gives a typed projection for this very
constructor. The restriction on F in the negative result matters. -/
theorem constant {a} (v : Ty.ok 0 a) :
    Embeds 0 a (M a) (wrap a) (project a) := by
  have q := larger v
  have argEq : arg a = a := putClosed v _
  refine ⟨v,good q,by simpa only [argEq] using wrapHas q,?_,rawInverse a⟩
  apply Has.lam (good q)
  have w : Has 0 [M a] (var 0) (M a) := .var rfl
  have t := Has.inst w v
  simp [MIterator.body,MIterator.step,MIterator.stepBody,Ty.put,Ty.liftAt,putClosed (larger v),
    liftClosed v] at t
  rw [argEq]
  exact .app t (.gen (.lam ⟨Nat.zero_lt_succ _,larger v⟩ (.lam (larger v) (.var rfl))))

end F17.Hidden
