import FrontierResearch.Packing.Decode

/-! For each finite m, one and the same target suffices. -/
namespace F17.Packing
open Tm F17.Stream F17.Stream.Church

variable {r : Ty} (v : Ty.ok 0 r)
include v

/-- This is the only use of the tail law. The tail is observed
by the smaller encoder, which asks only for the first m numerals. -/
theorem recover (m) :
    Conv (lam (line r) (send r (m+1) (var 2) (args r)))
      (app (enc r m) (app (inst (var 1) (.var 0)) (var 0))) := by
  apply Conv.trans _ (Conv.eta (line r) _)
  apply Conv.lam
  apply Conv.trans (sendMore v m _ _)
  apply Conv.trans (.app (atNum v (gift r) (var 0) 0) .refl)
  apply Conv.trans (delivered v m)
  simp only [Tm.liftAt,still (encHas v m)]
  exact respects v m _ (tailPush v m _ _)

theorem embedding (m) : Embeds 0 (word r m) (storeTy r) (enc r m) (dec r m) := by
  induction m with
  | zero =>
    refine ⟨v,storeOk v,encHas v 0,decHas v 0,?_⟩
    apply Conv.trans (Conv.beta _ _ _)
    simp only [Tm.put,subst (dummyHas v)]
    exact empty r _ _
  | succ m ih =>
    refine ⟨wordOk v _,storeOk v,encHas v _,decHas v _,?_⟩
    apply Conv.trans (expose v m)
    apply Conv.trans _ (Conv.etaTy (var 0))
    apply Conv.gen
    apply Conv.trans _ (Conv.eta (.var 0) (inst (var 0) (.var 0)))
    apply Conv.lam
    exact (Conv.app .refl (recover v m)).trans (ih.atTerm _)

theorem unbounded (k : Nat) :
    ∃ m, k < total (word r m) ∧
      Embeds 0 (word r m) (storeTy r) (enc r m) (dec r m) := by
  exact ⟨k+1,by rw [(count v _).1]; omega,embedding v _⟩

end F17.Packing
