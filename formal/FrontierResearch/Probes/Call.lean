import FrontierResearch.Probes.Step

/-! Test each spike at its own tag. The identity returns the
whole spike. A passing map cannot do this on a domain member. -/
namespace F17.Probes
open Pure.Model
open F17.Stream hiding code
open Diagonal
open Fibre (hi)
open Tags (ap bot cb cp closedAp initial extendAt)
open Interaction (recursion)

def result (n c r) :=
  ap (ap (raw n r) (code (other n))) (step n (tests n c) (start n c))

theorem impossibleHit {b c w i j} (v : i ∈ tests (.all b) c) (a : seen j i) (h : Closed j)
    (p : holds (big (.all b) w (tests (.all b) c)) (.all b) initial (ap j (spike i))) :
    False := by
  obtain ⟨o,_,_,u,_⟩ := properties v
  have k := p i o Tags.tiny (fun e => False.elim (u e))
  have high : ap (ap j (spike i)) (code i) = hi :=
    funext fun t => propext ⟨fun _ => Square.greatest t,fun z => closedAp (closedAp h _) _ z a⟩
  rw [high,Tags.same] at k
  exact rejects (W := big (.all b) w (tests (.all b) c)) o
    (fun e => False.elim (u e)) _ k

theorem accessible {b c r f} (z : holds (big (.all b) (start (.all b) c) (tests (.all b) c))
    (.all b) initial (start (.all b) c))
    (p : holds (big (.all b) (start (.all b) c) (tests (.all b) c))
      (recursion (.all b) f) initial (raw (.all b) r)) :
    answer.holds (ap (result (.all b) c r) (start (.all b) c)) := by
  let n := Ty.all b
  let w := start n c
  apply p (other n) (differs n).1 answer (fun e => False.elim ((differs n).2 e))
    (step n (tests n c) w) (closedStep _ _ _) _ w (closedAp (closedRaw n c) _)
  · rw [weaken]; exact z
  intro i _ q d j hj u v hv h x hx _
  rw [Probes.run _ _ _ (show Closed (code i) from cp _) hj hv hx]
  change answer.holds (gate n (tests n c) w (code i) j v)
  by_cases e : fires n (tests n c) (code i) j
  · rw [Probes.success e]
    rcases d ((hit _ _).mp e.1) with k|⟨l,y,k⟩
    · exact builds (h w (closedAp (closedRaw n c) _) k)
    · have m := u (spike l) (cp _) k
      rw [weaken,weaken] at m
      exact False.elim (impossibleHit y (e.2 _ y) hj m)
  · rw [Probes.silent e]
    exact answer.base

theorem self {n c r} (o : n.ok 0) (h : Algebra.Law n c r) :
    ap (result n c r) (start n c) = grow (ap (result n c r) (start n c)) := by
  let w := start n c
  let g := step n (tests n c) w
  let t := code (other n)
  let ξ := push t (coded (base n))
  let ρ := push bot (push g Raw.empty)
  have vg : Closed g := closedStep _ _ _
  have ct : Closed t := cp _
  have e := sound h ((valid (base n)).pushD ct) ((Raw.valid.pushD vg).pushD cb)
  have lift (m) : val (Algebra.under m) ξ ρ = raw n m := by
    unfold Algebra.under raw ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have k : val (Algebra.foldAt r) ξ ρ = result n c r := by
    simp only [Algebra.foldAt,val,lift]; rfl
  have tn : tag (n.liftAt 0) ξ = code n := by
    rw [show ξ = insert 0 t (coded (base n)) from (insert_zero _ _).symm,tagUp,
      packed (legalBase _),literal o]
  let idv := Tags.absD (fun x => x)
  have ci : Closed idv := Tags.closedAbs Tags.Boundary.finId (fun _ x => x)
  have idEq : val (.inst ident (n.liftAt 0)) ξ ρ = idv := by
    rw [val,tn]
    exact Tags.eval (Tags.constFin idv) (cp _)
  have onId : fires n (tests n c) (code n) idv := by
    refine ⟨Ent.refl,?_⟩
    intro i _
    unfold seen idv
    rw [Tags.eval Tags.Boundary.finId (show Closed (spike i) from cp _),onTag]
    exact Ent.refl
  have cr : Closed (result n c r) := closedAp (closedAp (closedRaw _ _) _) _
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) bot) =
    ap (ap (ap (ap g (tag (n.liftAt 0) ξ)) (val (.inst ident (n.liftAt 0)) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) bot at e
  rw [k,lift,tn,idEq,Probes.run n _ w (show Closed (code n) from cp _) ci cr cb,Probes.success onId] at e
  exact e

end F17.Probes
