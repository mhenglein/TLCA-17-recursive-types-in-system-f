import FrontierResearch.ProperSubtree.Policy

/-! The tag of the answer type need not be the default tag. In particular
O may be a component with a restricted policy. See Diagonal.Loop. -/
namespace F17.ProperSubtree
open Pure.Model Diagonal
open F17.Stream hiding code
open Tags (ap bot cb cp closedAp initial extendAt)
open Fibre (hi)
open Interaction (recursion)

def invoke (n c r t) := ap (ap (raw n r) (code t)) (probe n (start n c))

theorem equation {n c r} (o : n.ok 0) (h : Algebra.Law n c r) (t : Ty) :
    ap (invoke n c r t) (start n c) = grow (ap (invoke n c r t) (start n c)) := by
  let w := start n c
  let g := probe n w
  let ξ := push (code t) (coded (base n))
  let ρ := push bot (push g Raw.empty)
  have vg : Closed g := probeClosed n _
  have ct : Closed (code t) := cp _
  have e := sound h ((valid (base n)).pushD ct) ((Raw.valid.pushD vg).pushD cb)
  have lift (m) : val (Algebra.under m) ξ ρ = raw n m := by
    unfold Algebra.under raw ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have k : val (Algebra.foldAt r) ξ ρ = invoke n c r t := by
    simp only [Algebra.foldAt,val,lift]; rfl
  have tn : tag (n.liftAt 0) ξ = code n := by
    rw [show ξ = insert 0 (code t) (coded (base n)) from (insert_zero _ _).symm,tagUp,
      packed (legalBase _),literal o]
  let idv := Tags.absD (fun x => x)
  have ci : Closed idv := Tags.closedAbs Tags.Boundary.finId (fun _ x => x)
  have idEq : val (.inst ident (n.liftAt 0)) ξ ρ = idv := by
    rw [val,tn]
    exact Tags.eval (Tags.constFin idv) (cp _)
  have onId : fire n (code n) idv := by
    refine ⟨Ent.refl,?_⟩
    unfold idv
    rw [Tags.eval Tags.Boundary.finId (show Closed hi from cp _)]
    exact Ent.refl
  have cr : Closed (invoke n c r t) := closedAp (closedAp (closedRaw _ _) _) _
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) bot) =
    ap (ap (ap (ap g (tag (n.liftAt 0) ξ)) (val (.inst ident (n.liftAt 0)) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) bot at e
  rw [k,lift,tn,idEq,run n w (show Closed (code n) from cp _) ci cr cb,success onId] at e
  exact e

theorem accessible {W n c r f t σ} (o : Ty.ok 0 n) (y : Ty.ok 0 t) (d : t ≠ n)
    (free : ∀ q, W t q) (a : holds (add W n (start n c)) n initial (start n c))
    (p : holds (add W n (start n c)) (recursion n f) σ (raw n r)) :
    answer.holds (ap (invoke n c r t) (start n c)) := by
  let w := start n c
  let V := add W n w
  have spare (q) : V t q := ⟨free _,fun e => False.elim (d e)⟩
  apply p t y answer (spare _) (probe n w) (probeClosed n w) _ w (closedAp (closedRaw n c) _)
  · rw [weaken,fixed o _ σ initial]; exact a
  intro i _ q g j hj u v hv z x hx _
  rw [run _ _ (show Closed (code i) from cp _) hj hv hx]
  change answer.holds (output n w (code i) j v)
  by_cases e : fire n (code i) j
  · rw [success e]
    apply builds
    apply z w (closedAp (closedRaw n c) _)
    rcases g.2 ((hit i n).mp e.1) with k|k
    · exact k
    have high : ap j hi = hi :=
      funext fun b => propext ⟨fun _ => Square.greatest b,fun z => closedAp hj hi z e.2⟩
    have m := u hi (cp _) k
    rw [high,weaken,weaken,fixed o _ σ initial] at m
    exact False.elim (rejects y (spare _) n m)
  · rw [silent e]
    exact answer.base

theorem Ready.noRule {s W n c r a f t} (k : Ready s W n) (o : n.ok 0)
    (g : check true n) (y : Ty.ok 0 t) (d : t ≠ n) (free : ∀ q, W t q)
    (p : Has 0 [] c (.arr a n)) (z : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r := by
  have w := k.constructorPasses o g p
  obtain ⟨q,u⟩ := k.defaultTag
  have b : add W n (start n c) (other n) q := ⟨u,fun e => False.elim ((differs n).2 e)⟩
  have v := typed (k.complete o (distinct p) w) b z
  exact fun h => noFix (accessible o y d free w v) (equation o h t)

end F17.ProperSubtree
