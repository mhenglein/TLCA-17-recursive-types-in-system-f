import FrontierResearch.SelectorReader.Probe

/-! The same full open law as ProperSubtree.Law. Only the equation
forces the fixed point. Typing and the guard give membership separately. -/
namespace F17.SelectorReader
open Pure.Model
open F17.Stream hiding code
open Tags (ap bot cb cp point closedAp)
open Interaction (recursion)
open Diagonal (check literal)
open ProperSubtree (covers)

def invoke {n} (k : Keys n) (c r) := ap (ap (raw k.a r) (code k.a)) (probe k (start k.a c))

theorem equation {n c r} (k : Keys n) (o : n.ok 0) (h : Algebra.Law n c r) :
    ap (invoke k c r) (start k.a c) = grow (ap (invoke k c r) (start k.a c)) := by
  let w := start k.a c
  let g := probe k w
  let ξ := push (code k.a) (coded (fun _ => k.a))
  let ρ := push bot (push g Raw.empty)
  have vg : Closed g := probeClosed k _
  have ct : Closed (code k.a) := cp _
  have e := sound h ((valid (fun _ => k.a)).pushD ct) ((Raw.valid.pushD vg).pushD cb)
  have lift (m) : val (Algebra.under m) ξ ρ = raw k.a m := by
    unfold Algebra.under raw ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have recEq : val (Algebra.foldAt r) ξ ρ = invoke k c r := by
    simp only [Algebra.foldAt,val,lift]; rfl
  have tn : tag (n.liftAt 0) ξ = code n := by
    rw [show ξ = insert 0 (code k.a) (coded (fun _ => k.a)) from (insert_zero _ _).symm,
      tagUp,packed (fun _ => k.okA),literal o]
  let idv := Tags.absD (fun x => x)
  have ci : Closed idv := Tags.closedAbs Tags.Boundary.finId (fun _ x => x)
  have idEq : val (.inst ident (n.liftAt 0)) ξ ρ = idv := by
    rw [val,tn]
    exact Tags.eval (Tags.constFin idv) (cp _)
  have det (z) : detect idv z := by
    unfold detect idv
    rw [Tags.eval Tags.Boundary.finId (show Closed (point z) from cp _)]
    exact Ent.refl
  have onId : fire k (code n) idv := ⟨Ent.refl,det _,det _⟩
  have cr : Closed (invoke k c r) := closedAp (closedAp (closedRaw _ _) _) _
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) bot) =
    ap (ap (ap (ap g (tag (n.liftAt 0) ξ)) (val (.inst ident (n.liftAt 0)) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) bot at e
  rw [recEq,lift,tn,idEq,run k w (show Closed (code n) from cp _) ci cr cb,success onId] at e
  exact e

theorem accessible {n c r f σ} {k : Keys n} (o : Ty.ok 0 n)
    (a : holds (after k (start k.a c)) n initial (start k.a c))
    (p : holds (after k (start k.a c)) (recursion n f) σ (raw k.a r)) :
    answer.holds (ap (invoke k c r) (start k.a c)) := by
  let w := start k.a c
  let V := after k w
  have qA : V k.a small := admitted k.freeA k.neA smallGood
  have qB : V k.b small := admitted k.freeB k.neB smallGood
  apply p k.a k.okA answer (admitted k.freeA k.neA goodAnswer)
    (probe k w) (probeClosed k w) _ w (closedAp (closedRaw _ _) _)
  · rw [weaken,fixed o _ σ initial]; exact a
  intro i _ q g j hj u v hv z x hx _
  rw [run _ _ (show Closed (code i) from cp _) hj hv hx]
  change answer.holds (output k w (code i) j v)
  by_cases e : fire k (code i) j
  · rw [success e]
    apply builds
    apply z w (closedAp (closedRaw _ _) _)
    rcases g.2 ((hit i n).mp e.1) with h|h|h
    · exact h
    · have m := u _ (cp _) h
      rw [weaken,weaken,fixed o _ σ initial] at m
      exact False.elim (rejectTrap k.okA qA n m e.2.1)
    have m := u _ (cp _) h
    rw [weaken,weaken,fixed o _ σ initial] at m
    exact False.elim (rejectTrap k.okB qB n m e.2.2)
  · rw [silent e]
    exact answer.base

theorem noRule {n c r a f} (o : Ty.ok 0 n) (g : check true n)
    (z : covers scope true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r := by
  by_cases d : Free n
  · obtain ⟨k⟩ := keys n
    obtain ⟨_,t,u⟩ := policies k d o g z p
    have b := typed u k.okA (admitted k.freeA k.neA smallGood) v
    exact fun h => noFix (accessible o t b) (equation k o h)
  apply SelectorArrows.noRule o g _ p v
  simp only [Free,not_and,Classical.not_not] at d
  by_cases i : n = I
  · subst n; simp [I,covers,Ty.ok]
  rw [d i]
  simp [B,I,covers,Ty.ok]
  exact ⟨.atom 1,rfl⟩

end F17.SelectorReader
