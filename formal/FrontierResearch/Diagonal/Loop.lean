import FrontierResearch.Diagonal.Test

/-! At the precise carrier tag and the actual identity the step fires.
The typing argument uses the map into N and the recursive function. -/
namespace F17.Diagonal
open Pure.Model F17.Stream
open Fibre (hi)
open Tags (ap bot cb cp closedAp initial extendAt)
open Interaction (recursion)

def call (n c r) :=
  ap (ap (raw n r) (code (other n))) (probe n (start n c))

theorem canCall {n w} {q : Tags.Can} {i j} (a : guard n w i q) (b : fire n (code i) j)
    (h : Closed j) (g : ∀ x, Closed x → q.holds x → holds (guard n w) n initial (ap j x)) :
    q.holds w := by
  rcases a ((hit i n).mp b.1) with y | y
  · exact y
  have l : ap j hi = hi := by
    funext t
    exact propext ⟨fun _ => Square.greatest t,fun u => closedAp h hi u b.2⟩
  have k := g hi (cp _) y
  rw [l] at k
  exact False.elim (rejects (W := guard n w) (differs n).1
    (fun e => False.elim ((differs n).2 e)) n k)

theorem available {n f c r} (a : admissible n (start n c))
    (p : holds (guard n (start n c)) (recursion n f) initial (raw n r)) :
    answer.holds (ap (call n c r) (start n c)) := by
  let w := start n c
  apply p (other n) (differs n).1 answer (fun e => False.elim ((differs n).2 e))
    (probe n w) (probeClosed n w) _ w (closedAp (closedRaw n c) _)
  · rw [weaken]; exact a
  intro i _ q d j hj u v hv z x hx _
  rw [run _ _ (show Closed (code i) from cp _) hj hv hx]
  change answer.holds (output n w (code i) j v)
  by_cases e : fire n (code i) j
  · rw [success e]
    apply builds
    apply z w (closedAp (closedRaw n c) _)
    apply canCall d e hj
    intro b k t
    have m := u b k t
    rw [weaken,weaken] at m
    exact m
  · rw [silent e]
    exact answer.base

theorem loops {n c r} (o : n.ok 0) (h : Algebra.Law n c r) :
    ap (call n c r) (start n c) = grow (ap (call n c r) (start n c)) := by
  let w := start n c
  let g := probe n w
  let t := code (other n)
  let ξ := push t (coded (base n))
  let ρ := push bot (push g Raw.empty)
  have vg : Closed g := probeClosed n _
  have ct : Closed t := cp _
  have e := sound h ((valid (base n)).pushD ct) ((Raw.valid.pushD vg).pushD cb)
  have lift (m) : val (Algebra.under m) ξ ρ = raw n m := by
    unfold Algebra.under raw ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have k : val (Algebra.foldAt r) ξ ρ = call n c r := by
    simp only [Algebra.foldAt,val,lift]; rfl
  have tn : tag (n.liftAt 0) ξ = code n := by
    rw [show ξ = insert 0 t (coded (base n)) from (insert_zero _ _).symm,tagUp,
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
  have cr : Closed (call n c r) := closedAp (closedAp (closedRaw _ _) _) _
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) bot) =
    ap (ap (ap (ap g (tag (n.liftAt 0) ξ)) (val (.inst ident (n.liftAt 0)) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) bot at e
  rw [k,lift,tn,idEq,run n w (show Closed (code n) from cp _) ci cr cb,success onId] at e
  exact e

theorem forced {n c r a f} (o : n.ok 0) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (recursion n f)) (h : Algebra.Law n c r)
    (s : admissible n (start n c)) : atSite n true r := by
  apply Classical.byContradiction
  intro t
  exact noFix (available s (passes o (distinct p) (fun _ => s) v t)) (loops o h)

theorem necessary {n c r a f} (o : n.ok 0) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (recursion n f)) (h : Algebra.Law n c r) :
    atSite n false c ∨ atSite n true r :=
  (Classical.em _).imp_right (fun t => forced o p v h (accepted o p t))

end F17.Diagonal
