import FrontierResearch.Diagonal.Sites

/-! A raw step tests the type and the map before calling the recursive
argument. The guard needs only two finite observations. -/
namespace F17.Diagonal
open Pure.Model Height
open Tags (ap bot cb cp absD closedAbs closedAp constFin eval codes allTags)
open Tags.Boundary (finId)
open Fibre (hi)

def grow (x : D) := node (absD (fun _ => absD (fun _ => x)))

theorem child (x i) {b} (h : Closed b) :
    see codes (field (grow x)) i b = x := by
  rw [grow,project,see,eval (constFin _) (codes.valid i),eval (constFin _) h]

abbrev answer := trees codes allTags

theorem builds {x} (h : answer.holds x) : answer.holds (grow x) := by
  apply build
  intro i _ b v
  rw [see,eval (constFin _) (codes.valid i),eval (constFin _) v]
  exact h

theorem noFix {x} (h : answer.holds x) (e : x = grow x) : False := by
  apply noSelf (s := edge codes allTags) h
  refine ⟨e.symm ▸ mark _,0,trivial,bot,cb,?_⟩
  have k := child x 0 cb
  rw [← e] at k
  rw [k]
  exact .refl _

def fire (n : Ty) (t j : D) := t (key n) ∧ ap j hi .ground

def output (n : Ty) (w t j u : D) : D :=
  fun a => fire n t j ∧ grow (ap u w) a

def ask (n w t j) := absD (fun u => absD (fun _ => output n w t j u))
def probe (n w) := absD (fun t => absD (ask n w t))

theorem finite (n w) {t j u : D → D} (a : Tags.Fin t) (b : Tags.Fin j) (c : Tags.Fin u) :
    Tags.Fin (fun x => output n w (t x) (j x) (u x)) := by
  have k : Tags.Fin (fun x => grow (ap (u x) w)) :=
    Halving.packFin (constFin hi) (fun x z => Tags.finAp c (constFin w) x (cod (cod z)))
  exact fun x z => both (both (a x _) (Tags.finAp b (constFin hi) x _)) (k x z)

theorem outer (n w) : Tags.Fin (fun t => absD (ask n w t)) :=
  fun x a => finite n w finId (constFin (hull (dom a))) (constFin (hull (dom (cod a))))
    x (cod (cod (cod a)))

theorem middle (n w t) : Tags.Fin (ask n w t) :=
  fun x a => finite n w (constFin t) finId (constFin (hull (dom a))) x (cod (cod a))

theorem inner (n w t j) : Tags.Fin (fun u => absD (fun _ => output n w t j u)) :=
  fun x a => finite n w (constFin t) (constFin j) finId x (cod a)

theorem probeClosed (n w) : Closed (probe n w) := by
  apply closedAbs (outer _ _)
  intro t _
  apply closedAbs (middle _ _ _)
  intro j _
  apply closedAbs (inner _ _ _ _)
  intro u h
  apply closedAbs (constFin _)
  intro p _
  have g : Closed (grow (ap u w)) :=
    Halving.packClosed (cp _) (closedAbs (constFin _) (fun _ _ =>
      closedAbs (constFin _) (fun _ _ => closedAp h w)))
  exact fun _ _ e a => ⟨a.1,g e a.2⟩

theorem run (n w) {t j u p} (a : Closed t) (b : Closed j) (c : Closed u) (d : Closed p) :
    ap (ap (ap (ap (probe n w) t) j) u) p = output n w t j u := by
  rw [probe,eval (outer _ _) a,eval (middle _ _ _) b,ask,eval (inner _ _ _ _) c,
    eval (constFin _) d]

theorem success {n t j} (a : fire n t j) (w u) :
    output n w t j u = grow (ap u w) := by
  funext b; exact propext ⟨And.right,fun h => ⟨a,h⟩⟩

theorem silent {n t j} (a : ¬ fire n t j) (w u) :
    output n w t j u = bot := by
  funext b; exact propext ⟨fun h => a h.1,fun h => False.elim h⟩

end F17.Diagonal
