import FrontierResearch.Probes.Mixed

namespace F17.Probes.Mixed
open Pure.Model Diagonal
open Tags (initial extendAt ap cp cb closedAp closedAbs absD eval constFin finAp bot tiny)
open Tags.Boundary (finId)

def w := start N C
theorem cw : Closed w := closedAp (closedRaw N C) bot

/-- Reorder the supplied lookup. At x and the tag of i, ask for x at i
using the empty default. -/
def flip (z) := absD (fun x => absD (fun t => ap (ap (ap z t) bot) x))

theorem flipFin {z} (h : Tags.Fin z) : Tags.Fin (fun y => flip (z y)) :=
  fun x a => finAp (finAp (finAp h (constFin (hull (dom (cod a))))) (constFin bot))
    (constFin (hull (dom a))) x (cod (cod a))

theorem flipped {z x t} (a : Closed x) (b : Closed t) :
    ap (ap (flip z) x) t = ap (ap (ap z t) bot) x := by
  have k : Tags.Fin (fun v => absD (fun s => ap (ap (ap z s) bot) v)) :=
    fun y u => finAp (constFin (ap (ap z (hull (dom u))) bot)) finId y (cod u)
  rw [flip,eval k a,eval (finAp (finAp (finAp (constFin _) finId) (constFin _)) (constFin _)) b]

def handler (l) := absD (fun t => absD (fun z => stage N l w t (flip z)))

theorem ho (l) : Tags.Fin (fun t => absD (fun z => stage N l w t (flip z))) :=
  fun x a => gateFin N l w finId (constFin (flip (hull (dom a)))) (constFin (hull (dom (cod a))))
    x (cod (cod (cod a)))

theorem hm (l t) : Tags.Fin (fun z => stage N l w t (flip z)) :=
  fun x a => gateFin N l w (constFin t) (flipFin finId) (constFin (hull (dom a))) x (cod (cod a))

theorem ch (l) : Closed (handler l) := by
  apply closedAbs (ho _)
  intro t _
  apply closedAbs (hm _ _)
  intro z _
  apply closedAbs (Probes.inner _ _ _ _ _)
  intro u h
  apply closedAbs (constFin _)
  intro p _
  have g : Closed (grow (ap u w)) :=
    Halving.packClosed (cp _) (closedAbs (constFin _) (fun _ _ =>
      closedAbs (constFin _) (fun _ _ => closedAp h w)))
  exact fun _ _ e a => ⟨a.1,g e a.2⟩

theorem invoke (l) {i : Ty} {z u p} (a : Closed z) (b : Closed u) (d : Closed p) :
    ap (ap (ap (ap (handler l) (code i)) z) u) p = gate N l w (code i) (flip z) u := by
  rw [handler,eval (ho _) (show Closed (code i) from cp _),eval (hm _ _) a,stage,
    eval (Probes.inner _ _ _ _ _) b,eval (constFin _) d]

def good (l : List Ty) := ∀ i ∈ l, Ty.ok 0 i ∧ i ≠ N

theorem passes {l} (g : good l) :
    holds (big N w l) K (extendAt 0 answer initial) (handler l) := by
  intro i _ q d z hz lz u hu lu p hp _
  rw [invoke _ hz hu hp]
  change answer.holds (gate N l w (code i) (flip z) u)
  by_cases e : fires N l (code i) (flip z)
  · rw [Probes.success e]
    rcases d ((hit i N).mp e.1) with m|⟨j,v,m⟩
    · exact builds (lu w cw m)
    · have jh : ap (ap (ap z (code j)) bot) (spike j) = bot :=
        lz j (g j v).1 tiny (fun h => False.elim ((g j v).2 h)) bot cb rfl (spike j) (cp _) m
      have x := e.2 j v
      rw [seen,flipped (show Closed (spike j) from cp _) (show Closed (code j) from cp _),jh] at x
      exact False.elim x
  · rw [Probes.silent e]
    exact answer.base

end F17.Probes.Mixed
