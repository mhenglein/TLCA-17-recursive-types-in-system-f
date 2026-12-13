import FrontierResearch.LivePackage.Term

/-! The transport along two identities returns the actual package.
Only a concrete scanner application is needed below. -/
namespace F17.FiniteSpecialisation.Joint.Live
open Pure.Model Diagonal Height
open Tags (ap absD bot cb cp closedAp closedAbs finAp constFin eval initial)
open Tags.Boundary (finId)
open Joins (identity ci)
open Growth (union unionFin)
open OpenQueries (keyTy point pointClosed pointOk idAt bounds merge above noLoop noSignal
  good combine visit scan visits finVisit finScan closedVisit closedScan outer inner typesA typesB va vb tagN)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem alongIds {ξ ρ : Env} (c : Closed (ρ 0)) (f : ρ 2 = identity) (g : ρ 3 = identity) :
    val carry ξ ρ = ρ 0 := by
  rw [carry,pack,val]
  apply Eq.trans _ (Tags.eta c)
  apply Tags.absEq
  intro e _
  rw [val]
  apply Eq.trans _ (Tags.eta (closedAp c e))
  apply Tags.absEq
  intro u cu
  rw [val]
  apply Eq.trans _ (Tags.eta (closedAp (closedAp c e) u))
  apply Tags.absEq
  intro v cv
  rw [val]
  apply Eq.trans _ (Tags.eta (closedAp (closedAp (closedAp c e) u) v))
  apply Tags.absEq
  intro z _
  let σ := push z (push v (push u ρ))
  have p : val pre (push e ξ) σ = u := by
    rw [pre,val]
    apply Eq.trans _ (Tags.eta cu)
    apply Tags.absEq
    intro r _
    simp only [val,σ,push,f]
    exact idAt (closedAp cu r)
  have q : val post (push e ξ) σ = v := by
    rw [post,val]
    apply Eq.trans _ (Tags.eta cv)
    apply Tags.absEq
    intro r cr
    simp only [val,σ,push,g,idAt cr]
  simp only [call,val,tag,a]
  change ap (ρ 3) (ap (ap (ap (ap (ρ 0) e) (val pre (push e ξ) σ))
    (val post (push e ξ) σ)) z) = _
  rw [p,q,g,idAt (closedAp (closedAp (closedAp (closedAp c e) u) v) z)]

theorem handler {ξ ρ : Env} (c : Closed (ρ 9)) (f : ρ 1 = identity) (g : ρ 2 = identity) :
    val reply ξ ρ = ρ 9 := by
  rw [reply,val]
  apply Eq.trans _ (Tags.eta c)
  apply Tags.absEq
  intro q h
  rw [val,val,val,val,alongIds (ρ := push q ρ) h f g]
  change ap (ρ 1) (ap (ρ 9) q) = _
  rw [f,idAt (closedAp c q)]

end F17.FiniteSpecialisation.Joint.Live
