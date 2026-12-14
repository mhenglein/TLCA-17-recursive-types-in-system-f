import FrontierResearch.PairLaw.Range

namespace F17.Layered.PairLaw
open Pure.Model
open Tags (Can ap absD bot cb cp codes closedAbs constFin eval)
open Tags.Boundary (finId)
open Diagonal (code)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Tm

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A typed constructor that returns the child selected at the identity type. -/
def selectOne := Tm.lam (P N) (app (inst (var 0) (.all (.arr a a))) (Tm.gen (Tm.lam a (var 0))))

theorem inhabited :
    Has 0 [] selectOne (.arr (P N) N) ∧ Member selectOne := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,?_⟩
  unfold Member lowInput lowerRaw input raw
  rw [selectOne, ReplyRange.arg _ _ _ _ cb,lam _ _ _ _ _ _ cb cb]
  simp only [val,Tags.val,push,run,Tags.apBot]
  exact basic _ _ _ _ _

theorem trueControl (c) :
    policy c (Diagonal.other N) 0 (name a) (uniform (name a)) (upper Cofinal.total) ∧
    ∀ x y, (upper Cofinal.total).holds x y :=
  ⟨free _ _,fun _ _ => trivial⟩

/-- A graph reader returns the lower tag in both components. -/
def lowQ := absD fun x => absD fun _ => x
def highQ := absD fun x => absD fun _ => absD fun _ => absD fun _ => x

theorem lowFin : Tags.Fin (fun x => absD fun _ => x) :=
  fun x t => finId x (cod t)
theorem highFin : Tags.Fin (fun x => absD fun _ => absD fun _ => absD fun _ => x) :=
  fun x t => finId x (cod (cod (cod t)))

theorem closedQ : Closed lowQ ∧ Closed highQ :=
  ⟨closedAbs lowFin (fun _ c => closedAbs (constFin _) (fun _ _ => c)),
   closedAbs highFin (fun _ c => closedAbs (constFin _) (fun _ _ =>
     closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ => c))))⟩

theorem same {c x y} (p : Response c lowQ highQ x y) : x = y := by
  obtain ⟨t,_,i,_,_,_,_,z₀,z,cz₀,_,_,cz,_,rfl,rfl⟩ := p
  rw [lowQ,eval lowFin (codes.valid _),eval (constFin _) cz₀,run,run,highQ,
    eval highFin (codes.valid _),eval (constFin _) (show Closed (code t) from cp _),
    eval (constFin _) cz₀,eval (constFin _) cz]

theorem respond (c j) : Response c lowQ highQ (codes.get (j+2)) (codes.get (j+2)) := by
  refine ⟨marked,stampOk _,_,_,_,_,privateCase c j,bot,bot,cb,Can.base _,fun _ => Can.base _,
    cb,Paired.apart.base,?_,?_⟩
  · rw [lowQ,eval lowFin (codes.valid _),eval (constFin _) cb]
  · rw [run,run,highQ,eval highFin (codes.valid _),
      eval (constFin _) (show Closed (code marked) from cp _),eval (constFin _) cb,eval (constFin _) cb]

theorem mixed (c) :
    Closed lowQ ∧ Closed highQ ∧
    Response c lowQ highQ (codes.get 2) (codes.get 2) ∧
    Response c lowQ highQ (codes.get 3) (codes.get 3) ∧
    ¬ (range c marked 0 lowQ highQ).holds (codes.get 2) (codes.get 3) := by
  refine ⟨closedQ.1,closedQ.2,respond c 0,respond c 1,?_⟩
  have ne : codes.get 2 ≠ codes.get 3 := CombinedCalls.earlier (j := 1) (by decide)
  rintro (⟨e,f⟩|p|⟨h,_⟩)
  · exact ne (e.trans f.symm)
  · exact ne (same p)
  · contradiction

end F17.Layered.PairLaw
