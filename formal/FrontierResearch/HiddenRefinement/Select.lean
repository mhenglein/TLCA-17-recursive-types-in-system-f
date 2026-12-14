import FrontierResearch.HiddenRefinement.Menus
import FrontierResearch.CarrierAmplification.Full

/-! The selector uses one numerical tag. It observes the first map
on every alternative in one and the same policy. -/
namespace F17.HiddenRefinement
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open Layered (run val low lowCan name seed large)
open FiniteSpecialisation (a)
open SimultaneousRetractions (V K N)

open Tags (absD eval constFin closedAbs finAp)
open Tags.Boundary (finId)
open Diagonal (grow)

open Layered (offer fo stage fs result fr identUp ci idAt probe probeClosed)
open Diagonal (vv validVV)
open FiniteSpecialisation.Relative (T)

def step := absD fun x => absD fun _ => offer x
theorem sf : Tags.Fin (fun x => absD fun _ => offer x) := fun x z => fo x (cod z)
theorem cs : Closed step := by
  apply closedAbs sf
  intro t ct
  apply closedAbs (constFin _)
  intro _ _
  have h := Layered.cs
  have c := closedAp (closedAp h bot) t
  rwa [Layered.step,eval (constFin _) cb,eval fo ct] at c

theorem invoke (i t) {b j v u x p} (c : Closed b) (cj : Closed j)
    (cv : Closed v) (cu : Closed u) (cx : Closed x) (cp' : Closed p) :
    run (run (run (run step (codes.get i) (code t)) b j) v u) x p =
      ExactStep.record (codes.get i) j u p := by
  unfold run
  rw [step,eval sf (codes.valid i),
    eval (constFin _) (show Closed (code t) from cp _),offer,eval (constFin _) c,eval (fs _) cj,
    stage,eval (constFin _) cv,eval (fr _ _) cu,result,eval (constFin _) cx,
    eval (ExactStep.fourth _ _ _) cp']

def call (j k : D) := run (run (run (run k (codes.get 3) (code vv)) bot j) bot bot) bot bot
def query (j) := absD fun _ => absD fun _ => absD fun _ => absD (call j)

theorem cf (j) : Tags.Fin (call j) :=
  finAp (finAp (finAp (finAp (finAp (finAp (finAp (finAp finId (constFin _))
    (constFin _)) (constFin _)) (constFin _)) (constFin _)) (constFin _)) (constFin _)) (constFin _)

theorem cq (j) : Closed (query j) :=
  closedAbs (constFin _) fun _ _ => closedAbs (constFin _) fun _ _ =>
    closedAbs (constFin _) fun _ _ => closedAbs (cf _) fun _ h =>
      closedAp (closedAp (closedAp (closedAp (closedAp (closedAp (closedAp (closedAp h _) _) _) _) _) _) _) _

theorem request (j i t) {x y} (u : Closed x) (v : Closed y) :
    run (run (query j) (codes.get i) (code t)) x y = call j y := by
  rw [run,run,query,eval (constFin _) (codes.valid i),
    eval (constFin _) (show Closed (code t) from cp _),eval (constFin _) u,eval (cf _) v]

def resultOf (j) := ExactStep.record (codes.get 3) j bot bot
theorem visible (j) : resultOf j ≠ bot := by
  intro e
  have a := congrArg (fun q => Square.obs (Square.obs q 1 bot) 1 bot) e
  simp only [resultOf,ExactStep.record,Halving.readPack _ _ _ cb,if_true] at a
  have b : codes.get 3 = bot := by simpa only [Square.obs,Tags.apBot] using a
  exact (show bot (Tags.token 2) from b ▸ (show codes.get 3 (Tags.token 2) from Ent.refl))

def checkAt (j : D) : Can := ⟨fun x => x ≠ resultOf j,(visible j).symm⟩

def covers (W t j z) :=
  ∀ x, Closed x → (name (.var 0)).holds x → Tags.tiny.holds x →
    ∀ y, Closed y → (option z).holds y → tests W t (run j x y)

theorem enough {Z S t j d} (cj : Closed j) (h : covers (menu Z S) t j (Z d)) :
    tests (menu Z S) (T t) (query j) := by
  intro l _ i a C q w r cr _ _ k ck hk
  rw [request _ _ _ cr ck]
  apply hk vv validVV _ _ _ _ (choose Z S d) bot cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _)
    j cj _ bot cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _) bot cb (basic _ _ _ _ _)
    bot cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _) bot cb (basic _ _ _ _ _)
  intro x cx px rx y cy py
  rw [weaken,weaken]
  exact h _ cx px rx _ cy py


theorem exactTest {Z S t j} (cj : Closed j) :
    tests (menu Z S) (T t) (query j) ↔ ∃ d, covers (menu Z S) t j (Z d) := by
  refine ⟨?_,fun ⟨_,h⟩ => enough cj h⟩
  intro p
  apply Classical.byContradiction
  intro bad
  have k : (checkAt j).holds (run (run (query j) (codes.get 0) (code vv)) bot step) := by
    apply p _ validVV _ _ _ _ ((available Z S).1 vv (.var 0) Tags.tiny (checkAt j))
      bot cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _) step cs
    intro l _ i b C q h a ca _ _ f cf' u a' ca' _ _ v cv _ x cx _ _ y cy _
    rw [invoke _ _ ca cf' ca' cv cx cy]
    intro eq
    obtain ⟨e,rfl,_⟩ := ExactStep.fields eq
    have ie : i = 3 := Tags.privateToken (i := 2) (e.symm ▸ (show codes.get 3 (Tags.token 2) from Ent.refl))
    obtain ⟨rfl,rfl,d,rfl⟩ := h.2.2 ie
    apply bad
    refine ⟨d,?_⟩
    intro x cx px rx y cy py
    have a := u _ cx px rx _ cy py
    rw [weaken,weaken] at a
    exact a
  rw [request _ _ _ cb cs,call,invoke _ _ cb cj cb cb cb cb] at k
  exact k rfl

theorem selection {Z S t} (hz : ∀ d, Closed (Z d)) :
    tests (menu Z S) (T t) (query identUp) ↔ ∃ d, tests (menu Z S) t (Z d) := by
  rw [exactTest ci]
  constructor
  · rintro ⟨d,h⟩
    have x := h bot cb (name _).base Tags.tiny.base _ (hz d) (.inr rfl)
    rw [idAt cb (hz d)] at x
    exact ⟨_,x⟩
  rintro ⟨d,h⟩
  refine ⟨d,?_⟩
  intro x cx _ _ y cy p
  rw [idAt cx cy]
  rcases p with rfl|rfl
  · exact basic _ _ _ _ _
  exact h

end F17.HiddenRefinement
