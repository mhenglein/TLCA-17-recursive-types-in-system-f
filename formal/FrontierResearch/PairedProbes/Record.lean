import FrontierResearch.Layered.Exclusion

namespace F17.Layered.Paired
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- One request, with no nonbottom assumption on its desired reply. -/
structure Trial where
  target : Ty
  index : Nat
  wanted : D
  legal : Closed wanted
  passes : low (H a) (add (name target) seed) wanted

def emptyTrial (t : Ty) (j : Nat) : Trial := ⟨t,j,bot,cb,Tags.basic _ _ _ _⟩

/-- The marker keeps even a record of two bottom values nonempty. -/
def pair (w x : D) := ExactStep.record (code N) w x bot
def apart : Can :=
  ⟨fun y => ∀ w, y ≠ pair w w, fun w => Ne.symm (ExactStep.present N w w bot)⟩

theorem accepted {w x} : apart.holds (pair w x) ↔ x ≠ w := by
  constructor
  · rintro p rfl
    exact p _ rfl
  intro ne y e
  obtain ⟨_,r,s,_⟩ := ExactStep.fields e
  exact ne (s.trans r.symm)

def report (w : D) := absD fun x => absD fun _ => pair w x

theorem reportFin w : Tags.Fin (fun x => absD fun _ => pair w x) :=
  fun x z => ExactStep.finite (constFin (code N)) (constFin w) finId (constFin bot) x (cod z)

theorem reportClosed {w} (c : Closed w) : Closed (report w) :=
  closedAbs (reportFin _) fun _ cx => closedAbs (constFin _) fun _ _ =>
    Halving.packClosed (Halving.packClosed (cp _) c) (Halving.packClosed cx cb)

theorem reportAt {w x y} (cx : Closed x) (cy : Closed y) :
    run (report w) x y = pair w x := by
  rw [run,report,eval (reportFin _) cx,eval (constFin _) cy]

def mark (t : Ty) (b : Nat) := stamp (.arr t (.var b))

theorem distinct {t u b c} (e : mark t b = mark u c) : t = u ∧ b = c := by
  obtain ⟨r,s⟩ := Ty.arr.inj (inj e)
  exact ⟨r,Ty.var.inj s⟩

theorem unused (t A) : ∃ b, A ≠ mark t b := by
  by_cases h : A = mark t 0
  · exact ⟨1,fun e => Nat.zero_ne_one (distinct (h.symm.trans e)).2⟩
  exact ⟨0,h⟩

namespace Trial
variable (u : Trial) (b : Nat)

def gate (x y : D) : D := fun z =>
  x (Tags.token u.index) ∧ y (key (mark u.target b)) ∧ report u.wanted z
def probe := absD fun x => absD (u.gate b x)

theorem one : Tags.Fin (fun x => absD (u.gate b x)) := by
  intro x z h
  obtain ⟨l,r,f⟩ := finId x _ h.1
  exact ⟨l,r,fun y p => ⟨f y p,h.2⟩⟩

theorem two x : Tags.Fin (u.gate b x) := by
  intro y z h
  obtain ⟨l,r,f⟩ := finId y _ h.2.1
  exact ⟨l,r,fun w p => ⟨h.1,f w p,h.2.2⟩⟩

theorem closed : Closed (u.probe b) :=
  closedAbs (u.one b) fun x _ => closedAbs (u.two b x) fun _ _ _ _ e h =>
    ⟨h.1,h.2.1,reportClosed u.legal e h.2.2⟩

theorem picks (i t) :
    run (u.probe b) (codes.get i) (code t) =
      if i = u.index+1 ∧ t = mark u.target b then report u.wanted else bot := by
  rw [run,probe,eval (u.one b) (codes.valid i),eval (u.two b _) (show Closed (code t) from cp _)]
  funext z
  split
  · next h =>
    obtain ⟨rfl,rfl⟩ := h
    exact propext ⟨fun p => p.2.2,fun v => ⟨Ent.refl,Ent.refl,v⟩⟩
  · next h =>
    exact propext ⟨fun v => False.elim (h ⟨Tags.privateToken v.1,(Diagonal.hit _ _).mp v.2.1⟩),
      fun e => False.elim e⟩

theorem silent {t} (h : t ≠ mark u.target b) (i) :
    run (u.probe b) (codes.get i) (code t) = bot := by
  rw [picks,if_neg (fun hit => h hit.2)]

end Trial
end F17.Layered.Paired
