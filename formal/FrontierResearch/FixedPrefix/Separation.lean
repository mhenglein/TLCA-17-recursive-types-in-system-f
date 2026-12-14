import FrontierResearch.FixedPrefix.Example

namespace F17.FixedPrefix
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open Layered.Request
open Tags (val)

namespace Separation
open Tm
open Example (input)
open Cofinal.Example (vc vp value run vf)
open ReplyGrowth (tags)
open Joins (identity)

/-- Test one fixed admissible sample. This makes no assertion for all samples. -/
def out (q : D) := ap (ap (ap (ap q (codes.get 1)) identity) identity) bot
def read := absD out
theorem fin : Tags.Fin out :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)
theorem live : read ≠ bot := by
  intro e
  have h : ap read (Layered.constant Fibre.hi) = Fibre.hi := by
    rw [read,eval fin (Layered.constClosed (show Closed Fibre.hi from cp _)),out,Layered.constant,
      eval (constFin _) (codes.valid _),eval (constFin _) Joins.ci,
      eval (constFin _) Joins.ci,eval (constFin _) cb]
  rw [e,Tags.apBot] at h
  exact (show bot .ground from h.symm ▸ (show Fibre.hi .ground from Ent.refl))

theorem passes (A : Can) (π) : low (H a) (add A π) read := by
  intro q cq h
  rw [read,eval fin cq]
  have id : ∀ x, Closed x → A.holds x → A.holds (ap identity x) := by
    intro x cx px; rw [identity,eval finId cx]; exact px
  exact h 1 trivial A _ Joins.ci id _ Joins.ci id bot cb (Tags.basic _ _ _ _)

def sample : Layered.Sample := ⟨read,live,closedAbs fin fun _ h =>
  closedAp (closedAp (closedAp (closedAp h _) _) _) _,fun _ => passes _ _⟩

def use := lam (Q a) (call (var 0) a (lam a (var 0)) (lam a (var 0)) (var 1))
def gate := app (inst (app (inst (var 10) (.var 1)) (var 3)) (H a))
  (lam (Q (H a)) (use.liftAt 0))
theorem typed : Has 4 ΓD gate (H a) := FiniteSpecialisation.Check.sound rfl

def env : Env := fun i => if i = 10 then input else bot
theorem valid (d t) :
    Good (add (name (large t)) (add (name a) (add (name a) (add (name d) seed)))) ΓD tags env := by
  refine ⟨ReplyGrowth.valid,?_,(ReplyArguments.good t d (name a) (name a)).l,?_⟩
  · intro i
    unfold env
    split
    · exact cc (cc vc)
    · exact cb
  intro i u e
  unfold env
  split
  · rename_i eq
    subst i
    cases e
    intro j _ X x cx _
    rw [input,kc (codes.valid _),kc cx]
    exact vp _
  exact Tags.basic _ _ _ _

theorem copies (d t) : ReplyArguments.Copies gate sample d t := by
  have v := valid d t
  refine ⟨a,a,tags,env,v,rfl,?_⟩
  rw [gate,val,val,val,val,val]
  change ap (ap (ap (ap input (codes.get 0)) bot) bot) _ = _
  rw [input,kc (codes.valid _),kc cb,value,kc cb,run,
    eval vf (closedVal _ v.g v.r),ReplyRange.arg _ _ _ _ cb,← insert_zero,Tags.upTm]
  rfl

theorem misses : ¬ Required gate sample := by
  rintro ⟨d,B,ζ,s,_,z,k⟩
  obtain ⟨Z,ζ',s',_,_,l,eq⟩ := k d (Layered.notLarge d)
  exact sample.live (eq.symm.trans (strict (l := 10) (m := gate) rfl ((l.2 5).trans z)))

end Separation
end F17.FixedPrefix
