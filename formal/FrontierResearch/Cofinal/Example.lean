import FrontierResearch.Cofinal.Exclusion

namespace F17.Cofinal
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

namespace Example
open Tm
open Tags (val)
open ReplyArguments (snd last other)
open Layered.Request (ctor)

/-! Inside the first map the indices are x,z,q,l',b,a,z₀,n,k,l,g,f,h,p.
Two more handlers shift b,a,q as indicated below. -/

def tail := app (var 6) (app (var 7) (ReplyGrowth.body.liftTy 0 |>.liftAt 0 |>.liftAt 0
  |>.liftAt 0 |>.liftAt 0))
def read := app (inst (app (inst (var 14) a) (var 1)) (.var 1)) (lam (Q (.var 1)) tail)
def first := lam a (app (inst (var 7) (.var 1)) (lam (Q (.var 1)) read))
def use := call (var 1) a first snd last
def reader := gen (lam a use)
def reply := lam (Q a) (app (app (var 1) reader) other)
def recover := app decode (app (ctor reply) (var 0))
def iterate := app foldI (app (ctor reply) (var 0))

theorem typed : Has 4 ΓD reply (H a) := FiniteSpecialisation.Check.sound rfl
theorem controls :
    Has 0 [] (ctor reply) (.arr (P N) N) ∧
    Has 0 [P N] recover (P N) ∧ Has 1 [P N,FiniteSpecialisation.Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,?_,?_⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (FiniteSpecialisation.Check.norm 40 recover).property
  apply Conv.trans (FiniteSpecialisation.Check.norm 40 iterate).property
  exact (FiniteSpecialisation.Check.norm 40 rhs).property.symm

theorem exclude {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor reply) r := excludes typed (.independent typed rfl) hr

def run := absD fun h => ap h bot
def value := const run
def select (x : D) : D := fun a => ap x bot .ground ∧ value a
def supplied := const (absD select)
def marker := const (Diagonal.grow bot)
def env : Env := fun i => match i with
  | 0 => ReplyArguments.op
  | 1 => const marker
  | 4 => value
  | 10 => supplied
  | _ => bot

theorem vf : Tags.Fin (fun h => ap h bot) := finAp finId (constFin _)
theorem vc : Closed value := cc (closedAbs vf fun _ c => closedAp c _)
theorem vp (π) : low N π value := by
  intro i _ X h ch ph
  rw [value,kc (codes.valid _),run,eval vf ch]
  exact ph bot cb (Tags.basic _ _ _ _)
theorem sf : Tags.Fin select := by
  intro x a p
  obtain ⟨u,m,h⟩ := vf x _ p.1
  exact ⟨u,m,fun y e => ⟨h _ e,p.2⟩⟩
theorem sc : Closed supplied :=
  cc (closedAbs sf fun _ _ _ _ e p => ⟨p.1,vc e p.2⟩)
theorem sp (π) : low (P N) π supplied := by
  intro i _ X x cx _
  rw [supplied,kc (codes.valid _),eval sf cx]
  by_cases h : ap x bot .ground
  · rw [show select x = value from funext fun a => propext (and_iff_right h)]
    exact vp _
  rw [show select x = bot from funext fun a => propext ⟨fun e => (h e.1).elim,fun e => e.elim⟩]
  exact Tags.basic _ _ _ _
theorem mc : Closed marker := cc (Halving.packClosed (cp _) (Height.constClosed cb))
theorem mp (t) : (name (large t)).holds marker := by
  intro x cx _
  rw [marker,kc cx]
  exact Diagonal.builds Height.bottom

open ReplyGrowth (tags valid)
theorem good (t d : Ty) :
    Good (add (name (large t)) (add (name a) (add (name a) (add (name d) seed)))) ΓD tags env := by
  refine ⟨valid,?_,(ReplyArguments.good t d (name a) (name a)).l,?_⟩
  · intro i
    unfold env
    split
    · exact ReplyArguments.opClosed
    · exact cc mc
    · exact vc
    · exact sc
    · exact cb
  intro i u e
  unfold env
  split
  · cases e; exact ReplyArguments.passes _ _
  · cases e
    intro x cx _
    rw [kc cx]
    exact mp _
  · cases e; exact vp _
  · cases e; exact sp _
  · exact Tags.basic _ _ _ _
end Example

end F17.Cofinal
