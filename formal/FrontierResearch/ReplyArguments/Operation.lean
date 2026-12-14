import FrontierResearch.ReplyArguments.Term

/-! In one lower environment the L operation reads the first arm at
every tag. This is legal at D = S → trees for every S. -/
namespace F17.ReplyArguments
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Layered.Request
open Height (field node see)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open ReplyRange (const cc kc finConst arg)
open Layered (constant constClosed readAt)
open Tm

open Stream.Raw (empty)
open ReplyGrowth (tags valid)
open Tags (val)

def atTag (r x t : D) := ap (ap (ap r t) bot) x
def branches (r x) := absD fun t => const (atTag r x t)
def makeTree (r x) := node (branches r x)
def offer (r) := absD (makeTree r)
def op := absD (fun r => const (offer r))
def env := push op empty

theorem atFin {r x u} (p : Tags.Fin r) (v : Tags.Fin x) (w : Tags.Fin u) :
    Tags.Fin (fun z => atTag (r z) (x z) (u z)) :=
  finAp (finAp (finAp p w) (constFin bot)) v

theorem treeFin {r x} (p : Tags.Fin r) (v : Tags.Fin x) :
    Tags.Fin (fun z => makeTree (r z) (x z)) :=
  Halving.packFin (constFin Fibre.hi)
    (fun z a => atFin p v (constFin (hull (dom a))) z (cod (cod a)))

theorem branchFin (r x) : Tags.Fin (fun t => const (atTag r x t)) :=
  finConst (atFin (constFin _) (constFin _) finId)

theorem offerFin : Tags.Fin offer :=
  fun x z => treeFin finId (constFin (hull (dom z))) x (cod z)

theorem opClosed : Closed op :=
  closedAbs (finConst offerFin) fun r cr =>
    cc (closedAbs (treeFin (constFin r) finId) fun x _ =>
      Halving.packClosed (cp _) (closedAbs (branchFin r x) fun _ _ =>
        cc (closedAp (closedAp (closedAp cr _) _) _)))

theorem evaluate {r s} (cr : Closed r) (cs : Closed s) :
    ap (ap op r) s = offer r := by
  rw [op,eval (finConst offerFin) cr,kc cs]

theorem passes (t π) : low (FiniteSpecialisation.Joint.L a) (add (name (large t)) π) op := by
  intro r cr pr s cs _ x cx px
  rw [evaluate cr cs,offer,eval (treeFin (constFin _) finId) cx]
  apply Height.build
  intro i _ y cy
  rw [see,branches,eval (branchFin _ _) (codes.valid i),kc cy]
  exact pr i trivial Tags.tiny bot cb rfl x cx px

theorem good (t d B Z) :
    Good (add (name (large t)) (add Z (add B (add (name d) seed)))) ΓD tags env := by
  refine ⟨valid,Layered.ce.pushD opClosed,?_,?_⟩
  · intro i
    cases i with
    | zero => exact ⟨1,trivial,rfl⟩
    | succ i => exact ⟨0,trivial,rfl⟩
  intro i u p
  cases i with
  | succ i => exact Tags.basic _ _ _ _
  | zero =>
    simp [ΓD] at p
    subst u
    exact passes _ _

def actual := val reply tags env

/-- At a tag t the package can ignore all three maps/arguments. -/
def Blind (q : D) :=
  ∀ t f g l, Closed t → Closed f → Closed g → Closed l →
    ap (ap (ap (ap q t) f) g) l = ap (ap (ap (ap q t) Joins.identity) Joins.identity) bot

theorem agrees {q} (cq : Closed q) (blind : Blind q) :
    ap actual q = ap ReplyFinite.handler q := by
  have v : Valid (push q env) := (Layered.ce.pushD opClosed).pushD cq
  rw [actual,reply,arg _ _ _ _ cq,body,val,val]
  change ap (ap op _) _ = _
  rw [evaluate (closedVal _ valid v) (closedVal _ valid v),ReplyFinite.handler,eval ReplyFinite.ff cq]
  apply Tags.absEq
  intro x _
  apply congrArg node
  apply Tags.absEq
  intro t ct
  apply congrArg const
  rw [atTag,useAt ct cb,childAt]
  unfold ReplyFinite.branch prior
  rw [blind _ _ _ _ ct (cc (closedVal d valid v)) (cc cb) (cc (cc cb))]

end F17.ReplyArguments
