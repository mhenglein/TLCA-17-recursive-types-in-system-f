import FrontierResearch.ReplyGrowth.Cases

/-! The package can be instantiated at any type expression.
The argument expressions can use the package any number of times. -/
namespace F17.ReplyGrowth
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment
  absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low read readClosed readAt readPass constant constClosed constPass ΓD Good)
open Layered.Request

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Tm

def direct (E : Ty) (x y l : Tm) := lam (Q a) (call (var 0) E x y l)

theorem bottom (E x y l) (ζ s) :
    ap (Tags.val (direct E x y l) ζ s) bot = bot := by
  rw [direct,ReplyRange.arg _ _ _ _ cb,call]
  simp only [Tags.val,push,Tags.apBot]

def packageCall {m E x y l} (h : Has 4 ΓD m (H a)) (e : Conv m (direct E x y l)) :
    Covers m where
  typed := h
  target := id
  fresh := Layered.notLarge
  check := by
    intro d B Z ζ s v _
    left
    rw [Tags.sound e v.g v.r,bottom]

theorem allTypes {m E x y l r body} (h : Has 4 ΓD m (H a)) (e : Conv m (direct E x y l))
    (hr : Has 0 [] r (Interaction.recursion N body)) : ¬ Algebra.Law N (ctor m) r :=
  exclude (packageCall h e) hr

theorem preserves {z} (cz : Closed z) (E x y l) {ζ s} (g : Valid ζ) (r : Valid s) :
    ap (Tags.val (direct E x y l) ζ s) (constant z) = z := by
  have c := constClosed cz
  have v := r.pushD c
  rw [direct,ReplyRange.arg _ _ _ _ c,call,Tags.val,Tags.val,Tags.val,Tags.val]
  change ap (ap (ap (ap (constant z) (Tags.tag E ζ)) _) _) _ = z
  have p : ap (constant z) (Tags.tag E ζ) = ReplyRange.iter z :=
    eval (constFin _) (Tags.closedTag E g)
  rw [p,ReplyRange.iterAt (closedVal _ g v) (closedVal _ g v) (closedVal _ g v)]

theorem outsideFactors {E x y l T e u} (f : Factors (direct E x y l) T e u) : False := by
  obtain ⟨z,cz,_,miss⟩ := misses f (d := a) (ReplyFunctions.blank T)
  exact miss (preserves cz E x y l Layered.ce Layered.ce)

open ReplyFunctions (reportTag tagClosed tagFin)
theorem observe (E x y l) {ζ s} (g : Valid ζ) (r : Valid s) :
    ap (Tags.val (direct E x y l) ζ s) reportTag = Tags.tag E ζ := by
  have v := r.pushD tagClosed
  rw [direct,ReplyRange.arg _ _ _ _ tagClosed,call,Tags.val,Tags.val,Tags.val,Tags.val]
  change ap (ap (ap (ap reportTag (Tags.tag E ζ)) _) _) _ = _
  have p : ap reportTag (Tags.tag E ζ) = ReplyRange.iter (Tags.tag E ζ) :=
    eval tagFin (Tags.closedTag E g)
  rw [p,ReplyRange.iterAt (closedVal _ g v) (closedVal _ g v) (closedVal _ g v)]

theorem outsideTag {E : Ty} (diff : E ≠ a) (x y l u v b) :
    ¬ Conv (direct E x y l) (direct a u v b) := by
  intro e
  let ζ := push (codes.get 1) Stream.Raw.empty
  have g : Valid ζ := Layered.ce.pushD (codes.valid 1)
  have p := congrArg (fun m => ap m reportTag) (Tags.sound e g Layered.ce)
  change ap (Tags.val _ ζ _) _ = ap (Tags.val _ ζ _) _ at p
  rw [observe _ _ _ _ g Layered.ce,observe _ _ _ _ g Layered.ce] at p
  have zero : Tags.tag E ζ = bot := by
    cases E with
    | var i => cases i with
      | zero => exact False.elim (diff rfl)
      | succ i => rfl
    | _ => rfl
  have one : Tags.tag a ζ (Tags.token 0) := Ent.refl
  rw [← p,zero] at one
  exact one

end F17.ReplyGrowth
