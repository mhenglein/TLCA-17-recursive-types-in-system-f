import FrontierResearch.ReplyGrowth.Handler

/-! Strictness and the range bound can be selected separately in each
lower environment. The second alternative uses an ungrown diagonal. -/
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

def Bounded (t : Ty) (m : D) : Prop :=
  ∃ b, Closed b ∧
    (∀ x, Closed x → (name t).holds x → (name (large t)).holds (ap b x)) ∧
    ∀ w, Closed w → (name (large t)).holds w →
      ∃ x, Closed x ∧ (name t).holds x ∧ ap m (constant w) = ap b x

theorem different {t m} (h : ap m bot = bot ∨ Bounded t m) : m ≠ handler := by
  rintro rfl
  rcases h with strict | ⟨b,c,into,image⟩
  · exact atBottom strict
  let w := absD (fun x => ap (ap b x) x)
  have f : Tags.Fin (fun x => ap (ap b x) x) := finAp (finAp (constFin b) finId) finId
  have cw : Closed w := closedAbs f fun _ _ => closedAp (closedAp c _) _
  have pw : (name (large t)).holds w := by
    intro x cx px
    unfold w
    rw [eval f cx]
    exact into x cx px x cx px
  obtain ⟨x,cx,px,e⟩ := image w cw pw
  apply Diagonal.noFix (pw x cx px)
  have eq := applyAt (constClosed cw) cx
  rw [e,readAt cw] at eq
  exact (eval f cx).trans eq

structure Covers (m : Tm) where
  typed : Has 4 ΓD m (H a)
  target : Ty → Ty
  fresh : ∀ d, d ≠ large (target d)
  check : ∀ {d dB dZ ζ s}, Good (add (name (large (target d)))
      (add (name dZ) (add (name dB) (add (name d) seed)))) ΓD ζ s →
    ζ 0 = codes.get 1 →
    ap (Tags.val m ζ s) bot = bot ∨ Bounded (target d) (Tags.val m ζ s)

def Covers.test {m} (c : Covers m) : Test m where
  sample := sample
  typed := c.typed
  target := c.target
  fresh := c.fresh
  different := fun v hit => different (c.check v hit)

theorem exclude {m r body} (c : Covers m) (hr : Has 0 [] r (Interaction.recursion N body)) :
    ¬ Algebra.Law N (ctor m) r := noRule c.test hr

def fixedMap {m e u T} (f : Factors m T e u) : Covers m where
  typed := f.typed
  target := labelFor T
  fresh := apart T
  check := by
    intro d dB dZ ζ s v _
    have p := v.get _ _ _ f.lastMap
    refine .inr ⟨through (Tags.val e ζ s),throughClosed (closedVal _ v.g v.r),?_,?_⟩
    · intro y cy py
      rw [throughAt cy]
      apply p _ (closedAp cy _)
      change low (raised T) (add (name (large (labelFor T d)))
        (add (name dZ) (add (name dB) (add (name d) seed)))) _
      rw [named]
      exact py bot cb (name d).base
    intro z cz pz
    have c := constClosed cz
    have w := v.tm (Q a) c (constPass pz _)
    have q := w.get _ _ _ f.arg
    rw [named] at q
    have cy := ReplyRange.cc (closedVal u w.g w.r)
    refine ⟨_,cy,?_,?_⟩
    · intro x cx _
      rw [ReplyRange.kc cx]
      exact q
    rw [throughAt cy,ReplyRange.kc cb,Tags.sound f.equation v.g v.r,
      ReplyRange.arg _ _ _ _ c,Tags.val,← insert_zero,Tags.upTm,insert_zero]

end F17.ReplyGrowth
