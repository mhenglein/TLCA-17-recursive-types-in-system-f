import FrontierResearch.ChildTransform.Direct

/-! Any successor at N satisfying both cases must avoid the child head
even after arbitrary raw conversion. With a constant base head, even
the successor equation alone is impossible. No normalization assumption. -/
namespace F17.ChildTransform
open Tm F17.Stream PositiveEncoding Pure.Model Positions
open Tags (ap bot cb apBot closedVal closedAp)

/-- In [l,b,n], instantiated at the fresh answer type. -/
def body (s : Tm) := app (app (inst (app s (var 2)) (.var 0)) (var 1)) (var 0)

inductive ChildHead : Tm → Prop where
  | root : ChildHead (var 2)
  | term {m} (x) : ChildHead m → ChildHead (app m x)
  | type {m} (t) : ChildHead m → ChildHead (inst m t)

theorem ChildHead.empty {m} (p : ChildHead m) (t b l) :
    Tags.val m (push t Raw.empty) (push l (push b (push bot Raw.empty))) = bot := by
  induction p with
  | root => rfl
  | term _ _ ih | type _ _ ih => rw [Tags.val,ih,apBot]

theorem bodyAt {s} (hs : Has 0 [] s (.arr N N)) (n t b l) :
    Tags.val (body s) (push t Raw.empty) (push l (push b (push n Raw.empty))) =
    ap (ap (ap (ap (Raw.value s) n) t) b) l := by
  simp only [body,Tags.val,readClosedTerm hs,Raw.ignore hs]
  rfl

theorem notChild {s h z m} (q : Case N N z s h) (p : ChildHead m) : ¬ Conv (body s) m := by
  intro e
  have v := Tags.sound e (Raw.valid.pushD bigClosed)
    (((Raw.valid.pushD cb).pushD bigClosed).pushD bigClosed)
  rw [bodyAt q.step,p.empty] at v
  have c : Closed (ap (Raw.value s) bot) := closedAp (closedVal _ Raw.valid Raw.valid) _
  exact Raw.live q (detect c (detect (closedAp c _) (detect (closedAp (closedAp c _) _) v)))

theorem notBase {s h} (q : Next s h) : ¬ Conv (body s) (var 1) := by
  intro e
  have ev {x} (cx : Closed x) {t b l} (ct : Closed t) (cb₁ : Closed b) (cl : Closed l) :
      ap (ap (ap (ap (Raw.value s) x) t) b) l = b := by
    have p := Tags.sound e (Raw.valid.pushD ct) (((Raw.valid.pushD cx).pushD cb₁).pushD cl)
    rwa [bodyAt q.step] at p
  have cs : Closed (Raw.value s) := closedVal _ Raw.valid Raw.valid
  have same : ap (Raw.value s) bot = ap (Raw.value s) big := by
    apply Signal.sameValue (closedAp cs _) (closedAp cs _)
    intro t ct
    apply Signal.sameValue (closedAp (closedAp cs _) _) (closedAp (closedAp cs _) _)
    intro b cb₁
    apply Signal.sameValue (closedAp (closedAp (closedAp cs _) _) _)
      (closedAp (closedAp (closedAp cs _) _) _)
    intro l cl
    rw [ev cb ct cb₁ cl,ev bigClosed ct cb₁ cl]
  have v := rawNext q Continuation.identClosed cb
  rw [same,rawNext q Continuation.identClosed bigClosed,
    Continuation.identAp bigClosed,Continuation.identAp cb] at v
  exact show bot .ground from v ▸ (show big .ground from trivial)

end F17.ChildTransform
