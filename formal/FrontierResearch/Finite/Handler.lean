import FrontierResearch.Finite.Pack

/-! The handler chooses the first letter. Its argument can select
every suffix by reading a family on that suffix. -/
namespace F17.Finite
open Pure.Model Diagonal
open Tags (ap absD eval cp cb bot closedAp closedAbs constFin finAp extendAt)
open Tags.Boundary (finId)
open Joins (palette)

def select (s) := absD (fun _ => absD (fun f => absD (fun _ => read bot s f)))

theorem selectFin (s) : Tags.Fin (fun f => absD (fun _ => read bot s f)) :=
  fun x u => readFin bot s finId x (cod u)

theorem selectClosed (s) : Closed (select s) := by
  refine closedAbs (constFin _) (fun _ _ => closedAbs (selectFin s) (fun f h =>
    closedAbs (constFin _) (fun _ _ => ?_)))
  induction s generalizing f with
  | arr a s _ ih => exact ih _ (closedAp (closedAp h (code a)) bot)
  | _ => exact h

theorem choose (s i) {f x} (h : Closed f) (v : Closed x) :
    ap (ap (ap (select s) (code i)) f) x = read bot s f := by
  rw [select,eval (constFin _) (show Closed (code i) from cp _),
    eval (selectFin s) h,eval (constFin _) v]

theorem selectPasses {W k d s} (a : Alphabet W k) (v : s ∈ words k d) (σ) :
    holds W (query d) σ (select s) := by
  rw [queryTest]
  intro t _ q _ f h p x b _
  rw [choose _ _ h b]
  exact atWord a p v cb

def output (d i a z) := ap (ap (ap z (code i)) (pack d (cons a))) bot
def use (d i a) := fun z => absD (fun _ => absD (fun _ => output d i a z))
def handler (d i) := absD (fun a => absD (use d i a))

theorem outFin (d i) {a z} (h : Tags.Fin a) (b : Tags.Fin z) :
    Tags.Fin (fun t => output d i (a t) (z t)) :=
  finAp (finAp (finAp b (constFin _))
    (packFin d (fun s => consFin h (constFin s)))) (constFin _)

theorem inFin (d i a) : Tags.Fin (use d i a) :=
  fun x v => outFin d i (constFin a) finId x (cod (cod v))

theorem handlerFin (d i) : Tags.Fin (fun a => absD (use d i a)) :=
  fun x v => outFin d i finId (constFin (hull (dom v))) x (cod (cod (cod v)))

theorem handlerClosed (d i) : Closed (handler d i) :=
  closedAbs (handlerFin d i) (fun a _ => closedAbs (inFin d i a) (fun _ h =>
    closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ =>
      closedAp (closedAp (closedAp h (code i)) (pack d (cons a))) bot))))

theorem invoke (d i a) {z u p} (h : Closed z) (b : Closed u) (v : Closed p) :
    ap (ap (ap (ap (handler d i) (code a)) z) u) p = output d i (code a) z := by
  rw [handler,eval (handlerFin d i) (show Closed (code a) from cp _),
    eval (inFin d i _) h,use,eval (constFin _) b,eval (constFin _) v]

theorem handlerPasses {W : Policy} {i} (o : Ty.ok 0 i) (h : W i palette) (d σ) :
    holds W (.all (body d)) (extendAt 0 palette σ) (handler d i) := by
  intro a _ q _ z c g u b _ p v _
  rw [invoke d i a c b v]
  rw [queryTest] at g
  exact g i o _ h _ (packClosed d (leading (code a)))
    (supplies d W (leading (code a)) (fun s => by rw [joinCode]; exact .inr ⟨_,rfl⟩))
    bot cb q.base

def ask (k : D) : Ty → D
  | .arr a s => ap (ap (ap (ap k (code a)) (select s)) bot) bot
  | _ => bot

theorem answers {k d s} (v : s ∈ words k (d+1)) (i) :
    ask (handler d i) s = code s := by
  obtain ⟨a,_,s,g,rfl⟩ := step.mp v
  rw [ask,invoke _ _ _ (selectClosed _) cb cb,output,choose _ _ (packClosed _ (leading _)) cb,
    packRead g (leading _),joinCode]

end F17.Finite
