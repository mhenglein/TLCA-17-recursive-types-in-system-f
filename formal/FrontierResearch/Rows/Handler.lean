import FrontierResearch.Rows.Feed

namespace F17.Rows
open Pure.Model
open Diagonal (code vv)
open Tags (ap absD eval cp cb bot closedAp closedAbs constFin finAp)
open Tags.Boundary (finId)
open Finite (words step consFin joinCode)

def output (j l i a z) := if l = [] then prefixAt j a (code vv)
  else ap (feed j a l (ap z (code i))) bot

def use (j l i a) := fun z => absD (fun _ => absD (fun _ => output j l i a z))
def handler (l : List Path) (i : Ty) : Row := fun j => absD (fun a => absD (use j l i a))

theorem outFin (j l i) {a z} (h : Tags.Fin a) (b : Tags.Fin z) :
    Tags.Fin (fun t => output j l i (a t) (z t)) := by
  unfold output
  split
  · exact componentFin _ (consFin h (constFin _))
  exact finAp (feedFin j l h (finAp b (constFin _))) (constFin _)

theorem outClosed (j l i a) {z} (h : Closed z) : Closed (output j l i a z) := by
  rw [output];split
  · exact (prefixPos _ _).2 _
  exact closedAp (feedClosed _ _ _ (closedAp h _)) _

theorem inFin (j l i a) : Tags.Fin (use j l i a) :=
  fun x v => outFin j l i (constFin a) finId x (cod (cod v))

theorem handlerFin (j l i) : Tags.Fin (fun a => absD (use j l i a)) :=
  fun x v => outFin j l i finId (constFin (hull (dom v))) x (cod (cod (cod v)))

theorem handlerClosed (l i) : good (handler l i) :=
  fun j => closedAbs (handlerFin j l i) (fun a _ => closedAbs (inFin j l i a) (fun _ h =>
    closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ => outClosed _ _ _ _ h))))

theorem invoke (l i a j) {z u p} (h : Closed z) (b : Closed u) (v : Closed p) :
    ap (ap (ap (ap (handler l i j) (code a)) z) u) p = output j l i (code a) z := by
  rw [handler,eval (handlerFin j l i) (show Closed (code a) from cp _),
    eval (inFin j l i _) h,use,eval (constFin _) b,eval (constFin _) v]

theorem handlerPasses {W : Policy} {i} (o : Ty.ok 0 i) (h : W i palette) (l σ) :
    holds W (.all (body l)) (extendAt 0 palette σ) (handler l i) := by
  intro a _ q _ z c g u b _ p v _
  have e : act (act (act (act (handler l i) (diag (code a))) z) u) p =
      fun j => output j l i (code a) (z j) := funext fun j => invoke l i a j (c j) (b j) (v j)
  rw [e]
  change palette.holds _
  by_cases empty : l = []
  · simp only [output,if_pos empty,prefixAt,joinCode,color]
    exact .inr ⟨_,rfl⟩
  rw [queryTest] at g
  have r := g i o _ h _ (samplePasses a l W) _ (fun _ => cb) q.base
  rw [applied] at r
  simp only [output,if_neg empty]
  exact r

def ask (l : List Path) (h : D) : Ty → D
  | .arr a s => ap (ap (ap (ap h (code a)) (select l s)) bot) bot
  | _ => bot

theorem answers {l k t} (v : t ∈ words k (most l + 1)) (i) :
    ask l (handler l i none) t = code t := by
  obtain ⟨a,_,s,g,rfl⟩ := step.mp v
  rw [ask,invoke _ _ _ _ (selectClosed _ _) cb cb,output]
  split
  next e =>
    subst l
    simp [most,words] at g
    subst s; rw [prefixAt,joinCode]; rfl
  next e =>
    rw [select,eval (constFin _) (show Closed (code i) from cp _),recover g e]

end F17.Rows
