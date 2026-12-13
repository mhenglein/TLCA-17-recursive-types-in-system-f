import FrontierResearch.Stream.Programs

namespace F17.Stream
open Tm

/-- Under B,b,f the variable f is at 0 and b at 1. -/
def cons (h : Tm) := app (app h (pack 1)) (var 0)

theorem head {n m z s h} (q : Case n m z s h) :
    Conv (app (cons h) z) (pack 1) := by
  have e := Conv.replace q.first cell (pack 1)
  simpa [cons,Tm.put,subst q.choose,subst q.zero] using e

theorem tail {n m z s h} (q : Case n m z s h) :
    Conv (lam n (app ((cons h).liftAt 0) (app s (var 0)))) (var 0) := by
  apply Conv.trans _ (Conv.eta n (var 0))
  apply Conv.lam
  have e := Conv.replace q.next cell (pack 2)
  simpa [cons,pack,Tm.put,subst q.choose,subst q.step,Tm.liftAt,still q.choose] using e

/-- After substituting C x into D, the only new type binder is B. -/
theorem expose {n m z s h} (q : Case n m z s h) :
    Conv (app (decode n m h) (app (code n m z s) (var 0)))
      (gen (lam (.var 0) (lam (seq n) (app (app (code n m z s) (var 2)) (cons h))))) := by
  refine Conv.trans (Conv.beta _ _ _) ?_
  have c := codeTyped q
  simp only [Tm.put,subst q.choose,Tm.liftTy,(typeFree c).1,Tm.liftAt,still c]
  exact .refl

def reply (n : Ty) (s h : Tm) := gen (lam (.var 0)
  (app (app (inst (var 3) (.var 0)) (var 0))
    (lam n (app ((((cons h).liftTy 0).liftAt 0).liftAt 0) (app s (var 0))))))

theorem read {n m z s h} (q : Case n m z s h) :
    Conv (app (app (code n m z s) (var 2)) (cons h)) (app (app (cons h) z) (reply n s h)) := by
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  simp [Tm.put,subst q.zero,subst q.step,Tm.liftAt,Tm.liftTy]
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst q.zero,subst q.step,reply]
  exact .refl

theorem take {n m z s h} (q : Case n m z s h) :
    Conv (app (pack 1) (reply n s h))
      (app (app (inst (var 2) (.var 0)) (var 1)) (var 0)) := by
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [cons,pack,Tm.putTy,Tm.put,Tm.liftAt,Tm.liftTy,(typeFree q.choose).1,
    (typeFree q.step).2,(typeFree q.choose).2,still q.choose,subst q.choose,subst q.step,
    putClosed q.input]
  exact .app .refl (by simpa [cons,pack,Tm.liftAt,still q.choose] using tail q)

theorem split {n m z s h} (q : Case n m z s h) :
    Embeds 0 (P (box n)) (box m) (code n m z s) (decode n m h) := by
  refine ⟨Pok (okBox q.input),okBox q.output,codeTyped q,decodeTyped q,?_⟩
  apply Conv.trans (expose q)
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  apply Conv.trans _ (Conv.eta (.var 0) (inst (var 0) (.var 0)))
  apply Conv.lam
  apply Conv.trans _ (Conv.eta (seq n) (app (inst (var 1) (.var 0)) (var 0)))
  exact .lam _ ((read q).trans ((Conv.app (head q) .refl).trans (take q)))

end F17.Stream
