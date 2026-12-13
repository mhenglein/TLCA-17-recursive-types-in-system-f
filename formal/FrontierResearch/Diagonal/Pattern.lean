import FrontierResearch.Diagonal.Failure

/-! An open pattern can have the tag of N without its predicate.
Even when w passes the guarded carrier, that fact alone does not
justify instantiating a universal at this pattern. -/
namespace F17.Diagonal.Pattern
open Pure.Model
open Tags (initial bot cb cp ap apBot eval closedAbs absD constFin)
open Tags.Boundary (finId)
open Fibre (hi hiAp)

def n := Ty.arr I I
def a := Ty.arr I (.var 0)
def τ : Assign := fun _ => I
def c := Tm.lam n (Tower.unitFn I)
def w := absD (fun x => x)
def idI := absD (fun _ => w)

theorem oi : I.ok 0 := ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
theorem typed : Has 0 [] c (.arr n n) := .lam ⟨oi,oi⟩ (.lam oi (.var rfl))
theorem actual : start n c = w := eval (constFin w) cb

theorem passesN : admissible n w := by
  intro x v h
  rw [w,eval finId v]; exact h

theorem ci : Closed idI := closedAbs (constFin _)
  (fun _ _ => closedAbs finId (fun _ h => h))

theorem passesI : holds (guard n w) I initial idI := by
  intro i _ q _ x v h
  rw [idI,eval (constFin _) (show Closed (code i) from cp _),w,eval finId v]
  exact h

theorem mismatch : ¬ pattern vv (.all (.var 1)) := by
  rintro ⟨_,ρ,l,e⟩
  have b : ρ 0 = .var 0 := Ty.all.inj e
  have p := l 0
  rw [b] at p
  exact Nat.lt_irrefl _ p

theorem control :
    legal τ ∧ agrees (guard n w) τ initial ∧ fill τ a 0 = n ∧ a ≠ n ∧
    admissible n w ∧ ¬ guard n w n (interp (guard n w) a initial) := by
  refine ⟨fun _ => oi,fun _ e => False.elim ((show I ≠ n by decide) e),
    rfl,by decide,passesN,?_⟩
  intro h
  rcases h rfl with k|k
  · have v : ap w idI = bot := k idI ci passesI
    rw [w,eval finId ci] at v
    have u := congrArg (fun x => ap (ap x bot) hi) v
    simp only [idI,eval (constFin _) cb,w,eval finId (show Closed hi from cp _),apBot] at u
    exact Instances.different u
  · have v : ap hi bot = bot := k bot cb (basic _ _ _)
    rw [hiAp cb] at v
    exact Instances.different v

/-- A genuine failure of the instantiation rule, even though w passes n.
Z has code I and predicate {bottom}. -/
def B := Ty.arr (.arr (.var 0) (.var 1)) (.var 1)
def ask (t u : D) : D := fun _ => fire n t u ∧ ap u w .ground
def f := absD (fun t => absD (ask t))
def use (x : D) := ap (ap (ap x idI) bot) hi

open Tags (finAp closedAp)

theorem finiteAsk {t u : D → D} (b : Tags.Fin t) (e : Tags.Fin u) :
    Tags.Fin (fun x => ask (t x) (u x)) := fun x _ =>
  both (both (b x _) (finAp e (constFin hi) x _)) (finAp e (constFin w) x _)

theorem ff : Tags.Fin (fun t => absD (ask t)) :=
  fun x b => finiteAsk finId (constFin (hull (dom b))) x (cod b)

theorem fa (t) : Tags.Fin (ask t) := finiteAsk (constFin t) finId

theorem cf : Closed f := closedAbs ff (fun _ _ =>
  closedAbs (fa _) (fun _ _ _ _ _ h => h))

theorem fu : Tags.Fin use :=
  finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)

theorem cu : Closed (absD use) :=
  closedAbs fu (fun _ v => closedAp (closedAp (closedAp v _) _) _)

theorem receiver : holds (guard n w) (.all B) initial f := by
  intro i _ q g u v h
  rw [f,eval ff (show Closed (code i) from cp _),eval (fa _) v]
  change ask (code i) u = bot
  funext b
  apply propext
  refine ⟨fun z => ?_,fun m => False.elim m⟩
  rcases g ((hit i n).mp z.1.1) with y|y
  · have k : ap u w = bot := h w (closedAbs finId (fun _ m => m)) y
    exact False.elim (show bot .ground from k ▸ z.2)
  · have k : ap u hi = bot := h hi (cp _) y
    exact False.elim (show bot .ground from k ▸ z.1.2)

theorem breaks :
    ¬ holds (guard n w) (Ty.put 0 a B) initial (ap f (tag a (coded τ))) := by
  intro h
  have v : holds (guard n w) (.arr a (.var 0)) initial (absD use) := by
    intro x e l
    have g : ap x idI = bot := l _ ci passesI
    rw [eval fu e,use,g,apBot,apBot]
    exact rfl
  have b : ap (ap f (tag a (coded τ))) (absD use) = bot := h _ cu v
  rw [packed control.1,control.2.2.1,f,eval ff (show Closed (code n) from cp _),
    eval (fa _) cu] at b
  have m : ask (code n) (absD use) .ground := by
    have ch : Closed hi := cp _
    have cw : Closed w := closedAbs finId (fun _ k => k)
    refine ⟨⟨Ent.refl,?_⟩,?_⟩
    · rw [eval fu ch,use,hiAp ci,hiAp cb,hiAp ch]
      exact Ent.refl
    · rw [eval fu cw,use,w,eval finId ci,idI,eval (constFin _) cb,w,eval finId ch]
      exact Ent.refl
  rw [b] at m
  exact m

theorem site :
    Has 1 [.all B] (.inst (.var 0) a) (Ty.put 0 a B) ∧ critical n true a B :=
  ⟨.inst (.var rfl) ⟨Stream.larger oi,Nat.zero_lt_succ _⟩,
   ⟨by simp [a],τ,control.1,control.2.2.1⟩,fun _ => control.2.2.2.1,
   by simp [safe,B,Instances.sign]⟩

end F17.Diagonal.Pattern
