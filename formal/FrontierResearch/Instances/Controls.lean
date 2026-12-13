import FrontierResearch.Instances.Bound

namespace F17.Instances
open Pure.Model Square Fibre
open Tags (codes bot cb ap apBot point cp closedAp)
open Tm

def voidType := Ty.all (.var 0)
def unitTest := Ty.arr voidType voidType
def readAt (t : Ty) := lam (P t) (app (inst (var 0) unitTest) (lam voidType (var 0)))

theorem reverse {n t} (h : Ty.ok n t) :
    Embeds n t (P t) (K t) (readAt t) ∧ uses [unitTest] 0 (K t) ∧
      uses [unitTest] 0 (readAt t) := by
  have v : voidType.ok n := Nat.zero_lt_succ _
  have a : unitTest.ok n := ⟨v,v⟩
  have d : Has n [] (readAt t) (.arr (P t) t) := by
    have hf : Has n [P t] (var 0) (P t) := .var rfl
    have ht := Has.inst hf a
    change Has _ _ _ (.arr unitTest (Ty.put 0 unitTest (t.liftAt 0))) at ht
    rw [Ty.cancel] at ht
    exact .lam (Pok h) (.app ht (.lam v (.var rfl)))
  refine ⟨⟨h,Pok h,Ktyped h,d,?_⟩,trivial,⟨⟨trivial,?_⟩,trivial⟩⟩
  · unfold LeftInv readAt K
    apply Conv.trans (Conv.beta _ _ _)
    apply Conv.trans (Conv.app (Conv.inst unitTest (Conv.beta t _ (var 0))) .refl)
    apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
    exact Conv.beta _ _ _
  · exact Or.inr ⟨unitTest,by simp,by simp [uniform,unitTest,voidType,sign],rfl⟩

theorem scope (us : List Ty) :
    accepts us 2 (.var 1) ∧ accepts [P (.var 0)] 1 (P (.var 1)) ∧
    ¬ accepts us 1 (.arr (.var 0) (.var 0)) ∧ ¬ accepts us 0 I := by
  refine ⟨Or.inl ⟨1,rfl⟩,Or.inr ⟨P (.var 0),by simp,?_,rfl⟩,?_,?_⟩
  · simp [P,uniform,sign,Ty.liftAt]
  · rintro (⟨i,e⟩|⟨t,_,_,e⟩)
    · contradiction
    cases t with
    | arr a b => cases a <;> simp [raiseBy,Ty.liftAt] at e
    | _ => simp [raiseBy,Ty.liftAt] at e
  · rintro (⟨i,e⟩|⟨t,_,h,e⟩)
    · contradiction
    change I = t at e
    subst t; simp [I,uniform,sign] at h

/-! A mixed binder actually changes interpretation on adding one arrow
test. Compare evaluation at bottom with evaluation at H. -/
open Tags (absD eval constFin closedAbs)

def ask (p : D) := absD (fun _ => absD (call p))
def probe := two (ask bot) (ask hi)
def identity := absD (fun x => x)
def endo := Ty.arr (.var 0) (.var 0)

theorem askClosed (p) : Closed (ask p) :=
  closedAbs (constFin _) (fun _ _ => closedAbs (cf p) (fun _ g => closedAp g _))

theorem reads (i) (p x) (g : Closed x) :
    ap (ap (ask p) (codes.get i)) x = ap x p := by
  rw [ask,eval (constFin _) (codes.valid _),eval (cf p) g]; rfl

theorem before : holds (table first) I start probe := by
  intro i c a x g r
  change c.holds x at r
  change c.holds _
  have m := a.2
  simp [first] at m
  rcases m with rfl|rfl
  · change basePair (ap (ap (ask bot) (codes.get i)) (x .a))
      (ap (ap (ask hi) (codes.get i)) (x .b))
    rw [reads _ _ _ (g _),reads _ _ _ (g _)]
    rcases r with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v,apBot,apBot]
      exact Or.inl ⟨rfl,rfl⟩
    · rw [u,v,hiAp cb,hiAp (show Closed hi from cp _)]
      exact Or.inr ⟨rfl,rfl⟩
  · exact trivial

theorem after : ¬ holds (table (tests [endo])) I start probe := by
  let W := table (tests [endo])
  let c := interp W endo start
  have cm : c ∈ tests [endo] := hasEntry (by simp) (by simp [endo,uniform])
  have gi : Closed identity := closedAbs Tags.Boundary.finId (fun _ h => h)
  have rel : c.holds (diag identity) := by
    intro x g r
    have e : act (diag identity) x = x := funext fun j => eval Tags.Boundary.finId (g j)
    rwa [e]
  intro h
  have r := h 0 c ⟨by unfold three; decide,cm⟩ (diag identity) (fun _ => gi) rel
  have m := r (diag bot) (fun _ => cb) (Or.inl ⟨rfl,rfl⟩)
  change basePair (ap (ap (ap (ask bot) (codes.get 0)) identity) bot)
    (ap (ap (ap (ask hi) (codes.get 0)) identity) bot) at m
  rw [reads _ _ _ gi,reads _ _ _ gi,identity,eval Tags.Boundary.finId cb,
    eval Tags.Boundary.finId (show Closed hi from cp _),apBot,hiAp cb] at m
  exact m.elim (fun z => different z.2) (fun z => different z.1.symm)

end F17.Instances
