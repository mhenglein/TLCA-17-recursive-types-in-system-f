import FrontierResearch.Diagonal.Carrier
import FrontierResearch.OpenResidual.Observed

/-! Semantic part only. The head argument producing the sequence is ordinary.
In the constructor, change T to O in type operands of applications.
In the recursor, retain the original structural tags. -/
namespace F17.OpenResidual.Shadow
open Pure.Model Diagonal Observed
open Tags (Assignment ap bot cb cp eval absD closedAbs closedAp constFin initial)
open Tags.Boundary (finId)
open Fibre (hi)

theorem shape : bare T := by
  simp [T,Observed.H,Observed.Q,P,Ty.liftAt,Ty.ok,bare]

theorem closedT : T.ok 0 := by
  simp [T,Observed.H,Observed.Q,P,Ty.liftAt,Ty.ok]

def shade : Ty → Ty
  | .var i => .var i
  | .arr a b => .arr (shade a) (shade b)
  | .all b => if Ty.all b = T then vv else .all (shade b)

/-- An inserted O is closed, so it cannot occur below the root of a bare type. -/
theorem unchanged (a : Ty) (h : ¬ (shade a).ok 0 ∧ bare (shade a)) : shade a = a := by
  induction a with
  | var => rfl
  | arr a b u v => rw [shade,u h.2.1,v h.2.2]
  | all b u =>
    rw [shade] at h ⊢
    split at h
    · exact False.elim (h.1 validVV)
    · rename_i e
      rw [if_neg e,u h.2]

theorem avoids (a : Ty) : shade a ≠ T := by
  intro e
  have h := shape
  rw [← e] at h
  cases a with
  | var | arr => contradiction
  | all b =>
    rw [shade] at h e
    split at e
    · contradiction
    · rename_i n
      rw [if_neg n] at h
      rw [unchanged b h] at e
      exact n e

def alter : Tm → Tm
  | .var i => .var i
  | .app f x => .app (alter f) (alter x)
  | .lam a b => .lam a (alter b)
  | .gen b => .gen (alter b)
  | .inst f a => .inst (alter f) (shade a)

def policy (w : D) : Policy := fun t q => t = T → q.holds w

/-- No assumption that w passes T is used here. -/
theorem first {w k Γ m t} (p : Has k Γ m t)
    {τ σ ρ} (l : legal τ) (h : agrees (policy w) τ σ) (r : Valid ρ)
    (v : matchesEnv (policy w) σ Γ ρ) :
    holds (policy w) t σ (val (alter m) (coded τ) ρ) := by
  induction p generalizing τ σ ρ with
  | var e => exact v _ _ e
  | app _ _ a b =>
    exact a l h r v _ (closedVal _ (valid τ) r) (b l h r v)
  | lam _ _ a =>
    intro x hx q
    rw [alter,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) hx]
    apply a l h (r.pushD hx)
    intro i t e
    cases i with
    | zero => simp at e; subst t; exact q
    | succ j => exact v _ _ e
  | @inst k Γ f a b e _ ih =>
    rw [alter,val,packed l,substitute]
    apply ih l h r v _ (filledClosed l _ _)
    intro eq
    by_cases z : ∃ i, shade a = Ty.var i
    · obtain ⟨i,d⟩ := z
      cases a with
      | var j => exact h j eq
      | arr => contradiction
      | all b => rw [shade] at d; split at d <;> contradiction
    exact False.elim (avoids a (unique shape _ ⟨z,τ,l,eq⟩))
  | gen _ p =>
    intro i o c q
    rw [alter,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code i) from cp _),
      envEq]
    apply p _ _ r
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,g⟩ := Option.map_eq_some_iff.mp e
      subst a
      rw [weaken]; exact v j b x
    · intro j; cases j with
      | zero => exact o
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact q
      | succ j => exact h j

def data (c : Tm) := start T (alter c)

theorem passesData {c} (hc : Has 0 [] c (.arr (P T) T)) :
    holds (policy (data c)) T initial (data c) :=
  first hc (legalBase T) (fun _ e => False.elim ((differs T).2 e)) Stream.Raw.valid
    (by intro i a e; simp at e) _ cb (basic _ _ _)

/-- After the first pass, literal T is available in the unmodified recursor. -/
theorem second {w r} (a : holds (policy w) T initial w) (hr : Has 0 [] r (RType T)) :
    holds (policy w) (RType T) initial (raw T r) := by
  let s : Sites := fun _ _ => False
  have ok : permits (policy w) s := by
    intro b _ τ σ f l h _ p
    apply p _ (filledClosed l _ _)
    intro e
    by_cases z : ∃ i, b = Ty.var i
    · obtain ⟨i,rfl⟩ := z
      exact h i e
    have q := unique shape b ⟨z,τ,l,e⟩
    subst b
    change holds (policy w) T σ w
    rwa [fixed closedT _ σ initial]
  refine typing ok hr ?_ (legalBase T) (fun _ e => False.elim ((differs T).2 e))
    Stream.Raw.valid (by intro i b e; simp at e)
  suffices q : ∀ k Γ, ¬ contains s k Γ r from q 0 []
  clear hr
  induction r <;> simp_all [contains,s]

-- Ignore the actual j. The existing probe sees a fixed greatest value.
def step (w : D) := absD (fun t => absD (fun _ => ap (ap (probe T w) t) hi))

theorem outerFin (w) : Tags.Fin (fun t => absD (fun _ => ap (ap (probe T w) t) hi)) :=
  fun x a => Tags.finAp (Tags.finAp (constFin _) finId) (constFin hi) x (cod a)

theorem goodStep (w) : Closed (step w) :=
  closedAbs (outerFin w) (fun _ _ => closedAbs (constFin _)
    (fun _ _ => closedAp (closedAp (probeClosed T w) _) _))

theorem action (w i) {j u q} (a : Closed j) (b : Closed u) (d : Closed q) :
    ap (ap (ap (ap (step w) (code i)) j) u) q = output T w (code i) hi u := by
  have p : Closed (code i) := cp _
  rw [step,eval (outerFin w) p,eval (constFin _) a,run _ _ p (show Closed hi from cp _) b d]

theorem atCarrier (w) {j u q} (a : Closed j) (b : Closed u) (d : Closed q) :
    ap (ap (ap (ap (step w) (code T)) j) u) q = grow (ap u w) := by
  have h : fire T (code T) hi := ⟨Ent.refl,by rw [Fibre.hiAp (show Closed hi from cp _)]; exact Ent.refl⟩
  rw [action w T a b d,success h]

def root (c r) := ap (ap (ap (raw T r) (code (other T))) (step (data c))) (data c)

theorem accessible {c r} (hc : Has 0 [] c (.arr (P T) T)) (hr : Has 0 [] r (RType T)) :
    answer.holds (root c r) := by
  have h := passesData hc
  apply second h hr (other T) (differs T).1 answer (fun e => False.elim ((differs T).2 e))
    (step (data c)) (goodStep _) _ _ (closedAp (closedRaw T (alter c)) _)
  · rw [weaken]; exact h
  intro i _ q d j hj _ u hu m x hx _
  rw [action _ _ hj hu hx]
  by_cases e : fire T (code i) hi
  · rw [success e]
    exact builds (m _ (closedAp (closedRaw T (alter c)) _) (d ((hit i T).mp e.1)))
  · rw [silent e]
    exact answer.base

theorem noChain (a : Nat → D) (h : answer.holds (a 0))
    (e : ∀ i, a i = grow (a (i+1))) : False := by
  suffices p : ∀ x, answer.holds x → ∀ i, x = a i → False from p _ h 0 rfl
  intro x g
  induction g with
  | intro x _ ih =>
    rintro i rfl
    apply ih (a (i+1)) _ (i+1) rfl
    rw [e i]
    refine ⟨Height.mark _,0,trivial,bot,cb,?_⟩
    rw [child _ _ cb]
    exact .refl _

theorem noTrace {c r} (hc : Has 0 [] c (.arr (P T) T)) (hr : Has 0 [] r (RType T))
    (a : Nat → D) (h : a 0 = root c r) (e : ∀ i, a i = grow (a (i+1))) : False :=
  noChain a (h.symm ▸ accessible hc hr) e

end F17.OpenResidual.Shadow
