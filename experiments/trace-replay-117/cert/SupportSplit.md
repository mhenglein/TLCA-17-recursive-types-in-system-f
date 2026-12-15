# cert/SupportSplit.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Observation
import FrontierResearch.Erase
import FrontierResearch.Algebra.Typing
namespace F17.CutSub
open Pure.Model17 Tags17

abbrev Types := Nat → Ty
abbrev Terms := Nat → Tm

def keepTy (τ : Types) : Types
  | 0 => .var 0
  | i+1 => (τ i).liftAt 0

def keepTm (ρ : Terms) : Terms
  | 0 => .var 0
  | i+1 => (ρ i).liftAt 0

def across (ρ : Terms) : Terms := fun i => (ρ i).liftTy 0

def onTy (τ : Types) : Ty → Ty
  | .var i => τ i
  | .arr a b => .arr (onTy τ a) (onTy τ b)
  | .all b => .all (onTy (keepTy τ) b)

def subst (τ : Types) (ρ : Terms) : Tm → Tm
  | .var i => ρ i
  | .app f x => .app (subst τ ρ f) (subst τ ρ x)
  | .inst f t => .inst (subst τ ρ f) (onTy τ t)
  | .lam t b => .lam (onTy τ t) (subst τ (keepTm ρ) b)
  | .gen b => .gen (subst (keepTy τ) (across ρ) b)

def labels (τ : Types) (ξ : Env) : Env := fun i => tag (τ i) ξ
def values (ρ : Terms) (ξ r : Env) : Env := fun i => val (ρ i) ξ r

theorem tagApplied (τ ξ t) : tag (onTy τ t) ξ = tag t (labels τ ξ) := by
  cases t <;> rfl

theorem labelsUp (τ ξ x) :
    labels (keepTy τ) (push x ξ) = push x (labels τ ξ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => rw [← insert_zero]; exact tagUp _ _ _ _

theorem termsUp (ρ ξ r x) :
    values (keepTm ρ) ξ (push x r) = push x (values ρ ξ r) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => rw [← insert_zero]; exact upTm _ _ _ _ _

theorem over (ρ ξ r x) : values (across ρ) (push x ξ) r = values ρ ξ r := by
  funext i
  rw [← insert_zero]
  exact upTy _ _ _ _ _

theorem evaluate (τ ρ ξ r m) :
    val (subst τ ρ m) ξ r = val m (labels τ ξ) (values ρ ξ r) := by
  induction m generalizing τ ρ ξ r with
  | var => rfl
  | app f x hf hx => simp only [subst,val,hf,hx]
  | inst f t hf => simp only [subst,val,hf,tagApplied]
  | lam t b hb => simp only [subst,val,hb,termsUp]
  | gen b hb => simp only [subst,val,hb,over,labelsUp]

end F17.CutSub

namespace R2Neutral
open F17

inductive Name where
 | v (i : Nat)
 | ty (i : Nat)
inductive Spine where
 | hd (x : Name)
 | more (f : Spine) (x : Name)

def Spine.ok : Spine → Prop
 | hd (.v _) => True
 | hd (.ty _) => False
 | more f _ => f.ok
def Spine.term : Spine → Tm
 | hd (.v i) => .var i
 | hd (.ty _) => .var 0  -- impossible by ok
 | more f (.v i) => .app f.term (.var i)
 | more f (.ty i) => .inst f.term (.var i)
def Spine.vUp : Spine → Spine
 | hd (.v i) => hd (.v (i+1))
 | hd (.ty i) => hd (.ty i)
 | more f (.v i) => more f.vUp (.v (i+1))
 | more f (.ty i) => more f.vUp (.ty i)
def Spine.tUp : Spine → Spine
 | hd (.v i) => hd (.v i)
 | hd (.ty i) => hd (.ty (i+1))
 | more f (.v i) => more f.tUp (.v i)
 | more f (.ty i) => more f.tUp (.ty (i+1))

theorem shifts (s : Spine) :
 (s.vUp.ok ↔ s.ok) ∧ (s.tUp.ok ↔ s.ok) ∧
 (s.ok → s.vUp.term = s.term.liftAt 0) ∧ s.tUp.term = s.term.liftTy 0 := by
 induction s with
 | hd x => cases x <;> simp [Spine.ok, Spine.term, Spine.vUp, Spine.tUp, Tm.liftAt, Tm.liftTy]
 | more s x h =>
   obtain ⟨hv,ht,ev,et⟩ := h
   cases x <;> simp [Spine.ok, Spine.term, Spine.vUp, Spine.tUp,
     Tm.liftAt, Tm.liftTy, Ty.liftAt, hv, ht, et] <;> exact ev

-- Comparison data obtained by opening binders or reading a neutral.
inductive Read : Tm → Spine → Prop where
 | var {i} : Read (.var i) (.hd (.v i))
 | app {f u s x} : Read f s → Read u (.hd x) → Read (.app f u) (.more s x)
 | inst {f s i} : Read f s → Read (.inst f (.var i)) (.more s (.ty i))
 | lam {a b s} : Read b (.more s.vUp (.v 0)) → Read (.lam a b) s
 | gen {b s} : Read b (.more s.tUp (.ty 0)) → Read (.gen b) s

theorem sorted {m s} (e : Read m s) : s.ok := by
 induction e with
 | var => trivial
 | app _ _ ih _ => exact ih
 | inst _ ih => exact ih
 | @lam _ _ s _ ih => exact (shifts s).1.mp ih
 | @gen _ s _ ih => exact (shifts s).2.1.mp ih

theorem dropV {n Γ a s t} (h : Has n (a :: Γ) (Spine.term s |>.liftAt 0) t) :
 Has n Γ s.term t := by
 induction s generalizing t with
 | hd x =>
   cases x <;> simp [Spine.term, Tm.liftAt] at h ⊢ <;>
     cases h with | var he => exact .var he
 | more s x ih =>
   cases x <;> simp [Spine.term, Tm.liftAt] at h ⊢
   · cases h with | app hf hx => cases hx with | var he => exact .app (ih hf) (.var he)
   · cases h with | inst hf hx => exact .inst (ih hf) hx

theorem dropTV {n Γ i t} (h : Has (n+1) (Γ.map (Ty.liftAt 0)) (.var i) t) :
 ∃ a, Has n Γ (.var i) a ∧ t = a.liftAt 0 := by
 cases h with
 | var e =>
   rw [List.getElem?_map] at e
   obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp e
   exact ⟨b,.var hb,rfl⟩

theorem dropT {n Γ s t} (h : Has (n+1) (List.map (Ty.liftAt 0) Γ) ((Spine.term s).liftTy 0) t) :
 ∃ a, Has n Γ s.term a ∧ t = a.liftAt 0 := by
 induction s generalizing t with
 | hd x => cases x <;> exact dropTV h
 | more s x ih =>
   cases x with
   | v i =>
     cases h with
     | app hf hx =>
       obtain ⟨c,hc,e⟩ := ih hf
       obtain ⟨d,hd,r⟩ := dropTV hx
       cases c <;> simp [Ty.liftAt] at e
       obtain ⟨e1,e2⟩ := e
       have inj : ∀ {u v : Ty}, u.liftAt 0 = v.liftAt 0 → u = v := by
         intro u v ep
         simpa using congrArg (Ty.put 0 (.var 0)) ep
       rw [inj (r.symm.trans e1)] at hd
       exact ⟨_,.app hc hd,e2⟩
   | ty i =>
     cases h with
     | inst hf ha =>
       obtain ⟨c,hc,e⟩ := ih hf
       cases c <;> simp [Ty.liftAt] at e
       subst_vars
       have w : Ty.ok n (.var i) := Nat.lt_of_succ_lt_succ ha
       exact ⟨_,.inst hc w,(Algebra.lift_put _ _ (Nat.le_refl 0)).symm⟩

theorem etaId (a : Ty) (k : Nat) :
 Ty.put k (.var k) (a.liftAt (k+1)) = a := by
 induction a generalizing k with
 | var i =>
   by_cases h : i < k
   · simp [Ty.liftAt,Ty.put,h, show i < k+1 by omega]
   · by_cases h' : i = k
     · subst i
       simp [Ty.liftAt,Ty.put]
     · simp [Ty.liftAt,Ty.put,show ¬i < k+1 by omega,
         show ¬ i+1 < k by omega,show i+1 ≠ k by omega]
 | arr a b ha hb => simp [Ty.liftAt,Ty.put,ha,hb]
 | all a ih => exact congrArg Ty.all (ih (k+1))

theorem recover {n Γ m s t} (e : Read m s) (h : Has n Γ m t) :
 Has n Γ s.term t ∧ Conv m s.term := by
 induction e generalizing n Γ t with
 | var => exact ⟨h,.refl⟩
 | @app f u s x _ eu ih iu =>
   cases h with
   | app hf hu =>
     obtain ⟨sf,cf⟩ := ih hf
     obtain ⟨su,cu⟩ := iu hu
     cases x with
     | ty => exact False.elim (sorted eu)
     | v => exact ⟨.app sf su,.app cf cu⟩
 | @inst f s i _ ih =>
   cases h with
   | inst hf w =>
      obtain ⟨sf,cf⟩ := ih hf
      exact ⟨.inst sf w,.inst _ cf⟩
 | @lam a b s er ih =>
   cases h with
   | lam _ hb =>
     obtain ⟨sb,cb⟩ := ih hb
     have prev := sorted er
     change s.vUp.ok at prev
     have ok : s.ok := (shifts s).1.mp prev
     simp only [Spine.term, (shifts s).2.2.1 ok] at sb cb
     cases sb with
     | app hf hx =>
       cases hx with
       | var ha =>
         simp at ha
         subst_vars
         exact ⟨dropV hf,.trans (.lam _ cb) (.eta _ _)⟩
 | @gen b s er ih =>
   cases h with
   | gen hb =>
     obtain ⟨sb,cb⟩ := ih hb
     simp only [Spine.term,(shifts s).2.2.2] at sb cb
     cases sb with
     | inst hf _ =>
       obtain ⟨c,hc,eq⟩ := dropT hf
       cases c <;> simp [Ty.liftAt] at eq
       subst_vars
       rw [etaId]
       exact ⟨hc,.trans (.gen cb) (.etaTy _)⟩

theorem sameDeclaration {n Γ m i t} (e : Read m (.hd (.v i))) (h : Has n Γ m t) :
 Γ[i]? = some t ∧ Conv m (.var i) := by
 obtain ⟨hh,e⟩ := recover e h
 cases hh with
 | var hi => exact ⟨hi,e⟩

#print axioms sameDeclaration
end R2Neutral
namespace R2Split
open F17 F17.Algebra F17.CutSub

-- Contract a type beta step in any open context.
theorem putOK (b : Ty) {j n x} (o : Ty.ok (n+1) b) (v : Ty.ok n x) (lt : j ≤ n) :
 Ty.ok n (Ty.put j x b) := by
 induction b generalizing j n x with
 | var i =>
   simp only [Ty.ok] at o
   simp only [Ty.put]
   split
   · simp [Ty.ok]; omega
   split
   · exact v
   · simp [Ty.ok]; omega
 | arr a b f g => exact ⟨f o.1 v lt,g o.2 v lt⟩
 | all b f => exact f (n:=n+1) (j:=j+1) o (Ty.up v 0) (by omega)

theorem putLift (b x : Ty) {j k} (h : j ≤ k) :
 Ty.put (k+1) (x.liftAt j) (b.liftAt j) = (Ty.put k x b).liftAt j := by
 induction b generalizing j k x with
 | var i =>
   by_cases a : i < j
   · simp [Ty.liftAt,Ty.put,a,show i < k by omega,show i < k+1 by omega]
   by_cases c : i < k
   · simp [Ty.liftAt,Ty.put,a,c]
   by_cases d : i = k
   · subst i; simp [Ty.liftAt,Ty.put,a]
   · simp [Ty.liftAt,Ty.put,a,c,d,show ¬i-1 < j by omega,show i-1+1=i by omega]
 | arr a b l r => simp only [Ty.liftAt,Ty.put,l _ h,r _ h]
 | all b ih =>
   simp only [Ty.liftAt,Ty.put,lift_lift x (Nat.zero_le j),ih _ (Nat.succ_le_succ h)]

theorem putPut (b x y : Ty) {j k} (h : j ≤ k) :
 Ty.put k y (Ty.put j x b) = Ty.put j (Ty.put k y x) (Ty.put (k+1) (y.liftAt j) b) := by
 induction b generalizing j k x y with
 | var i =>
   by_cases a : i < j
   · simp [Ty.put,a,show i < k by omega,show i < k+1 by omega]
   by_cases c : i = j
   · subst i; simp [Ty.put,show j < k+1 by omega]
   by_cases d : i < k+1
   · simp [Ty.put,d,c,a,show i-1 < k by omega]
   by_cases r : i = k+1
   · subst i; simp [Ty.put,show ¬k+1 < j by omega,show k+1 ≠ j by omega]
   · simp [Ty.put,d,c,a,r,show ¬i-1 < k by omega,show i-1 ≠ k by omega,
       show ¬i-1 < j by omega,show i-1 ≠ j by omega]
 | arr a b l r => simp only [Ty.put,l _ _ h,r _ _ h]
 | all b ih =>
   simp only [Ty.put,ih _ _ (Nat.succ_le_succ h),← lift_lift y (Nat.zero_le j),
       putLift x y (Nat.zero_le k)]

theorem typeStep {k Γ m a} (h : Has k Γ m a) {n j x}
 (eq : k = n+1) (ok : Ty.ok n x) (lt : j ≤ n) :
 Has n (Γ.map (Ty.put j x)) (m.putTy j x) (Ty.put j x a) := by
 induction h generalizing n x j with
 | var e => exact .var (by simp [e])
 | app _ _ f r => exact .app (f eq ok lt) (r eq ok lt)
 | lam o _ f => subst_vars; exact .lam (putOK _ o ok lt) (f rfl ok lt)
 | inst _ o f =>
   subst_vars
   rw [putPut _ _ _ (Nat.zero_le j)]
   exact .inst (f rfl ok lt) (putOK _ o ok lt)
 | @gen z Γ m a _ f =>
   subst_vars
   have e : (Γ.map (Ty.put j x)).map (Ty.liftAt 0) =
       (Γ.map (Ty.liftAt 0)).map (Ty.put (j+1) (x.liftAt 0)) := by
     rw [List.map_map,List.map_map]
     exact congrArg (fun g => Γ.map g) (funext fun u => (putLift u x (Nat.zero_le j)).symm)
   apply Has.gen
   rw [e]
   exact f (n:=n+1) rfl (Ty.up ok 0) (by omega)

theorem betaT {n Γ m a t} (h : Has n Γ (.inst (.gen m) a) t) :
 Has n Γ (m.putTy 0 a) t := by
 cases h with
 | inst g ok =>
   cases g with
   | gen b =>
     have d : (Γ.map (Ty.liftAt 0)).map (Ty.put 0 a) = Γ := by
       rw [List.map_map]
       have p : Ty.put 0 a ∘ Ty.liftAt 0 = id := funext fun _ => Ty.cancel _ _ _
       rw [p,List.map_id]
     exact d ▸ typeStep b rfl ok (Nat.zero_le _)

end R2Split
namespace R2Split
open F17 F17.Algebra F17.CutSub

theorem weaken {n Γ m t} (h : Has n Γ m t) {k : Nat} {Δ}
 (lift : ∀ i a, Γ[i]? = some a → Δ[if i < k then i else i+1]? = some a) :
 Has n Δ (m.liftAt k) t := by
 induction h generalizing k Δ with
 | var e => exact .var (lift _ _ e)
 | app _ _ f x => exact .app (f lift) (x lift)
 | inst _ w f => exact .inst (f lift) w
 | @lam n Γ a b m w _ f =>
   apply Has.lam w
   apply f
   intro i a e
   cases i with
   | zero => exact e
   | succ i =>
     have t : (if i+1 < k+1 then i+1 else i+1+1) = (if i < k then i else i+1)+1 := by
       split <;> split <;> omega
     rw [t]
     exact lift _ _ e
 | gen _ f =>
   apply Has.gen
   apply f
   intro i a e
   rw [List.getElem?_map] at e ⊢
   obtain ⟨b,eb,rfl⟩ := Option.map_eq_some_iff.mp e
   simp [lift _ _ eb]

theorem termStep {n Γ m t} (h : Has n Γ m t) {k u Δ}
 (sub : ∀ i a, Γ[i]? = some a → Has n Δ (Tm.put k u (.var i)) a) :
 Has n Δ (Tm.put k u m) t := by
 induction h generalizing k u Δ with
 | var e => exact sub _ _ e
 | app _ _ f x => exact .app (f sub) (x sub)
 | inst _ w f => exact .inst (f sub) w
 | @lam n Γ a b m w _ f =>
   apply Has.lam w
   apply f
   intro i t e
   cases i with
   | zero => exact Has.var e
   | succ i =>
     have v : Has n (a::Δ) ((Tm.put k u (.var i)).liftAt 0) t :=
       weaken (sub i t e) (by intro j _ h; simpa using h)
     by_cases b : i < k
     · simpa [Tm.put,Tm.liftAt,b] using v
     by_cases d : i = k
     · subst i; simpa [Tm.put] using v
     · simpa [Tm.put,Tm.liftAt,b,d,show i-1+1=i by omega] using v
 | gen _ f =>
   apply Has.gen
   apply f
   intro i a e
   rw [List.getElem?_map] at e
   obtain ⟨b,eb,rfl⟩ := Option.map_eq_some_iff.mp e
   have v := freshType (sub i b eb) 0
   by_cases f : i < k
   · simpa [Tm.put,f,Tm.liftTy] using v
   by_cases l : i = k <;> simpa [Tm.put,f,l,Tm.liftTy] using v

theorem betaV {n Γ a m x t} (h : Has n Γ (.app (.lam a m) x) t) :
 Has n Γ (Tm.put 0 x m) t := by
 cases h with
 | app f y =>
   cases f with
   | lam _ b =>
     apply termStep b
     intro i u e
     cases i with
     | zero => simp at e; subst u; exact y
     | succ i => exact .var e

end R2Split
namespace R2Split
open F17 F17.Algebra F17.CutSub

theorem vvt (m : Tm) (i j) :
 (m.liftAt j).liftTy i = (m.liftTy i).liftAt j := by
 induction m generalizing i j <;> simp_all [Tm.liftAt,Tm.liftTy]

theorem vvv (m : Tm) {j k} (lt : j ≤ k) :
 (m.liftAt k).liftAt j = (m.liftAt j).liftAt (k+1) := by
 induction m generalizing j k with
 | var i => simp only [Tm.liftAt]; split <;> split <;> split <;> simp <;> omega
 | app _ _ f x => simp only [Tm.liftAt,f lt,x lt]
 | inst _ _ f | gen _ f => simp only [Tm.liftAt,f lt]
 | lam _ _ f => simp only [Tm.liftAt,f (Nat.succ_le_succ lt)]

theorem ttt (m : Tm) {j k} (lt : j ≤ k) :
 (m.liftTy k).liftTy j = (m.liftTy j).liftTy (k+1) := by
 induction m generalizing j k with
 | var i => rfl
 | app _ _ f x => simp only [Tm.liftTy,f lt,x lt]
 | inst _ _ f | lam _ _ f => simp only [Tm.liftTy,f lt,lift_lift _ lt]
 | gen _ f => simp only [Tm.liftTy,f (Nat.succ_le_succ lt)]

theorem vv (m x : Tm) {j k} (lt : j ≤ k) :
 Tm.put (k+1) (x.liftAt j) (m.liftAt j) = (Tm.put k x m).liftAt j := by
 induction m generalizing j k x with
 | var i =>
   by_cases a : i < j
   · simp [Tm.liftAt,Tm.put,a,show i < k by omega,show i < k+1 by omega]
   by_cases c : i < k
   · simp [Tm.liftAt,Tm.put,a,c]
   by_cases d : i = k
   · subst i; simp [Tm.liftAt,Tm.put,a]
   · simp [Tm.liftAt,Tm.put,a,c,d,show ¬i-1 < j by omega,show i-1+1=i by omega]
 | app _ _ f g => simp only [Tm.liftAt,Tm.put,f _ lt,g _ lt]
 | inst _ _ f => simp only [Tm.liftAt,Tm.put,f _ lt]
 | lam _ _ f =>
   simp only [Tm.liftAt,Tm.put,vvv x (Nat.zero_le j),f _ (Nat.succ_le_succ lt)]
 | gen _ f => simp only [Tm.liftAt,Tm.put,vvt,f _ lt]

theorem vt (m x : Tm) (k j) :
 Tm.put k (x.liftTy j) (m.liftTy j) = (Tm.put k x m).liftTy j := by
 induction m generalizing k j x with
 | var i => simp only [Tm.liftTy,Tm.put]; split <;> first | rfl | split <;> rfl
 | app _ _ f g => simp only [Tm.liftTy,Tm.put,f,g]
 | inst _ _ f => simp only [Tm.liftTy,Tm.put,f]
 | lam _ _ f => simp only [Tm.liftTy,Tm.put,← vvt,f]
 | gen _ f => simp only [Tm.liftTy,Tm.put,ttt x (Nat.zero_le j),f]

theorem tv (m : Tm) (x : Ty) (k j) :
 (m.liftAt j).putTy k x = (m.putTy k x).liftAt j := by
 induction m generalizing k j x <;> simp_all [Tm.liftAt,Tm.putTy]

theorem tt (m : Tm) (x : Ty) {j k} (lt : j ≤ k) :
 (m.liftTy j).putTy (k+1) (x.liftAt j) = (m.putTy k x).liftTy j := by
 induction m generalizing j k x with
 | var i => rfl
 | app _ _ f g => simp only [Tm.liftTy,Tm.putTy,f _ lt,g _ lt]
 | inst _ _ f | lam _ _ f => simp only [Tm.liftTy,Tm.putTy,putLift _ _ lt,f _ lt]
 | gen _ f =>
   simp only [Tm.liftTy,Tm.putTy,lift_lift x (Nat.zero_le j),f _ (Nat.succ_le_succ lt)]

theorem undoV (m x : Tm) (k) : Tm.put k x (m.liftAt k) = m := by
 induction m generalizing k x with
 | var i =>
   by_cases h : i < k
   · simp [Tm.liftAt,Tm.put,h]
   · simp [Tm.liftAt,Tm.put,h,show ¬i+1 < k by omega,show i+1 ≠ k by omega]
 | _ => simp_all [Tm.liftAt,Tm.put]

theorem undoT (m : Tm) (x : Ty) (k) : (m.liftTy k).putTy k x = m := by
 induction m generalizing k x <;> simp_all [Tm.liftTy,Tm.putTy]

end R2Split
namespace R2Split
open F17 F17.CutSub

theorem actV (m x : Tm) (k) (a : Types) (r : Terms) :
 Tm.put k x (subst a r m) = subst a (fun i => Tm.put k x (r i)) m := by
 induction m generalizing k a r x with
 | var => rfl
 | app _ _ f y => simp only [subst,Tm.put,f,y]
 | inst _ _ f => simp only [subst,Tm.put,f]
 | lam _ _ f =>
   simp only [subst,Tm.put,f]
   congr 2
   funext i
   cases i with
   | zero => rfl
   | succ i => exact vv _ _ (Nat.zero_le _)
 | gen _ f => simp only [subst,Tm.put,f,across,vt]; rfl

theorem actTy (t x : Ty) (k) (a : Types) :
 Ty.put k x (onTy a t) = onTy (fun i => Ty.put k x (a i)) t := by
 induction t generalizing a x k with
 | var => rfl
 | arr _ _ f y => simp only [onTy,Ty.put,f,y]
 | all _ f =>
   simp only [onTy,Ty.put,f]
   congr 2
   funext i
   cases i with
   | zero => rfl
   | succ i => exact putLift _ _ (Nat.zero_le _)

theorem actT (m : Tm) (x : Ty) (k) (a : Types) (r : Terms) :
 (subst a r m).putTy k x =
   subst (fun i => Ty.put k x (a i)) (fun i => (r i).putTy k x) m := by
 induction m generalizing k a r x with
 | var => rfl
 | app _ _ f y => simp only [subst,Tm.putTy,f,y]
 | inst _ _ f => simp only [subst,Tm.putTy,f,actTy]
 | lam _ _ f =>
   simp only [subst,Tm.putTy,f,actTy]
   congr 2
   funext i
   cases i with
   | zero => rfl
   | succ i => exact tv _ _ _ _
 | gen _ f =>
   simp only [subst,Tm.putTy,f,across,tt _ _ (Nat.zero_le k)]
   congr 2
   funext i
   cases i with
   | zero => rfl
   | succ i => exact putLift _ _ (Nat.zero_le _)

theorem contractV (m x : Tm) (a : Types) (r : Terms) :
 Tm.put 0 x (subst a (keepTm r) m) = subst a (FirstPass.add r x) m := by
 rw [actV]
 congr 1
 funext i
 cases i with
 | zero => rfl
 | succ i => exact undoV _ _ _

theorem contractT (m : Tm) (x : Ty) (a : Types) (r : Terms) :
 (subst (keepTy a) (across r) m).putTy 0 x = subst (FirstPass.add a x) r m := by
 rw [actT]
 congr 1
 · funext i
   cases i with
   | zero => rfl
   | succ i => exact Ty.cancel _ _ _
 · exact funext fun i => undoT _ _ _

theorem idTy (t) : onTy Ty.var t = t := by
 have e : keepTy Ty.var = Ty.var := by funext i; cases i <;> rfl
 induction t <;> simp_all [onTy]

theorem idTm (m) : subst Ty.var Tm.var m = m := by
 have e : keepTy Ty.var = Ty.var := by funext i; cases i <;> rfl
 have f : keepTm Tm.var = Tm.var := by funext i; cases i <;> rfl
 have g : across Tm.var = Tm.var := rfl
 induction m <;> simp_all [subst,idTy]

end R2Split
namespace R2Split
open F17 F17.CutSub FirstPass R2Head

-- Forget the saved type codes only while proving termination of head beta.
-- Type arguments in the reconstructed term remain the actual syntax.
inductive Unpack : P → Tm → Prop where
 | ref {i} : Unpack (.ref i) (.var i)
 | code {m s e a r} : (∀ i, Unpack (e i) (r i)) →
     Unpack (.code m s e) (subst a r m)

inductive Apply : Qs → Tm → Tm → Prop where
 | nil {x} : Apply [] x x
 | arg {x y z p l} : Unpack p y → Apply l (.app x y) z → Apply (.arg p::l) x z
 | inst {x z b a l} : Apply l (.inst x a) z → Apply (.inst b::l) x z

inductive Neutral : Tm → Prop where
 | var {i} : Neutral (.var i)
 | app {f u} : Neutral f → Neutral (.app f u)
 | inst {f a} : Neutral f → Neutral (.inst f a)

inductive Wh : Tm → Prop where
 | ne {x} : Neutral x → Wh x
 | lam {a b} : Wh (.lam a b)
 | gen {b} : Wh (.gen b)

theorem stTy {l x z n Γ t} (s : Apply l x z) (h : Has n Γ z t) : ∃ a, Has n Γ x a := by
 induction s with
 | nil => exact ⟨_,h⟩
 | arg _ _ f =>
   obtain ⟨a,hx⟩ := f h
   cases hx with
   | app g _ => exact ⟨_,g⟩
 | inst _ f =>
   obtain ⟨a,hx⟩ := f h
   cases hx with
   | inst g _ => exact ⟨_,g⟩

theorem stNe {l x z} (s : Apply l x z) (h : Neutral x) : Neutral z := by
 induction s with
 | nil => exact h
 | arg _ _ f => exact f (.app h)
 | inst _ f => exact f (.inst h)

theorem move {l x z n Γ t y} (s : Apply l x z) (h : Has n Γ z t)
 (c : Conv x y) (p : ∀ u, Has n Γ x u → Has n Γ y u) :
 ∃ z', Apply l y z' ∧ Has n Γ z' t ∧ Conv z z' := by
 induction s generalizing y with
 | nil => exact ⟨_,.nil,p _ h,c⟩
 | @arg x r z v l e a ih =>
   have b : ∀ u, Has n Γ (.app x r) u → Has n Γ (.app y r) u := by
     intro u k
     cases k with
     | app g i => exact .app (p _ g) i
   obtain ⟨w,d,j,q⟩ := ih h (.app c .refl) b
   exact ⟨_,.arg e d,j,q⟩
 | @inst x z b u l a ih =>
   have r : ∀ t, Has n Γ (.inst x u) t → Has n Γ (.inst y u) t := by
     intro t k
     cases k with
     | inst g i => exact .inst (p _ g) i
   obtain ⟨w,d,j,q⟩ := ih h (.inst _ c) r
   exact ⟨_,.inst d,j,q⟩

theorem done {p l m x n Γ t} (st : tick p l = none)
 (d : Unpack p m) (s : Apply l m x) (h : Has n Γ x t) : Wh x := by
 cases d with
 | ref => exact .ne (stNe s .var)
 | @code m r e a v env =>
   cases m with
   | var | app | inst => cases st
   | lam =>
     cases s with
     | nil => exact .lam
     | arg => cases st
     | inst z =>
       obtain ⟨b,i⟩ := stTy z h
       cases i with | inst w _ => cases w
   | gen =>
     cases s with
     | nil => exact .gen
     | inst => cases st
     | arg _ z =>
       obtain ⟨b,i⟩ := stTy z h
       cases i with | app w _ => cases w

theorem weak {p l m x n Γ t} (st : Stops p l)
 (d : Unpack p m) (s : Apply l m x) (h : Has n Γ x t) :
 ∃ y, Has n Γ y t ∧ Conv x y ∧ Wh y := by
 induction st generalizing m x with
 | endAt e => exact ⟨_,h,.refl,done e d s h⟩
 | next e _ ih =>
   cases d with
   | ref => cases e
   | @code m r b a v env =>
     cases m with
     | var i =>
       cases e
       exact ih (env i) s h
     | app f u =>
       cases e
       exact ih (.code (m:=f) (a:=a) env) (.arg (.code (m:=u) (a:=a) env) s) h
     | inst f u =>
       cases e
       exact ih (.code (m:=f) (a:=a) env) (.inst (a:=onTy a u) s) h
     | lam t m =>
       cases s with
       | nil | inst => cases e
       | @arg _ y _ w l z rest =>
         cases e
         obtain ⟨j,u,g,k⟩ := move rest h (.beta (onTy a t) (subst a (keepTm v) m) y)
             (fun _ => betaV)
         rw [contractV] at u
         have en : ∀ i, Unpack (add b w i) (add v y i) := by
           intro i; cases i with
           | zero => exact z
           | succ i => exact env i
         obtain ⟨q,qh,qc,qw⟩ := ih (.code en) u g
         exact ⟨_,qh,.trans k qc,qw⟩
     | gen m =>
       cases s with
       | nil | arg => cases e
       | @inst _ _ w y l rest =>
         cases e
         obtain ⟨j,u,g,k⟩ := move rest h (.betaTy (subst (keepTy a) (across v) m) y)
             (fun _ => betaT)
         rw [contractT] at u
         obtain ⟨q,qh,qc,qw⟩ := ih (.code env) u g
         exact ⟨_,qh,.trans k qc,qw⟩

theorem expose {n Γ x t ξ ρ k xs} (h : Has n Γ x t)
 (z : Tags17.val x ξ ρ = N k xs) : ∃ y, Has n Γ y t ∧ Conv x y ∧ Wh y := by
 let s : FirstPass.Env := fun _ => A.ext 0
 have ok : respect P.ref ρ := fun i t _ _ _ => .endAt rfl
 have b := body x s P.ref ξ ρ ok
 have h1 : Tags17.val x ξ ρ (.key k xs.length) := by rw [z]; exact ⟨rfl,rfl⟩
 have st : Stops (.code x s P.ref) [] := b _ h1 [] (by simp [accepts])
 have d := Unpack.code (m:=x) (a:=Ty.var) (r:=Tm.var) (s:=s) (e:=P.ref) (fun _ => .ref)
 rw [idTm] at d
 exact weak st d .nil h

#print axioms expose
end R2Split
namespace R2Split
open F17 F17.Tags17 Pure.Model17 R2Head R2Neutral

-- A type variable costs one regardless of its de Bruijn index.
def cost : Ty → Nat
 | .var _ => 1
 | .arr a b => cost a + cost b + 1
 | .all b => cost b + 1

theorem costLift (a : Ty) (k) : cost (a.liftAt k) = cost a := by
 induction a generalizing k <;> simp_all [Ty.liftAt,cost]

theorem costAt (a : Ty) (k i) : cost (Ty.put k (.var i) a) = cost a := by
 induction a generalizing k i with
 | var => simp only [Ty.put]; split <;> first | rfl | split <;> rfl
 | arr _ _ f g => simp only [Ty.put,cost,f,g]
 | all _ f => simp [Ty.put,Ty.liftAt,cost,f]

abbrev Lab := R2Neutral.Name → Nat
-- External type variables may be sent to arbitrary compound types.
-- Give all old types the empty tag. Only fresh type probes need names.
def tyE (r : Lab) : Env := fun i =>
 if r (.ty i) % 2 = 0 then bot else N (r (.ty i)) []
def tmE (r : Lab) : Env := fun i => N (r (.v i)) []
def V (r : Lab) (x : Tm) := val x (tyE r) (tmE r)
def stamp (r : Lab) (xs : List R2Neutral.Name) := xs.map (fun a => N (r a) [])
theorem closedE (r) : Valid (tyE r) ∧ Valid (tmE r) :=
 ⟨fun _ => by unfold tyE; split; exact cb; exact nClosed _ _,fun _ => nClosed _ _⟩
theorem vEq {r m n} (h : Conv m n) : V r m = V r n :=
 sound h (closedE r).1 (closedE r).2

def form (i : Nat) : List R2Neutral.Name → Spine
 | [] => .hd (.v i)
 | x::xs => .more (form i xs) x

def fresh (k : Nat) := 2*k+1
def Away (r : Lab) (k : Nat) := ∀ x j, k ≤ j → r x ≠ fresh j
def Bound (Γ : List Ty) (r : Lab) (h b : Nat) :=
 ∀ i a, Γ[i]? = some a → r (.v i) = h → cost a ≤ b
def Slots (Γ : List Ty) (r : Lab) (xs : List R2Neutral.Name) (b : Nat) :=
 ∀ x ∈ xs, (∀ y, r y = r x → y = x) ∧ Bound Γ r (r x) b

def sv : R2Neutral.Name → R2Neutral.Name
 | .v i => .v (i+1)
 | .ty i => .ty i
def st : R2Neutral.Name → R2Neutral.Name
 | .v i => .v i
 | .ty i => .ty (i+1)
def ev (r : Lab) (k : Nat) : Lab
 | .v 0 => fresh k
 | .v (i+1) => r (.v i)
 | .ty i => r (.ty i)
def et (r : Lab) (k : Nat) : Lab
 | .ty 0 => fresh k
 | .ty (i+1) => r (.ty i)
 | .v i => r (.v i)
theorem vr (r k x) : ev r k (sv x) = r x := by cases x <;> rfl
theorem tr (r k x) : et r k (st x) = r x := by cases x <;> rfl
theorem vs (x) : x = .v 0 ∨ ∃ a, x = sv a := by
 cases x with
 | v i => cases i with
   | zero => exact Or.inl rfl
   | succ j => exact Or.inr ⟨.v j,rfl⟩
 | ty i => exact Or.inr ⟨.ty i,rfl⟩
theorem ts (x) : x = .ty 0 ∨ ∃ a, x = st a := by
 cases x with
 | ty i => cases i with
   | zero => exact Or.inl rfl
   | succ j => exact Or.inr ⟨.ty j,rfl⟩
 | v i => exact Or.inr ⟨.v i,rfl⟩

theorem under {r k} (free : Away r k) {e : Lab} {w : R2Neutral.Name}
 {f : R2Neutral.Name → R2Neutral.Name}
 (z : e w = fresh k) (lift : ∀ x, e (f x) = r x)
 (split : ∀ x, x = w ∨ ∃ a, x = f a) {Γ Δ xs b c}
 (u : Slots Γ r xs b) (head : Bound Δ e (fresh k) c)
 (more : ∀ x, Bound Γ r (r x) b → Bound Δ e (r x) c) :
 Away e (k+1) ∧ Slots Δ e (w::xs.map f) c := by
 constructor
 · intro x j h
   rcases split x with rfl|⟨a,rfl⟩
   · rw [z]; unfold fresh; omega
   · rw [lift]; exact free _ _ (by omega)
 · intro x m
   rcases List.mem_cons.mp m with rfl|m
   · rw [z]
     refine ⟨?_,head⟩
     intro y t
     rcases split y with rfl|⟨v,rfl⟩
     · rfl
     · rw [lift] at t; exact False.elim (free _ _ (Nat.le_refl _) t)
   · obtain ⟨a,g,rfl⟩ := List.mem_map.mp m
     rw [lift]
     refine ⟨?_,more a (u a g).2⟩
     intro y t
     rcases split y with rfl|⟨v,rfl⟩
     · rw [z] at t; exact False.elim (free _ _ (Nat.le_refl _) t.symm)
     · rw [lift] at t; exact congrArg f ((u a g).1 v t)

theorem bv {r k Γ x b} (free : Away r k) (a : Ty) (bd : Bound Γ r (r x) b) :
 Bound (a::Γ) (ev r k) (r x) b := by
 intro i t h e
 cases i with
 | zero => exact False.elim (free x k (Nat.le_refl _) e.symm)
 | succ i => exact bd i t h e

theorem bt {r Γ h b} (k) (bd : Bound Γ r h b) :
 Bound (Γ.map (Ty.liftAt 0)) (et r k) h b := by
 intro i t y e
 rw [List.getElem?_map] at y
 obtain ⟨a,d,rfl⟩ := Option.map_eq_some_iff.mp y
 rw [costLift]
 exact bd i a d e

theorem underV {r k Γ xs b} (free : Away r k) (a : Ty) (u : Slots Γ r xs b) :
 Away (ev r k) (k+1) ∧ Slots (a::Γ) (ev r k) (.v 0::xs.map sv) (b+cost a) := by
 apply under free rfl (vr r k) vs u
 · intro i t h e
   cases i with
   | zero => simp at h; subst t; omega
   | succ i => exact False.elim (free _ _ (Nat.le_refl _) e)
 · intro x d i t p e
   have := bv free a d i t p e
   omega

theorem underT {r k Γ xs b} (free : Away r k) (u : Slots Γ r xs b) :
 Away (et r k) (k+1) ∧ Slots (Γ.map (Ty.liftAt 0)) (et r k) (.ty 0::xs.map st) b := by
 apply under free rfl (tr r k) ts u
 · intro i t _ e; exact False.elim (free _ _ (Nat.le_refl _) e)
 · intro _; exact bt k

end R2Split
namespace R2Split
open F17 F17.Tags17 Pure.Model17 R2Head R2Neutral

theorem riseV (i xs) : form (i+1) (xs.map sv) = (form i xs).vUp := by
 induction xs with
 | nil => rfl
 | cons x xs ih => cases x <;> simp [form,sv,ih,Spine.vUp]

theorem riseT (i xs) : form i (xs.map st) = (form i xs).tUp := by
 induction xs with
 | nil => rfl
 | cons x xs ih => cases x <;> simp [form,st,ih,Spine.tUp]

theorem lamVal {r a t h xs} (v : V r (.lam a t) = N h (stamp r xs)) (k) :
 V (ev r k) t = N h (stamp (ev r k) (.v 0 :: xs.map sv)) := by
 have p : tmE (ev r k) = push (N (fresh k) []) (tmE r) := by funext i; cases i <;> rfl
 have q : tyE (ev r k) = tyE r := rfl
 have a := congrArg (fun f => ap f (N (fresh k) [])) v
 simp only [V,val,eval (finVal t (fixed _) (change _)) (nClosed _ _),nApp (nClosed _ _)] at a
 simp only [V,p,q,stamp,List.map_cons,List.map_map,Function.comp_def,vr]
 exact a

theorem genVal {r t h xs} (v : V r (.gen t) = N h (stamp r xs)) (k) :
 V (et r k) t = N h (stamp (et r k) (.ty 0 :: xs.map st)) := by
 have p : tyE (et r k) = push (N (fresh k) []) (tyE r) := by
   funext i
   cases i with
   | zero =>
     have f : fresh k % 2 ≠ 0 := by unfold fresh; omega
     simp [tyE,et,f,push]
   | succ => rfl
 have q : tmE (et r k) = tmE r := rfl
 have a := congrArg (fun f => ap f (N (fresh k) [])) v
 simp only [V,val,eval (finVal t (change _) (fixed _)) (nClosed _ _),nApp (nClosed _ _)] at a
 simp only [V,p,q,stamp,List.map_cons,List.map_map,Function.comp_def,tr]
 exact a

def Result (n : Nat) (Γ : List Ty) (r : Lab) (m : Tm) (t : Ty) (h : Nat)
 (xs : List R2Neutral.Name) : Prop :=
 ∃ i u, r (.v i) = h ∧ Has n Γ u t ∧ Conv m u ∧ Read u (form i xs)

theorem Result.back {n Γ r m m' t h xs} (c : Conv m' m) (d : Result n Γ r m t h xs) :
 Result n Γ r m' t h xs := by
 obtain ⟨i,u,e,f,g,j⟩ := d
 exact ⟨i,u,e,f,.trans c g,j⟩

def Goal (limit : Nat) := ∀ {n Γ r k m t w xs b c},
 Away r k → Bound Γ r (r w) b → Slots Γ r xs c →
 cost t + b + c ≤ limit → Has n Γ m t → V r m = N (r w) (stamp r xs) →
 Result n Γ r m t (r w) xs

theorem atomName {r a x} (v : tag a (tyE r) = N (r x) [])
 (u : ∀ y, r y = r x → y = x) : ∃ i, a = .var i ∧ x = .ty i := by
 cases a with
 | var i =>
   simp only [tag,tyE] at v
   split at v
   · exact False.elim (notBot v.symm)
   · exact ⟨i,rfl,(u _ (nInj v).1).symm⟩
 | _ => exact False.elim (notBot v.symm)

end R2Split
namespace R2Split
open F17 F17.Tags17 Pure.Model17 R2Head R2Neutral

theorem neutralVal (r : Lab) {m} (q : Neutral m) :
 ∃ h xs, V r m = N h xs := by
 induction q with
 | @var i => exact ⟨_,[],rfl⟩
 | @app f x y ih =>
   obtain ⟨h,l,e⟩ := ih
   change ∃ _ _, ap (V r f) (V r x) = _
   rw [e,nApp (x:=V r x) (closedVal x (closedE r).1 (closedE r).2)]
   exact ⟨_,_,rfl⟩
 | @inst f a y ih =>
   obtain ⟨h,l,e⟩ := ih
   change ∃ _ _, ap (V r f) (tag a (tyE r)) = _
   rw [e,nApp (closedTag a (closedE r).1)]
   exact ⟨_,_,rfl⟩

-- Prefixes of a neutral need no assumption on their result sizes.
theorem prefixRead {l} (sub : Goal l) {n Γ r k m t w xs b c}
 (a : Away r k) (bd : Bound Γ r (r w) b) (s : Slots Γ r xs c)
 (budget : b + c ≤ l) (p : Neutral m) (h : Has n Γ m t)
 (v : V r m = N (r w) (stamp r xs)) :
 cost t ≤ b ∧ Result n Γ r m t (r w) xs := by
 induction p generalizing t xs with
 | @var i =>
   cases h with
   | var he =>
     have eq : r (.v i) = r w ∧ [] = stamp r xs := nInj v
     have en : xs = [] := by simpa [stamp] using eq.2.symm
     subst xs
     exact ⟨bd i _ he eq.1,i,_,eq.1,.var he,.refl,.var⟩
 | @app f x p ih =>
   obtain ⟨head,args,e⟩ := neutralVal r p
   change ap (V r f) (V r x) = _ at v
   rw [e,nApp (x:=V r x) (closedVal x (closedE r).1 (closedE r).2)] at v
   obtain ⟨eh,el⟩ := nInj v
   subst head
   cases xs with
   | nil => cases el
   | cons y ys =>
     simp only [stamp,List.map_cons,List.cons.injEq] at el
     have us := s y (by simp)
     have tail : Slots Γ r ys c := fun z mz => s z (List.mem_cons_of_mem _ mz)
     cases h with
     | @app n1 Γ1 f1 x1 u q hf hx =>
       obtain ⟨bound,i,m,hi,hm,ef,rf⟩ := ih tail hf (e.trans (congrArg _ el.2))
       simp only [cost] at bound
       have nil : Slots Γ r [] 0 := by intro _ z; cases z
       have small : cost u + c + 0 ≤ l := by omega
       obtain ⟨j,z,hj,hz,ex,rx⟩ := sub a us.2 nil small hx el.1
       have eq : R2Neutral.Name.v j = y := us.1 _ hj
       subst y
       exact ⟨by omega,i,_,hi,.app hm hz,.app ef ex,.app rf rx⟩
 | @inst f u p ih =>
   obtain ⟨head,args,e⟩ := neutralVal r p
   change ap (V r f) (tag u (tyE r)) = _ at v
   rw [e,nApp (closedTag u (closedE r).1)] at v
   obtain ⟨eh,el⟩ := nInj v
   subst head
   cases xs with
   | nil => cases el
   | cons y ys =>
     simp only [stamp,List.map_cons,List.cons.injEq] at el
     obtain ⟨j,rfl,rfl⟩ := atomName el.1 (s y (by simp)).1
     have tail : Slots Γ r ys c := fun z mz => s z (List.mem_cons_of_mem _ mz)
     cases h with
     | inst hf hu =>
       obtain ⟨bound,i,m,hi,hm,ef,rf⟩ := ih tail hf (e.trans (congrArg _ el.2))
       simp only [cost] at bound
       exact ⟨by rw [costAt]; omega,i,_,hi,.inst hm hu,.inst _ ef,.inst rf⟩

end R2Split
namespace R2Split
open F17 F17.Tags17 Pure.Model17 R2Head R2Neutral

theorem pos (t) : 0 < cost t := by cases t <;> simp [cost]

theorem reflect (l) : Goal l := by
 induction l with
 | zero =>
   intro n Γ r k m t w xs b c _ _ _ small
   have := pos t
   omega
 | succ l ih =>
   intro n Γ r k m t w xs b c free bd slots small h v
   obtain ⟨y,g,eq,q⟩ := expose h v
   have vy := (vEq eq).symm.trans v
   apply Result.back eq
   cases q with
   | ne p =>
     have := pos t
     exact (prefixRead ih free bd slots (by omega) p g vy).2
   | @lam a m =>
     cases g with
     | lam ok f =>
       obtain ⟨away,s⟩ := underV free a slots
       have d : Bound (a::Γ) (ev r k) (ev r k (sv w)) b := by rw [vr]; exact bv free a bd
       have e := lamVal vy k
       rw [← vr r k w] at e
       simp only [cost] at small
       obtain ⟨i,x,head,gx,ex,hx⟩ := ih away d s (by omega) f e
       rw [vr] at head
       cases i with
       | zero => exact False.elim (free w _ (Nat.le_refl _) head.symm)
       | succ i =>
         rw [form,riseV] at hx
         exact ⟨i,_,head,.lam ok gx,.lam _ ex,.lam hx⟩
   | @gen m =>
     cases g with
     | gen f =>
       obtain ⟨away,s⟩ := underT free slots
       have d : Bound (Γ.map (Ty.liftAt 0)) (et r k) (et r k (st w)) b := by
         rw [tr]; exact bt _ bd
       have e := genVal vy k
       rw [← tr r k w] at e
       simp only [cost] at small
       obtain ⟨i,x,head,gx,ex,hx⟩ := ih away d s (by omega) f e
       rw [tr] at head
       rw [form,riseT] at hx
       exact ⟨i,_,head,.gen gx,.gen ex,.gen hx⟩

#print axioms reflect
end R2Split
namespace R2Split
open F17 F17.Tags17 Pure.Model17 R2Head R2Neutral F17.CutSub

def count (i : Nat) : Tm → Nat
 | .var j => if j=i then 1 else 0
 | .app f u => count i f + count i u
 | .inst f _ => count i f
 | .lam _ b => count (i+1) b
 | .gen b => count i b

theorem ignoreVar {m i} (no : count i m = 0) (ξ : Env) {r s : Env}
 (same : ∀ j, j ≠ i → r j = s j) : val m ξ r = val m ξ s := by
 induction m generalizing ξ i r s with
 | var j =>
   by_cases e : j = i
   · simp [count,e] at no
   · exact same _ e
 | app f u left right =>
   simp only [count,Nat.add_eq_zero_iff] at no
   simp only [val,left no.1 ξ same,right no.2 ξ same]
 | inst f t g => exact congrArg (fun x => ap x (tag t ξ)) (g no ξ same)
 | lam t b g =>
   apply congrArg absD
   funext x
   apply g (i:=i+1) no
   intro j ne
   cases j with
   | zero => rfl
   | succ j => exact same _ (by omega)
 | gen b g =>
   apply congrArg absD
   funext x
   exact g no _ same

theorem occurs {m i} (h : Conv m (.var i)) : 0 < count i m := by
 by_cases z : count i m = 0
 · let r : Env := fun _ => N 3 []
   let s : Env := fun j => if j=i then bot else N 3 []
   let e : Env := fun _ => bot
   have a : Valid r := fun _ => nClosed _ _
   have b : Valid s := by intro j; unfold s; split; exact cb; exact nClosed _ _
   have c : Valid e := fun _ => cb
   have f : r i = s i := (sound h c a).symm.trans
     ((ignoreVar z e (r:=r) (s:=s) (by intro j jn; simp [s,r,jn])).trans (sound h c b))
   simp [s,r,notBot] at f
 · omega

theorem oneName {m i j} (a : Conv m (.var i)) (b : Conv m (.var j)) : i = j :=
 (nInj (sound (a.symm.trans b) (ξ:=fun _ => bot) (ρ:=fun i => N i [])
    (fun _ => cb) (fun _ => nClosed _ _))).1

def weight : List Ty → Nat
 | [] => 0
 | t::l => cost t + weight l
theorem upper {Γ : List Ty} {i : Nat} {a} (he : Γ[i]? = some a) : cost a ≤ weight Γ := by
 induction Γ generalizing i with
 | nil => simp at he
 | cons t l ih =>
   cases i with
   | zero => simp at he; subst t; simp [weight]
   | succ i => have := ih (i:=i) he; rw [weight]; omega

def names (σ : Nat → Nat) : Terms := fun i => .var (σ i)
def mark (σ : Nat → Nat) (k : Nat) : Lab
 | .v i => 2*σ i
 | .ty _ => 2*k

theorem measure {τ σ m k} (eq : Conv (subst τ (names σ) m) (.var k)) :
 V (mark σ k) m = N (2*k) [] := by
 have z := sound eq (ξ:=fun _ => bot) (ρ:=fun i => N (2*i) [])
    (fun _ => cb) (fun _ => nClosed _ _)
 rw [evaluate] at z
 have ty : labels τ (fun _ => bot) = tyE (mark σ k) := by
   funext i
   unfold labels tyE
   simp only [mark,Nat.mul_mod_right,if_true]
   cases τ i <;> rfl
 rw [ty] at z
 exact z

theorem choose {Γ n t m σ k} (h : Has n Γ m t) (v : V (mark σ k) m = N (2*k) []) :
 ∃ i, σ i = k ∧ Γ[i]? = some t ∧ Conv m (.var i) ∧ 0 < count i m ∧
   ∀ j, Conv m (.var j) → j = i := by
 have away : Away (mark σ k) 0 := by
   intro x j _
   cases x <;> simp only [mark,fresh] <;> omega
 have b : Bound Γ (mark σ k) (mark σ k (.ty 0)) (weight Γ) := fun _ _ a _ => upper a
 have nil : Slots Γ (mark σ k) [] 0 := by intro _ z; cases z
 obtain ⟨i,x,e,g,c,r⟩ := reflect _ away b nil (Nat.le_refl _) h v
 obtain ⟨hi,u⟩ := sameDeclaration r g
 have q := c.trans u
 simp only [mark] at e
 exact ⟨i,by omega,hi,q,occurs q,fun j y => oneName y q⟩

theorem split {Γ n t m τ σ k} (h : Has n Γ m t)
 (eq : Conv (subst τ (names σ) m) (.var k)) :
 ∃ i, σ i = k ∧ Γ[i]? = some t ∧ Conv m (.var i) ∧ 0 < count i m ∧
   ∀ j, Conv m (.var j) → j = i :=
 choose h (measure eq)

#print axioms split
end R2Split
namespace R2Split
open F17 R2Head R2Neutral FirstPass

theorem agree {x y i j}
 (a : Conv x (.var i)) (b : Conv y (.var j)) (u : Pure.Conv (F17.erase x) (F17.erase y)) :
 i = j := by
 have c : Pure.Conv (.var i) (.var j) := (erase_conv a).symm.trans (u.trans (erase_conv b))
 have e := Pure.Model17.sound c (ρ:=fun l => N l []) (fun _ => nClosed _ _)
 exact (nInj e).1

theorem deterministic {p q i j z w} (a : Hit p q i z) (b : Hit p q j w) : i = j ∧ z = w := by
 induction a with
 | done =>
   cases b with
   | done => exact ⟨rfl,rfl⟩
   | more e => cases e
 | more h _ f =>
   cases b with
   | done => cases h
   | more g d =>
     obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans g))
     exact f d

theorem length {d j z} (a : Shape d j z) : z.length = width d := by
 induction a <;> simp_all [width]

theorem exactHead {d p i j} (a : Visit d p i j) :
 ∃ z, Hit p (probes j d) i z ∧ Shape d j z ∧ z.length = width d ∧
    ∀ k w, Hit p (probes j d) k w → k = i ∧ w = z := by
 cases a with
 | head h s _ => exact ⟨_,h,s,length s,fun _ _ w => deterministic w h⟩

def env (Γ : List Ty) (i : Nat) :=
 FirstPass.V.ref i (at0 A.ext (Γ[i]?.getD (.var 0)))

theorem openView {Γ n m t i} (h : Has n Γ m t) (eq : Γ[i]? = some t)
 (c : Conv m (.var i)) {j : Nat} (fresh : Γ.length ≤ j) :
 Visit t (.code m A.ext P.ref) i j := by
 have a : Safe A.ext := fun _ => trivial
 have b : Atomic A.ext := fun _ => trivial
 have lt : i < j := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp eq).choose fresh
 have w : W (.code m A.ext (env Γ)) (at0 A.ext t) := by
   refine .code h a ?_
   intro k u e
   simp only [env,e,Option.getD_some]
   exact .ref (well a 0 u)
 have old : Uses (Own i j (at0 A.ext t)) (.code m A.ext (env Γ)) := by
   refine .code h.bound ?_
   intro k p
   refine .ref ⟨by omega,?_⟩
   intro kk; subst k
   simp [eq]
 have v := F17.Tags17.sound c (ξ:=tyEnv A.ext) (ρ:=fun k => N (2*k) [])
    (fun _ => tvClosed _) (fun _ => nClosed _ _)
 exact visitAt _ (Nat.le_refl _) a b a b lt w old v

theorem contributing {Γ n t m τ σ k} (h : Has n Γ m t)
 (eq : Conv (F17.CutSub.subst τ (names σ) m) (.var k))
 (markOnce : ∀ i, count i m ≤ 1) :
 ∃ i, σ i = k ∧ Γ[i]? = some t ∧ count i m = 1 ∧ Conv m (.var i) ∧
  (∀ j, Conv m (.var j) → j = i) ∧
  ∀ j, Γ.length ≤ j → Visit t (.code m A.ext P.ref) i j := by
 obtain ⟨i,e,u,c,mv,q⟩ := R2Split.split h eq
 exact ⟨i,e,u,by have := markOnce i; omega,c,q,fun _ b => openView h u c b⟩

#print axioms agree
#print axioms exactHead
#print axioms contributing
end R2Split
namespace R2Split
open F17 F17.Tags17 Pure.Model17 R2Head FirstPass F17.CutSub

-- Interpret all free type parameters by the empty tag.
def emptyE : Pure.Model17.Env := fun _ => bot
theorem emptyTag (a) : tag a emptyE = bot := by cases a <;> rfl
theorem emptyPush : push bot emptyE = emptyE := by funext i; cases i <;> rfl

def bare : P → D
 | .ref i => N (2*i) []
 | .code m _ e => val m emptyE (fun i => bare (e i))
def slot : Q → D
 | .arg p => bare p
 | .inst _ => bot
def chain (x : D) (l : Qs) := (l.map slot).foldl ap x

theorem bareClosed (p) : Closed (bare p) := by
 induction p with
 | ref => exact nClosed _ _
 | code _ _ _ ih => exact closedVal _ (fun _ => cb) ih
theorem slotClosed (q) : Closed (slot q) := by
 cases q with
 | arg => exact bareClosed _
 | inst => exact cb
theorem barePush (e : Nat → P) (x) :
 (fun i => bare (add e x i)) = push (bare x) (fun i => bare (e i)) := by
 funext i; cases i <;> rfl

theorem changeStep {p l y u} (t : tick p l = some (y,u)) :
 chain (bare p) l = chain (bare y) u := by
 cases p with
 | ref => cases t
 | code m s e =>
   cases m with
   | var | app => cases t; rfl
   | inst =>
     simp only [tick, Option.some.injEq, Prod.mk.injEq] at t
     obtain ⟨rfl,rfl⟩ := t
     simp [chain,bare,val,slot,emptyTag]
   | lam a b =>
     cases l with
     | nil => cases t
     | cons q l =>
       cases q with
       | inst => cases t
       | arg x =>
         simp only [tick, Option.some.injEq, Prod.mk.injEq] at t
         obtain ⟨rfl,rfl⟩ := t
         simp only [chain,List.map_cons,List.foldl_cons,bare,val,slot,barePush]
         rw [eval (finVal b (fixed _) (change _)) (bareClosed x)]
   | gen b =>
     cases l with
     | nil => cases t
     | cons q l =>
       cases q with
       | arg => cases t
       | inst a =>
         simp only [tick, Option.some.injEq, Prod.mk.injEq] at t
         obtain ⟨rfl,rfl⟩ := t
         simp only [chain,List.map_cons,List.foldl_cons,bare,val,slot]
         rw [eval (finVal b (change _) (fixed _)) cb,emptyPush]

theorem follow {p l i z} (h : Hit p l i z) :
 chain (bare p) l = chain (bare (.ref i)) z := by
 induction h with
 | done => rfl
 | more t _ ih => exact (changeStep t).trans ih

theorem listVal (h xs l) : chain (N h xs) l = N h ((l.map slot).reverse ++ xs) := by
 induction l generalizing xs with
 | nil => rfl
 | cons q l ih =>
   change chain (ap (N h xs) (slot q)) l = _
   rw [nApp (slotClosed q),ih]
   simp

theorem next {p d j z i k c r w s} (h : Hit p (probes j d) i z)
 (value : bare p = N (2*i) []) (x : Pick s d z k c r w) :
 bare w = N (2*(j+k)) [] := by
 have f := follow h
 rw [value,bare,listVal,listVal] at f
 have eq : z.map slot = (probes j d).map slot := by
   simpa using congrArg List.reverse (nInj f).2.symm
 clear h f value
 induction x generalizing j with
 | here =>
   simp only [prArr,List.map_cons,List.cons.injEq] at eq
   exact eq.1
 | later _ ih =>
   simp only [prArr,List.map_cons,List.cons.injEq] at eq
   simpa [Nat.add_assoc,Nat.add_comm 1] using ih (j:=j+1) eq.2
 | all _ _ ih =>
   simp only [prAll,List.map_cons,List.cons.injEq] at eq
   simpa [Nat.add_assoc,Nat.add_comm 1] using ih (j:=j+1) eq.2

theorem unpacked {p m} (h : Unpack p m) :
 val m emptyE (fun i => N (2*i) []) = bare p := by
 induction h with
 | ref => rfl
 | @code m s e a r _ ih =>
   have k : labels a emptyE = emptyE := funext fun i => emptyTag (a i)
   have q : values r emptyE (fun i => N (2*i) []) = fun i => bare (e i) := funext ih
   rw [evaluate,k,q]
   rfl

theorem unpackValue {p m τ σ k} (u : Unpack p (subst τ (names σ) m))
 (value : bare p = N (2*k) []) : V (mark σ k) m = N (2*k) [] := by
 have e := (unpacked u).trans value
 rw [evaluate] at e
 have a : labels τ emptyE = tyE (mark σ k) := by
   funext i
   simp only [labels,emptyTag,tyE,mark,Nat.mul_mod_right,if_true]
 rw [a] at e
 exact e

end R2Split
namespace R2Split
open F17 F17.Tags17 Pure.Model17 R2Head FirstPass F17.CutSub

def Identifies (p : P) (k : Nat) : Prop :=
 ∀ {Γ n t m τ σ}, Has n Γ m t → Unpack p (subst τ (names σ) m) →
 ∃ i, σ i = k ∧ Γ[i]? = some t ∧ Conv m (.var i) ∧ 0 < count i m ∧
    (∀ j, Conv m (.var j) → j = i) ∧
    (∀ j, Γ.length ≤ j → Visit t (.code m A.ext P.ref) i j)

theorem idAt {p k} (v : bare p = N (2*k) []) : Identifies p k := by
 intro Γ n t m τ σ h u
 obtain ⟨i,e,d,c,f,q⟩ := choose h (unpackValue u v)
 exact ⟨i,e,d,c,f,q,fun _ b => openView h d c b⟩

-- The hit is shared by every pick. The environments of Pick may differ.
inductive Tree : Ty → P → Nat → Nat → Prop where
 | node {d p i j z} : Identifies p i → Hit p (probes j d) i z →
     Shape d j z → z.length = width d →
     (∀ s k c r w, Pick s d z k c r w → Tree c w (j+k) (j+width d)) → Tree d p i j

theorem allPicks {p d i j} (v : Visit d p i j) (h : bare p = N (2*i) []) :
 Tree d p i j := by
 induction v with
 | @head d p i j z t s _ ih =>
   refine .node (idAt h) t s (length s) ?_
   intro r k c b w x
   obtain ⟨_,a,f⟩ := pickAgain x base
   exact ih k c a w f (R2Split.next t h x)

theorem openTree {Γ n m t i} (h : Has n Γ m t) (c : Conv m (.var i))
 {j : Nat} (fresh : Γ.length ≤ j) :
 Tree t (.code m A.ext P.ref) i j := by
 have z := F17.Tags17.sound c (ξ:=emptyE) (ρ:=fun k => N (2*k) [])
   (fun _ => cb) (fun _ => nClosed _ _)
 have u : Unpack (.code m A.ext P.ref) (subst Ty.var (names id) m) :=
   .code (fun i => .ref)
 have v : bare (.code m A.ext P.ref) = N (2*i) [] := z
 obtain ⟨k,e,a,_,_,_,b⟩ := idAt v h u
 change k = i at e
 subst k
 exact allPicks (b _ fresh) v

theorem rootTree {u v : Ty} {e d : Tm}
 (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
 (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
 Tree u (FirstPass.erase (root u v e d)) 0 1 ∧ Recorded u base base (root u v e d) 0 1 0 := by
 have z := F17.Tags17.sound raw (ξ:=emptyE) (ρ:=fun _ => N 0 [])
   (fun _ => cb) (fun _ => nClosed _ _)
 exact ⟨allPicks (ordinary he hd raw) z, fromRaw he hd raw⟩

#print axioms openTree
#print axioms rootTree
end R2Split
namespace R2Split
open F17 F17.Tags17 Pure.Model17 R2Head R2Neutral FirstPass

inductive Exact : Qs → Tm → Tm → Prop where
 | nil {x} : Exact [] x x
 | arg {x y z p l} : Unpack p y → Exact l (.app x y) z → Exact (.arg p::l) x z
 | inst {x z i l} : Exact l (.inst x (.var i)) z → Exact (.inst (.ext i)::l) x z

theorem forget {l x z} (s : Exact l x z) : Apply l x z := by
 induction s with
 | nil => exact .nil
 | arg u _ f => exact .arg u f
 | inst _ f => exact .inst f

def tags : Lab
 | .v i => 2*i
 | .ty i => 2*i+1
theorem uniqueTag {i a} (z : tag a (tyE tags) = N (2*i+1) []) : a = .var i := by
 have u : ∀ y, tags y = tags (.ty i) → y = .ty i := by
   intro y e
   cases y with
   | v j => simp only [tags] at e; omega
   | ty j => simp only [tags] at e; congr 1; omega
 obtain ⟨j,rfl,w⟩ := atomName z u
 cases w; rfl

theorem tagVar (i) : tag (.var i) (tyE tags) = N (2*i+1) [] := by
 change (if (2*i+1)%2 = 0 then bot else N (2*i+1) []) = _
 exact if_neg (by omega)

theorem onProbes {j d x y i xs} (p : Exact (probes j d) x y) (h : V tags x = N i xs) :
 V tags y = N i (((probes j d).map argVal).reverse ++ xs) := by
 induction d generalizing j x xs with
 | var =>
   change Exact [] x y at p
   cases p
   exact h
 | arr a b _ ih =>
   rw [prArr] at p ⊢
   cases p with
   | arg q p =>
     cases q
     have v : V tags (.app x (.var j)) = N i (N (2*j) [] :: xs) := by
       change ap (V tags x) (N (2*j) []) = _
       rw [h,nApp (nClosed _ _)]
     simpa [argVal,den] using ih p v
 | all b ih =>
   rw [prAll] at p ⊢
   cases p with
   | inst q =>
     have v : V tags (.inst x (.var j)) = N i (N (2*j+1) [] :: xs) := by
       change ap (V tags x) (tag (.var j) (tyE tags)) = _
       rw [h,tagVar,nApp (nClosed _ _)]
     simpa [argVal,R2Head.tv] using ih q v

theorem exactFields {l d j x y i xs} (s : Shape d j l) (p : Apply l x y)
 (h : V tags x = N i xs) :
 ∃ z : List D, V tags y = N i (z.reverse ++ xs) ∧
      (z = (probes j d).map argVal → Exact l x y) := by
 induction s generalizing x xs with
 | endAt => cases p; exact ⟨[],h,fun _ => .nil⟩
 | @app a b j w l s ih =>
   cases p with
   | @arg _ u _ _ _ q p =>
     have v : V tags (.app x u) = N i (V tags u :: xs) := by
       change ap (V tags x) (V tags u) = _
       rw [h,nApp (x:=V tags u) (closedVal u (closedE _).1 (closedE _).2)]
     obtain ⟨z,e,g⟩ := ih p v
     refine ⟨V tags u :: z,by simpa using e,?_⟩
     intro z'
     rw [prArr,List.map_cons] at z'
     exact .arg q (g (List.cons.inj z').2)
 | @inst b j l s ih =>
   cases p with
   | @inst _ _ _ a _ q =>
     have v : V tags (.inst x a) = N i (tag a (tyE tags) :: xs) := by
       change ap (V tags x) (tag a (tyE tags)) = _
       rw [h,nApp (closedTag _ (closedE _).1)]
     obtain ⟨z,e,g⟩ := ih q v
     refine ⟨tag a (tyE tags) :: z,by simpa using e,?_⟩
     intro z'
     rw [prAll,List.map_cons] at z'
     obtain ⟨u,r⟩ := List.cons.inj z'
     have eq : a = .var j := uniqueTag u
     subst a
     exact .inst (g r)

theorem exactAfter {x i d j l y r} (e : Conv x (.var i)) (p : Exact (probes j d) x y)
 (c : Conv y r) (h : Apply l (.var i) r) (s : Shape d j l) : Exact l (.var i) r := by
 have xval : V tags x = N (2*i) [] := vEq e
 have yval := onProbes p xval
 obtain ⟨z,zval,ok⟩ := exactFields s h (show V tags (.var i) = N (2*i) [] from rfl)
 have m := nInj (zval.symm.trans ((vEq c).symm.trans yval))
 apply ok
 simpa using congrArg List.reverse m.2

end R2Split
namespace R2Split
open F17 F17.CutSub FirstPass R2Head

theorem tyUnique {n Γ m a b} (h : Has n Γ m a) (p : Has n Γ m b) : a = b := by
 induction h generalizing b with
 | var e => cases p with | var f => exact Option.some.inj (e.symm.trans f)
 | app _ _ ih _ => cases p with | app f _ => exact (Ty.arr.inj (ih f)).2
 | inst _ _ ih =>
   cases p with
   | inst f w => rw [Ty.all.inj (ih f)]
 | lam _ _ ih => cases p with | lam _ f => rw [ih f]
 | gen _ ih => cases p with | gen f => rw [ih f]

theorem increase {n t} (ok : Ty.ok n t) : Ty.ok (n+1) t := by
 induction t generalizing n with
 | var i => exact Nat.lt_succ_of_lt ok
 | arr _ _ a b => exact ⟨a ok.1,b ok.2⟩
 | all _ g => exact g (n:=n+1) ok

theorem extend {n Γ m t} (h : Has n Γ m t) (a) : Has (n+1) (Γ ++ [a]) m t := by
 induction h generalizing a with
 | var e =>
   apply Has.var
   rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose]
   exact e
 | app _ _ f x => exact .app (f a) (x a)
 | lam v _ f => exact .lam (increase v) (f a)
 | inst _ v f => exact .inst (f a) (increase v)
 | gen _ f =>
   apply Has.gen
   rw [List.map_append]
   exact f _

-- Only the written constructors are needed for supplying the probes.
inductive Keeps : Ty → Ty → Prop where
 | var {i t} : Keeps (.var i) t
 | arr {a b u v} : Keeps a u → Keeps b v → Keeps (.arr a b) (.arr u v)
 | all {b t} : Keeps b t → Keeps (.all b) (.all t)

theorem keepId (d) : Keeps d d := by
 induction d with
 | var => exact .var
 | arr _ _ l r => exact .arr l r
 | all _ f => exact .all f

theorem keepPut {d t} (p : Keeps d t) (k a) : Keeps d (Ty.put k a t) := by
 induction p generalizing k a with
 | var => exact .var
 | arr _ _ l r => exact .arr (l k a) (r k a)
 | all _ f => exact .all (f (k+1) (a.liftAt 0))

def Next (Δ Γ : List Ty) := ∀ (i : Nat) a, Γ[i]? = some a → Δ[i]? = some a
theorem later {Γ Δ a} (p : Next Δ (Γ ++ [a])) : Next Δ Γ := by
 intro i t h
 apply p
 rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
 exact h

theorem supply {j Γ x d t} (e : Γ.length = j) (h : Has j Γ x t) (k : Keeps d t) :
 ∃ Δ : List Ty, ∃ z b, Δ.length = j + width d ∧ Next Δ Γ ∧ Exact (probes j d) x z ∧
   Has (j+width d) Δ z b := by
 induction d generalizing j Γ x t with
 | var => exact ⟨_,_,_,e,fun _ _ m => m,.nil,h⟩
 | arr a b _ ih =>
   cases k with
   | @arr _ _ u v l r =>
     have w : Has (j+1) (Γ++[u]) (.var j) u := by
       apply Has.var
       rw [←e]
       simp
     obtain ⟨Δ,z,r,p,q,s,g⟩ := ih (by simp [e]) (.app (extend h u) w) r
     rw [prArr,width,←Nat.add_assoc, Nat.add_right_comm j (width b) 1]
     exact ⟨_,_,_,p,later q,.arg .ref s,g⟩
 | all b ih =>
   cases k with
   | @all _ t m =>
     have w : Ty.ok (j+1) (.var j) := Nat.lt_succ_self j
     obtain ⟨Δ,z,r,p,q,s,g⟩ := ih (by simp [e])
       (.inst (extend h (.all (.var 0))) w) (keepPut m 0 (.var j))
     rw [prAll,width,←Nat.add_assoc, Nat.add_right_comm j (width b) 1]
     exact ⟨_,_,_,p,later q,.inst s,g⟩

end R2Split
namespace R2Split
open F17 F17.CutSub FirstPass R2Head

theorem arrive {p l m x n Γ t i z} (st : Hit p l i z)
 (d : Unpack p m) (s : Apply l m x) (h : Has n Γ x t) :
 ∃ y, Has n Γ y t ∧ Conv x y ∧ Apply z (.var i) y := by
 induction st generalizing m x with
 | done => cases d; exact ⟨_,h,.refl,s⟩
 | more e _ ih =>
   cases d with
   | ref => cases e
   | @code m r b a v env =>
     cases m with
     | var i =>
       cases e
       exact ih (env i) s h
     | app f u =>
       cases e
       exact ih (.code (m:=f) (a:=a) env) (.arg (.code (m:=u) (a:=a) env) s) h
     | inst f u =>
       cases e
       exact ih (.code (m:=f) (a:=a) env) (.inst (a:=onTy a u) s) h
     | lam t m =>
       cases s with
       | nil | inst => cases e
       | @arg _ y _ w l z rest =>
         cases e
         obtain ⟨j,u,g,k⟩ := move rest h (.beta (onTy a t) (subst a (keepTm v) m) y)
             (fun _ => betaV)
         rw [contractV] at u
         have en : ∀ i, Unpack (add b w i) (add v y i) := by
           intro i; cases i with
           | zero => exact z
           | succ i => exact env i
         obtain ⟨q,qh,qc,qw⟩ := ih (.code en) u g
         exact ⟨_,qh,.trans k qc,qw⟩
     | gen m =>
       cases s with
       | nil | arg => cases e
       | @inst _ _ w y l rest =>
         cases e
         obtain ⟨j,u,g,k⟩ := move rest h (.betaTy (subst (keepTy a) (across v) m) y)
             (fun _ => betaT)
         rw [contractT] at u
         obtain ⟨q,qh,qc,qw⟩ := ih (.code env) u g
         exact ⟨_,qh,.trans k qc,qw⟩

inductive Held : Qs → Tm → Tm → Nat → Tm → Prop where
 | now {x y p l z} : Unpack p y → Apply l (.app x y) z → Held (.arg p::l) x z 0 y
 | app {x y p l z i m} : Unpack p y → Held l (.app x y) z i m → Held (.arg p::l) x z (i+1) m
 | inst {x a b l z i m} : Held l (.inst x a) z i m → Held (.inst b::l) x z (i+1) m

theorem get {n Γ x z t a s d l k c r w} (u : Has n Γ z a) (p : Pick s d l k c r w)
 (app : Apply l x z) (h : Has n Γ x t) (same : Keeps d t) :
 ∃ y b, Unpack w y ∧ Held l x z k y ∧ Has n Γ y b ∧ Keeps c b := by
 induction p generalizing x t with
 | here =>
   cases app with
   | arg e f =>
     obtain ⟨_,v⟩ := stTy f u
     cases v with
     | app g r =>
       cases tyUnique h g
       cases same with
       | arr left _ => exact ⟨_,_,e,.now e f,r,left⟩
 | later _ ih =>
   cases app with
   | arg e f =>
     obtain ⟨_,v⟩ := stTy f u
     cases v with
     | app g r =>
       cases tyUnique h g
       cases same with
       | arr _ right =>
         obtain ⟨_,_,e',p',h',k'⟩ := ih f (.app g r) right
         exact ⟨_,_,e',.app e p',h',k'⟩
 | all _ _ ih =>
   cases app with
   | inst f =>
     obtain ⟨_,v⟩ := stTy f u
     cases v with
     | inst g r =>
       cases tyUnique h g
       cases same with
       | all more =>
         obtain ⟨_,_,e',p',h',k'⟩ := ih f (.inst g r) (keepPut more 0 _)
         exact ⟨_,_,e',.inst p',h',k'⟩

end R2Split
namespace R2Split
open F17 F17.CutSub FirstPass R2Head

theorem unpackId {p x} (u : Unpack p x) :
 Unpack p (subst Ty.var (names id) x) := by
 change Unpack p (subst Ty.var Tm.var x)
 rw [idTm]
 exact u

-- One ordinary term and one final mixed application at each node.
mutual
inductive Actual : Ty → P → Nat → Nat → List Ty → Tm → Ty → Prop where
 | node {d p i j} {Γ : List Ty} {x t z} {Δ : List Ty} {y r b} :
     Γ.length = j → Has j Γ x t → Unpack p x → Keeps d t →
     Γ[i]? = some t → Conv x (.var i) → 0 < count i x → Identifies p i →
     Hit p (probes j d) i z → Shape d j z → z.length = width d →
     Δ.length = j + width d → Next Δ Γ →
     Exact (probes j d) x y → Has (j+width d) Δ y b →
     Exact z (.var i) r → Has (j+width d) Δ r b → Conv y r →
     (∀ s k c a w, Pick s d z k c a w →
       ActualSlot z i r k c w j d Δ) →
     Actual d p i j Γ x t
inductive ActualSlot : Qs → Nat → Tm → Nat → Ty → P → Nat → Ty → List Ty → Prop where
 | found {z i r k c w j d Δ m u} : Held z (.var i) r k m →
     Actual c w (j+k) (j+width d) Δ m u → ActualSlot z i r k c w j d Δ
end

theorem reify {d p i j} {Γ : List Ty} {x t} (a : Tree d p i j)
 (n : Γ.length = j) (h : Has j Γ x t) (u : Unpack p x) (keep : Keeps d t) :
 Actual d p i j Γ x t := by
 induction a generalizing Γ x t with
 | @node d p i j z identifies hit shape len _ ih =>
   obtain ⟨q,e,g,c,v,_,_⟩ := identifies h (unpackId u)
   change q = i at e
   subst q
   obtain ⟨Δ,y,b,l,a,s,f⟩ := supply n h keep
   obtain ⟨r,well,eq,actual⟩ := arrive hit u (forget s) f
   refine .node n h u keep g c v identifies hit shape len l a s f (exactAfter c s eq actual shape) well eq ?_
   intro o k child env w pick
   obtain ⟨m,t',packing,held,wf,same⟩ := get well pick actual (.var (a _ _ g)) keep
   exact .found held (ih o k child env w pick l wf packing same)

theorem substAgree {m k} (h : Tm.bound k m) {r s : Terms} (a : Types)
 (e : ∀ i, i < k → r i = s i) : subst a r m = subst a s m := by
 induction m generalizing k a r s with
 | var i => exact e i h
 | app f x g u => simp only [subst,g h.1 a e,u h.2 a e]
 | inst f t g => simp only [subst,g h a e]
 | gen m g =>
   apply congrArg Tm.gen
   exact g h _ (fun i hi => congrArg (Tm.liftTy 0) (e i hi))
 | lam t m g =>
   apply congrArg (Tm.lam _)
   apply g h
   intro i p
   cases i with
   | zero => rfl
   | succ i => exact congrArg (Tm.liftAt 0) (e i (by omega))

theorem closeOk {t m} (h : Has 0 [] m t) : Unpack (FirstPass.erase (close m)) m := by
 let r : Terms := fun _ => .var 0
 have u : Unpack (FirstPass.erase (close m)) (subst Ty.var r m) := .code (fun _ => .ref)
 have e : subst Ty.var r m = m :=
   (substAgree h.bound Ty.var (s:=Tm.var) (by intro i p; cases p)).trans (idTm m)
 rw [e] at u
 exact u

theorem appOk {p q x y} (f : Unpack (FirstPass.erase p) x) (g : Unpack (FirstPass.erase q) y) :
 Unpack (FirstPass.erase (applyV p q)) (.app x y) := by
 refine Unpack.code (m:=.app (.var 1) (.var 0)) (a:=Ty.var) (r:=add (fun _ => x) y) ?_
 intro i
 cases i with
 | zero => exact g
 | succ => exact f

theorem total {u v : Ty} {e d : Tm}
 (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
 (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
 Actual u (FirstPass.erase (root u v e d)) 0 1 [u] (.app d (.app e (.var 0))) u ∧
 Recorded u base base (root u v e d) 0 1 0 := by
 obtain ⟨o,r⟩ := rootTree he hd raw
 have w : Has 1 [u] (.app d (.app e (.var 0))) u :=
   .app (extend hd u) (.app (extend he u) (.var rfl))
 refine ⟨reify o rfl w ?_ (keepId u),r⟩
 apply appOk (closeOk hd)
 exact appOk (p:=close e) (q:=.ref 0 (at0 base u)) (closeOk he) .ref

theorem openActual {Γ : List Ty} {j m t i} (n : Γ.length = j) (h : Has j Γ m t) (c : Conv m (.var i)) :
 Actual t (.code m A.ext P.ref) i j Γ m t := by
 have v := openTree h c (j:=j) (Nat.le_of_eq n)
 have u := Unpack.code (m:=m) (a:=Ty.var) (r:=Tm.var) (s:=A.ext) (e:=P.ref) (fun _ => .ref)
 rw [idTm] at u
 exact reify v n h u (keepId _)

#print axioms total
#print axioms openActual
end R2Split
namespace R2Split
open F17 FirstPass

theorem tyMono {n k t} (ok : Ty.ok n t) (le : n ≤ k) : Ty.ok k t := by
 induction t generalizing n k with
 | var _ => exact Nat.lt_of_lt_of_le ok le
 | arr _ _ f g => exact ⟨f ok.1 le,g ok.2 le⟩
 | all _ f => exact f ok (Nat.succ_le_succ le)

theorem pad {n Γ x t} (h : Has n Γ x t) {k Δ} (le : n ≤ k) (e : Next Δ Γ) :
 Has k Δ x t := by
 induction h generalizing k Δ with
 | var v => exact .var (e _ _ v)
 | app _ _ f g => exact .app (f le e) (g le e)
 | inst _ o f => exact .inst (f le e) (tyMono o le)
 | lam o _ f =>
   apply Has.lam (tyMono o le)
   apply f le
   intro i a w
   cases i with
   | zero => exact w
   | succ i => exact e i a w
 | gen _ f =>
   apply Has.gen
   apply f (Nat.succ_le_succ le)
   intro i a w
   rw [List.getElem?_map] at w ⊢
   obtain ⟨a,h,rfl⟩ := Option.map_eq_some_iff.mp w
   simp [e _ _ h]

theorem arbitrary {Γ n m t i} (h : Has n Γ m t) (c : Conv m (.var i))
 {j : Nat} (types : n ≤ j) (terms : Γ.length ≤ j) :
 ∃ Δ, Next Δ Γ ∧ Actual t (.code m A.ext P.ref) i j Δ m t := by
 let Δ := Γ ++ List.replicate (j-Γ.length) (Ty.all (.var 0))
 have l : Δ.length = j := by simp [Δ]; omega
 have e : Next Δ Γ := by
   intro i a h
   unfold Δ
   rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose]
   exact h
 exact ⟨Δ,e,openActual l (pad h types e) c⟩

#print axioms arbitrary
end R2Split

````
