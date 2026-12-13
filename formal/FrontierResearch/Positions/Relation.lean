import FrontierResearch.Stream.Church
import FrontierResearch.Fibre.Rows

/-! A binary typing test. At the empty tag all candidates must remain
available, since any composite type is represented by that tag. -/
namespace F17.Positions
open Pure.Model F17.Stream
open Tags (ap apBot val tag bot cb closedVal eval finVal change fixed)
open Fibre (Rel arrow)

def big : D := fun _ => True
theorem bigClosed : Closed big := fun _ _ _ _ => trivial
theorem bigAp (x) : ap big x = big :=
  funext fun _ => propext ⟨fun _ => trivial, fun _ => ⟨[],trivial,by simp [Fits]⟩⟩

theorem detect {x} (c : Closed x) (h : ap x big = bot) : x = bot := by
  funext a
  apply propext
  refine ⟨fun e => ?_,False.elim⟩
  have y : ap x big (cod a) := ⟨dom a,
    c (Ent.arrow (a := a) (b := .arr (dom a) (cod a)) (fun u m => ⟨u,m,.refl⟩) .refl) e,
    fun _ _ => trivial⟩
  rw [h] at y
  exact y

structure Can where
  rel : Rel
  base : rel bot bot

def total : Can := ⟨fun _ _ => True,trivial⟩
def bit : Can := ⟨fun x y => (x = bot ↔ y = bot),Iff.rfl⟩
def σ : Nat → Can := fun _ => bit

def admit (extra : Prop) (i : Bool) (c : Can) :=
  i = false ∨ c = total ∨ (extra ∧ c = bit)

def codeAt : Bool → D
  | false => bot
  | true => big

theorem validCode (i) : Closed (codeAt i) := by
  cases i
  · exact cb
  · exact bigClosed

abbrev Assignment := Nat → Can
def insertAt (k : Nat) (c : Can) (ρ : Assignment) : Assignment := fun i =>
  if i < k then ρ i else if i = k then c else ρ (i-1)

theorem commute (k c q ρ) :
    insertAt (k+1) c (insertAt 0 q ρ) = insertAt 0 q (insertAt k c ρ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp [insertAt]
    split
    · rfl
    · split
      · rfl
      · cases i with
        | zero => omega
        | succ => simp

def holds (e : Prop) : Ty → Assignment → Rel
  | .var i, ρ => (ρ i).rel
  | .arr a b, ρ => arrow (holds e a ρ) (holds e b ρ)
  | .all b, ρ => fun x y => ∀ i c, admit e i c →
      holds e b (insertAt 0 c ρ) (ap x (codeAt i)) (ap y (codeAt i))

theorem basic (e t ρ) : holds e t ρ bot bot := by
  induction t generalizing ρ with
  | var i => exact (ρ i).base
  | arr a b _ hb => intro x y _ _ _; rw [apBot,apBot]; exact hb _
  | all b hb => intro i c _; rw [apBot]; exact hb _

def interp (e : Prop) (t : Ty) (ρ : Assignment) : Can := ⟨holds e t ρ,basic e t ρ⟩

theorem weaken (e t k c ρ) :
    holds e (Ty.liftAt k t) (insertAt k c ρ) = holds e t ρ := by
  induction t generalizing k ρ with
  | var i =>
    simp only [Ty.liftAt,holds,insertAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => simp only [Ty.liftAt,holds,ha,hb]
  | all b hb => simp only [Ty.liftAt,holds,← commute,hb]

theorem substitute (e t k u ρ) :
    holds e (Ty.put k u t) ρ = holds e t (insertAt k (interp e u ρ) ρ) := by
  induction t generalizing k ρ u with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,holds,insertAt,h]
    · by_cases m : i = k
      · subst i; simp [Ty.put,holds,insertAt,interp]
      · simp [Ty.put,holds,insertAt,h,m]
  | arr a b ha hb => simp only [Ty.put,holds,ha,hb]
  | all b hb =>
    have w (q) : interp e (u.liftAt 0) (insertAt 0 q ρ) = interp e u ρ := by
      unfold interp; congr 1; exact weaken _ _ _ _ _
    simp only [Ty.put,holds,hb,w,commute]

def compatible (e : Prop) (ξ : Env) (ρ : Assignment) :=
  ∀ j, ∃ i, admit e i (ρ j) ∧ ξ j = codeAt i

theorem allowed {e ξ ρ} (l : compatible e ξ ρ) (a) :
    ∃ i, admit e i (interp e a ρ) ∧ tag a ξ = codeAt i := by
  cases a with
  | var j =>
    have d : interp e (.var j) ρ = ρ j := by
      unfold interp; cases h : ρ j
      simp only [holds,h]
    rw [d]; exact l j
  | _ => exact ⟨false,Or.inl rfl,rfl⟩

theorem typing {n Γ m t} (h : Has n Γ m t) {e ξ ρ r s} (g : Valid ξ)
    (a : Valid r) (b : Valid s) (l : compatible e ξ ρ)
    (p : ∀ (i : Nat) u, Γ[i]? = some u → holds e u ρ (r i) (s i)) :
    holds e t ρ (val m ξ r) (val m ξ s) := by
  induction h generalizing ξ ρ r s with
  | var h => exact p _ _ h
  | app _ _ hf hx =>
    exact hf g a b l p _ _ (closedVal _ g a) (closedVal _ g b) (hx g a b l p)
  | lam _ _ hb =>
    intro x y cx cy q
    rw [val,val,eval (finVal _ (fixed ξ) (change r)) cx,eval (finVal _ (fixed ξ) (change s)) cy]
    apply hb g (a.pushD cx) (b.pushD cy) l
    intro i u hi
    cases i with
    | zero => simp at hi; subst u; exact q
    | succ j => exact p j u hi
  | @inst n Γ f u v hf _ ih =>
    obtain ⟨i,hi,d⟩ := allowed l u
    rw [val,val,d,substitute]
    exact ih g a b l p i _ hi
  | gen _ hb =>
    intro i c hi
    rw [val,val,eval (finVal _ (change ξ) (fixed r)) (validCode i),
      eval (finVal _ (change ξ) (fixed s)) (validCode i)]
    apply hb (g.pushD (validCode i)) a b
    · intro j
      cases j with
      | zero => exact ⟨i,hi,rfl⟩
      | succ j => exact l j
    · intro j u hj
      rw [List.getElem?_map] at hj
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hj
      rw [weaken]; exact p j v hv

theorem program {m t} (h : Has 0 [] m t) (e) :
    holds e t σ (Raw.value m) (Raw.value m) :=
  typing h Raw.valid Raw.valid Raw.valid (fun _ => ⟨false,Or.inl rfl,rfl⟩)
    (fun _ _ p => by simp at p)

end F17.Positions
