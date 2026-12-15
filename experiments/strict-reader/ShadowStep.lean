import FrontierResearch.SharedIteration.Example
import FrontierResearch.FiniteSelectors.Law
import FrontierResearch.FiniteSpecialisation.Joint
import FrontierResearch.OpenResidual.Shadow

/- The semantic half. No hypothesis about the safety of negative binders.
   A trace is an additional premise, not inferred here from conversion. -/
namespace F17.StrictReader
open Pure.Model Diagonal ProperSubtree FiniteSelectors
open Tags (Assignment ap cb cp initial bot eval)
open Interaction (recursion)

def isVar : Ty → Bool
  | .var _ => true
  | _ => false

def mark (J : List Nat) (t a : Ty) :=
  if isVar a || J.any (fun i => decide (a = sel i))
  then a else t

def red (J : List Nat) (t : Ty) : Tm → Tm
  | .var i => .var i
  | .app f a => .app (red J t f) (red J t a)
  | .lam a b => .lam a (red J t b)
  | .inst f a => .inst (red J t f) (mark J t a)
  | .gen b => .gen (red J t b)

theorem allowed {J n t w τ σ} (d : free J n) (e : w ≠ Fibre.hi)
    (o : Ty.ok 0 t) (ne : t ≠ n) (ft : free J t)
    (l : legal τ) (h : agrees (add (policy J) n w) τ σ) (a : Ty) :
    (fill τ (mark J t a) 0).ok 0 ∧
    add (policy J) n w (fill τ (mark J t a) 0) (interp (add (policy J) n w) a σ) := by
  unfold mark
  split
  · rename_i b
    refine ⟨filledClosed l _ _, (repair (guarded d e)).1 l (fun i => (h i).1) a,?_⟩
    rcases Bool.or_eq_true_iff.mp b with v|u
    · cases a with
      | var i => exact (h i).2
      | arr | all => cases v
    obtain ⟨j,m,k⟩ := List.any_eq_true.mp u
    have z : a = sel j := of_decide_eq_true k
    subst a
    rw [literal (shape j).1]
    exact fun eq => False.elim (d j m eq.symm)
  · rw [literal o]
    exact ⟨o,outside ft _,fun eq => False.elim (ne eq)⟩

theorem markedTyping {J n t w} (d : free J n) (e : w ≠ Fibre.hi)
    (o : Ty.ok 0 t) (ne : t ≠ n) (ft : free J t)
    {k Γ m u} (p : Has k Γ m u) {τ σ ρ} (l : legal τ)
    (h : agrees (add (policy J) n w) τ σ) (r : Valid ρ)
    (v : matchesEnv (add (policy J) n w) σ Γ ρ) :
    holds (add (policy J) n w) u σ (val (red J t m) (coded τ) ρ) := by
  induction p generalizing τ σ ρ with
  | var e => exact v _ _ e
  | app _ _ a b =>
    exact a l h r v _ (closedVal _ (valid τ) r) (b l h r v)
  | lam _ _ a =>
    intro x hx q
    rw [red,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) hx]
    apply a l h (r.pushD hx)
    intro i t z
    cases i with
    | zero => simp at z; subst t; exact q
    | succ j => exact v _ _ z
  | @inst k Γ f a b _ _ ih =>
    rw [red,val,packed l,substitute]
    have z := allowed d e o ne ft l h a
    exact ih l h r v _ z.1 _ z.2
  | gen _ p =>
    intro i y c q
    rw [red,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code i) from cp _),
      envEq]
    apply p _ _ r
    · intro j a z
      rw [List.getElem?_map] at z
      obtain ⟨b,x,g⟩ := Option.map_eq_some_iff.mp z
      subst a
      rw [weaken]; exact v j b x
    · intro j; cases j with
      | zero => exact y
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact q
      | succ j => exact h j

theorem input {J n t c a} (d : free J n) (on : Ty.ok 0 n)
    (o : Ty.ok 0 t) (ne : t ≠ n) (ft : free J t)
    (hc : Has 0 [] c (.arr a n)) {w} (e : w ≠ Fibre.hi) :
    holds (add (policy J) n w) n initial (start n (red J t c)) := by
  obtain ⟨q,k⟩ := available J (other n)
  have l : agrees (add (policy J) n w) (base n) (fun _ => q) :=
    fun _ => ⟨k,fun eq => False.elim ((differs n).2 eq)⟩
  rw [fixed on _ initial (fun _ => q)]
  exact markedTyping d e o ne ft hc (legalBase n) l Stream.Raw.valid
    (by intro i z u; simp at u) _ cb (basic _ _ _)

theorem noSequence {J n t c r a f} (d : free J n) (on : Ty.ok 0 n)
    (o : Ty.ok 0 t) (ne : t ≠ n) (ft : free J t)
    (z : covers (scope J) true n)
    (hc : Has 0 [] c (.arr a n)) (hr : Has 0 [] r (recursion n f))
    (seq : Nat → D)
    (first : seq 0 = ap (invoke n (red J t c) r t) (start n (red J t c)))
    (next : ∀ i, seq i = grow (seq (i+1))) : False := by
  let w := start n (red J t c)
  have e : w ≠ Fibre.hi := by
    have v := input d on o ne ft hc (distinct hc)
    intro eq
    change holds _ _ _ w at v
    rw [eq] at v
    exact rejects o ⟨outside ft _,fun b => False.elim (ne b)⟩ n v
  have data := input d on o ne ft hc e
  have k := ready d z
  obtain ⟨q,y⟩ := k.defaultTag
  have b : add (policy J) n w (other n) q :=
    ⟨y,fun eq => False.elim ((differs n).2 eq)⟩
  have callOK := typed (k.complete on e data) b hr
  have root := ProperSubtree.accessible on o ne (outside ft) data callOK
  exact OpenResidual.Shadow.noChain seq (first.symm ▸ root) next

theorem controls :
    Conv (FiniteSpecialisation.cut true) (.var 0) ∧
    Conv FiniteSpecialisation.Joint.testD (.var 0) ∧
    Conv FiniteSpecialisation.Joint.lhs FiniteSpecialisation.Joint.rhs :=
  ⟨FiniteSpecialisation.recovery true,FiniteSpecialisation.Joint.split,
    FiniteSpecialisation.Joint.iterateLaw⟩

open FiniteSpecialisation.Binary (N)
theorem binaryCover : covers (scope [2]) true N ∧ free [2] N ∧ ¬ check true N := by
  refine ⟨?_,?_,FiniteSpecialisation.Binary.unsafeCarrier.2⟩
  · simp [covers,scope,FiniteSpecialisation.Binary.N,FiniteSpecialisation.Binary.H,
      FiniteSpecialisation.Binary.Q,FiniteSpecialisation.Binary.K,FiniteSpecialisation.Binary.L,
      FiniteSpecialisation.Binary.F,FiniteSpecialisation.R,FiniteSpecialisation.bit,
      FiniteSpecialisation.sel,FiniteSpecialisation.a,Ty.liftAt,Ty.ok,sel,spine]
  · intro j m
    have eq : j = 2 := by simpa using m
    subst j
    decide

#print axioms binaryCover
#print axioms noSequence
#print axioms controls
end F17.StrictReader
