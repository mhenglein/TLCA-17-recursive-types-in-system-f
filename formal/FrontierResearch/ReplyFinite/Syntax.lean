import FrontierResearch.ReplyFinite.Pulse

/-! A free occurrence of the package must be used immediately at a
compound type or one of the four enclosing type variables. Term and type
depths change independently. Compound types may contain local variables. -/
namespace F17.ReplyFinite
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Layered.Request
open Height (field node see)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def earlier (n : Nat) : Ty → Bool
  | .var i => decide (n ≤ i ∧ i < n + 4)
  | _ => true

def check (k n : Nat) : Tm → Bool
  | .var i => i != k
  | .app f x => check k n f && check k n x
  | .lam _ b => check (k+1) n b
  | .gen b => check k (n+1) b
  | .inst f t => check k n f || (decide (f = .var k) && earlier n t)

def Same (indices : List Nat) (x y : D) :=
  ∀ i ∈ indices, ap x (codes.get i) = ap y (codes.get i)
def Covers (indices : List Nat) (n : Nat) (ζ : Env) :=
  ∀ j, n ≤ j → j < n+4 → ∃ i ∈ indices, ζ j = codes.get i

theorem shifts {indices n ζ} (c : Covers indices n ζ) (x) :
    Covers indices (n+1) (push x ζ) := by
  intro j lo hi
  cases j with
  | zero => omega
  | succ j => exact c j (by omega) (by omega)

theorem fixed {indices n ζ t} (z : 0 ∈ indices) (c : Covers indices n ζ)
    (e : earlier n t = true) : ∃ i ∈ indices, Tags.tag t ζ = codes.get i := by
  cases t with
  | var j =>
    simp [earlier] at e
    exact c j e.1 e.2
  | _ => exact ⟨0,z,rfl⟩

theorem stable {indices : List Nat} (z : 0 ∈ indices) {m k n ζ ρ σ}
    (p : check k n m = true) (c : Covers indices n ζ)
    (eq : ∀ i, i ≠ k → ρ i = σ i) (atK : Same indices (ρ k) (σ k)) :
    Tags.val m ζ ρ = Tags.val m ζ σ := by
  induction m generalizing k n ζ ρ σ with
  | var i =>
    simp [check] at p
    exact eq i p
  | app f x l r =>
    simp only [check,Bool.and_eq_true] at p
    rw [Tags.val,Tags.val,l p.1 c eq atK,r p.2 c eq atK]
  | inst f t ih =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at p
    rw [Tags.val,Tags.val]
    rcases p with h | ⟨rfl,e⟩
    · rw [ih h c eq atK]
    obtain ⟨i,a,b⟩ := fixed z c e
    rw [b]
    exact atK i a
  | lam a b ih =>
    rw [Tags.val,Tags.val]
    apply Tags.absEq
    intro x _
    apply ih (k := k+1) p c _ atK
    intro j ne
    cases j with
    | zero => rfl
    | succ j => exact eq j (by omega)
  | gen b ih =>
    rw [Tags.val,Tags.val]
    apply Tags.absEq
    intro x _
    exact ih p (shifts c x) eq atK

theorem earlierTags {ζ} (l : Tags.Allowed codes Tags.allTags ζ) :
    ∃ indices, 0 ∈ indices ∧ Covers indices 0 ζ := by
  obtain ⟨i,_,u⟩ := l 0
  obtain ⟨j,_,v⟩ := l 1
  obtain ⟨k,_,w⟩ := l 2
  obtain ⟨m,_,t⟩ := l 3
  refine ⟨[0,i,j,k,m],by simp,?_⟩
  intro a _ h
  have e : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨i,by simp,u⟩
  · exact ⟨j,by simp,v⟩
  · exact ⟨k,by simp,w⟩
  · exact ⟨m,by simp,t⟩

theorem fromTerm {m b ζ s} (e : Conv m (.lam (Q a) b)) (p : check 0 0 b = true)
    (g : Valid ζ) (r : Valid s) (l : Tags.Allowed codes Tags.allTags ζ) :
    FiniteUse (Tags.val m ζ s) := by
  obtain ⟨indices,z,c⟩ := earlierTags l
  refine ⟨indices,?_⟩
  intro q t cq ct same
  rw [Tags.sound e g r,ReplyRange.arg _ _ _ _ cq,ReplyRange.arg _ _ _ _ ct]
  refine stable (ρ := push q s) (σ := push t s) z p c ?_ same
  intro i ne
  cases i with
  | zero => contradiction
  | succ => rfl

theorem excludes {m b r body} (h : Has 4 ΓD m (H a))
    (e : Conv m (.lam (Q a) b)) (p : check 0 0 b = true)
    (hr : Has 0 [] r (Interaction.recursion N body)) : ¬ Algebra.Law N (ctor m) r :=
  exclusion h (fun v _ => fromTerm e p v.g v.r v.l) hr

end F17.ReplyFinite
