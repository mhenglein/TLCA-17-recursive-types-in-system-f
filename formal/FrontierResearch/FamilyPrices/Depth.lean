import FrontierResearch.FamilyPrices.Order

/-! No synchronization between depths is assumed. Every selection of traces induces this order, even with no labels or varying answers on the unpriced side. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

open TraceRelabeling (require ask skip nextNode)
open FiniteSpecialisation.Relative (T)
variable {t : Ty} {e d : Tm}

inductive Level (W : Web) (e d : Tm) (paid : Bool) : Nat → W.D → Prop where
  | last {k z q} : (paid = true → k ≠ 0) →
      trace W e d (TraceRelabeling.start W k z) q → Level W e d paid 0 q
  | more {n p k u x y q} : (paid = true → k ≠ 0) → (paid = true → u ≠ 0) →
      trace W e d (nextNode W k u x y p) q → Level W e d paid n p → Level W e d paid (n+1) q

/-- Probe existence is the only coverage needed for the finite list of exceptional depths. -/
structure Covered (t : Ty) (e d : Tm) : Prop where
  code : Has 0 [] e (.arr (T t) t)
  decode : Has 0 [] d (.arr t (T t))
  paid : ∀ n, ∃ a, Level TraceRelabeling.forest e d true n a

theorem back (h : Covered t e d) {p q a b} (u : trace V e d p a)
    (v : trace W e d q b) (c : Tariff V W) (σ r) :
    read c t σ b a r ↔ read c (T t) σ q p r :=
  (compare h.code h.decode u (p := fun _ : Unit => q) (q := fun _ => b)
    (fun _ => v) (fixed c) σ r).symm

theorem order (h : Covered t e d) {a b n m} (u : Level V e d true n a)
    (v : Level W e d false m b) (σ r) :
    read (zero V W) t σ b a r ↔ n ≤ m ∧ r = 0 := by
  induction u generalizing b m r with
  | last k tr =>
    cases v with
    | last _ s =>
      rw [back h tr s,TraceRelabeling.start,skip,stop _ (k rfl)]
      simp [zero]
    | more _ _ s _ =>
      rw [back h tr s,nextNode,ask,stop _ (k rfl)]
      simp [zero]
  | more k u tr _ ih =>
    cases v with
    | last _ s =>
      rw [back h tr s]
      exact iff_of_false (missed _ (k rfl) _ _ _ _ _ _ _ _ _) (by simp)
    | more _ _ s h' =>
      rw [back h tr s,Nat.succ_le_succ_iff]
      exact togetherSteps (k rfl) (u rfl) _ _ _ _ _ _ _ _ _ _ (ih h') _

def same (W : Web) (f : W.D → W.D) (l : Bag W.L) (z : W.D) : Nat → W.D
  | 0 => f (TraceRelabeling.start W l z)
  | n+1 => f (nextNode W l l z z (same W f l z n))

theorem levels {f : W.D → W.D} (s : ∀ p, trace W e d p (f p)) {paid} {l : Bag W.L}
    (k : paid = true → l ≠ 0) (z n) : Level W e d paid n (same W f l z n) := by
  induction n with
  | zero => exact .last k (s _)
  | succ n ih => exact .more k k (s _) ih

theorem coverage (h : Embeds 0 (T t) t e d) : Covered t e d := by
  refine ⟨h.code,h.decode,fun n => ?_⟩
  obtain ⟨f,_,u⟩ := ExactResources.embedding TraceRelabeling.forest h
  exact ⟨_,levels (W := TraceRelabeling.forest) (f := f) (fun p => (u p).1)
    (l := single 0) (fun _ => ExactResources.singleNe _) (TraceRelabeling.leaf 0) n⟩

end F17.FamilyPrices
