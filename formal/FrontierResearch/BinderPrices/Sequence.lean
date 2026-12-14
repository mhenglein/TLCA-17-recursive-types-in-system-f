import FrontierResearch.BinderPrices.Layer

/-! A single injection for every profile, starting at any
rigid child. The next pair can be chosen after seeing that child. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (nextNode ask skip require start Jty)
open AddressPrices (source)
open ChargedTests (freeRates)

theorem fixed (σ t k p r) :
    interp (freeRates w) (.all t) σ (require w (single k) p) r ↔
    interp (freeRates w) t (front (zero _) σ) p r := by
  rw [onlyZero _ _ _ _ (by rw [require,w.ty.left];exact ExactResources.singleNe _),
    require,w.ty.right]

theorem step {t p} (h : rigid w t p) (k u x y) :
    rigid w (T t) (source w k u x y p) := by
  intro r
  have e : ∀ i, interp (freeRates w) t (empty _ _) p i ↔ 0 ≤ i := h
  unfold test T source nextNode
  rw [fixed]
  simp only [interp,ask,w.tm.left,w.tm.right,oneSupply]
  simp only [RAlg,fixed,interp,skip,w.tm.left,w.tm.right,oneSupply,
    zeroSupply,forall_eq,Int.add_zero,front,weak]
  change (∀ i : Int, (∀ j, interp (freeRates w) t (empty _ _) p j → 0 ≤ i+j) →
    0 ≤ r+i) ↔ _
  simp only [e]
  constructor
  · intro a
    simpa using a 0 (by intro i b;omega)
  intro a i g
  have := g 0 (Int.le_refl _)
  omega

structure Entry (w : Web) where
  k : w.L
  u : w.L
  x : w.D
  y : w.D

def run (w : Web) (f : w.D → w.D) (p : w.D) : List (Entry w) → w.D
  | [] => p
  | r::l => f (source w r.k r.u r.x r.y (run w f p l))

noncomputable def changeBy (a : Profile w) : List (Entry w) → Int
  | [] => 0
  | r::l => hit a (together w r.k r.x r.y) - hit a (bare w r.u) + changeBy a l

variable {t : Ty} {e d : Tm}

theorem exactRun (h : Embeds 0 (T t) t e d) {f : w.D → w.D}
    (b : ∀ p, trace w e d p (f p)) {p} (x : rigid w t p) (l : List (Entry w)) :
    rigid w t (run w f p l) ∧
    ∀ a, count a t (run w f p l) = changeBy a l + count a t p := by
  induction l with
  | nil => exact ⟨x,fun _ => (Int.zero_add _).symm⟩
  | cons r l ih =>
    rw [run]
    have j := step ih.1 r.k r.u r.x r.y
    refine ⟨forces h (b _) j,?_⟩
    intro a
    rw [← preserve h (b _) j,addLayer a h.target,ih.2,changeBy,Int.add_assoc]

def requirement (w : Web) (t : Ty) (e d : Tm) :=
  ∃ f : w.D → w.D, Function.Injective f ∧ (∀ p, trace w e d p (f p)) ∧
    ∀ p, rigid w t p → ∀ l, rigid w t (run w f p l) ∧
      ∀ a, count a t (run w f p l) = changeBy a l + count a t p

theorem needed (w : Web) (h : Embeds 0 (T t) t e d) : requirement w t e d := by
  obtain ⟨f,k,v⟩ := ExactResources.embedding w h
  have b p := (v p).1
  exact ⟨f,k,b,fun _ x => exactRun h b x⟩

end F17.BinderPrices
