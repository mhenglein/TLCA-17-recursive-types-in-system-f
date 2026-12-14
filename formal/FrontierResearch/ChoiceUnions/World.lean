import FrontierResearch.BinderPrices.Results

/-! A star of worlds. Menus are constant across time.
Universal bodies are persistent, so checking a body at
the present world includes checking every future world. -/
namespace F17.ChoiceUnions
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB
  fits fitsOne fitsEmpty provides present supports presentSupports provided offer presented offerSupport)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y nextNode skip ask require)

variable {w : Web} {R A B : Type} [Cost R]

abbrev Tip := Nat × Bool
abbrev World := Option Tip
abbrev Tree (A : Type) := World → A → Prop
abbrev Assignment (w : Web) := Nat → Tree w.D

def reaches (i j : World) := i = none ∨ i = j
def persistent (P : Tree A) := ∀ {i j}, reaches i j → ∀ x, P i x → P j x
def ready (σ : Assignment w) := ∀ i, persistent (σ i)

theorem here (i) : reaches i i := .inr rfl
theorem below (i) : reaches none i := .inl rfl
theorem chain {i j k} (h : reaches i j) (v : reaches j k) : reaches i k :=
  h.elim Or.inl (fun e => e ▸ v)
theorem last {i j} (h : reaches (some i) j) : j = some i :=
  (h.resolve_left (fun e => by cases e)).symm

structure Policy (w : Web) where
  permits : Pred w.L → Tree w.D → Prop
  all : ∀ P, persistent P → permits (nothing _) P
  legal : ∀ {L P}, permits L P → persistent P

def interp (m : Policy w) : Ty → Assignment w → Tree w.D
  | .var i, σ => σ i
  | .arr a b, σ => fun i p => ∀ j, reaches i j →
      fits (interp m a σ j) (w.tm.arg p) → interp m b σ j (w.tm.result p)
  | .all b, σ => fun i p => ∀ L P, m.permits L P → fits L (w.ty.arg p) →
      interp m b (front P σ) i (w.ty.result p)

theorem more {σ : Assignment w} {x} (o : ready σ) (a : persistent x) : ready (front x σ) := by
  rintro (_|i)
  · exact a
  exact o i

theorem later (m : Policy w) (t : Ty) {σ : Assignment w} (h : ready σ) :
    persistent (interp m t σ) := by
  induction t generalizing σ with
  | var i => exact h i
  | arr a b _ _ =>
    intro i j e p c k v
    exact c k (chain e v)
  | all t ih =>
    intro i j e p c L P v f
    exact ih (more h (m.legal v)) e _ (c L P v f)

theorem weak (m : Policy w) (t k P σ) :
    interp m (Ty.liftAt k t) (add k P σ) = interp m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,interp,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g => simp only [Ty.liftAt,interp,f,g]
  | all b h => simp only [Ty.liftAt,interp,← next,h]

theorem substTy (m : Policy w) (t k u σ) :
    interp m (Ty.put k u t) σ = interp m t (add k (interp m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,interp,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,interp,add]
    simp [Ty.put,interp,add,h,e]
  | arr a b f g => simp only [Ty.put,interp,f,g]
  | all b h => simp only [Ty.put,interp,h,front,weak,← next]

end F17.ChoiceUnions
