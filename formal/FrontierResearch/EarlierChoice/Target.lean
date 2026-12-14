import FrontierResearch.EarlierChoice.Necessary

/-! One fixed input defeats every closed storage map and decoder at the specified types. Its encoder table by itself always has private outputs. -/
namespace F17.EarlierChoice
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

open NestedChoices (F)
open ExactResources (Web)
variable {s : Ty}

structure Boundary (s : Ty) (z : Node) : Prop where
  ok : s.ok 0
  simple : Simple s
  signal : StarSignal s z
  higher : Hidden (box s) (item z)
  noDown : ∀ e d q, Has 0 [] e (.arr (box s) s) → Has 0 [] d (.arr s (box s)) →
    ¬trace forest e d (item z) q
  direct : ∀ e d q, Has 0 [] e (.arr (T s) s) → Has 0 [] d (.arr s (T s)) →
    ¬trace forest e d (gate 1 z) q
  noF : ∀ e d, ¬Embeds 0 (F s) s e d
  privateRows : ∀ r, Has 0 [] r (.arr (box s) s) → ∀ (W : Web) p,
    ∃ q, ∀ l, table W (store s r) q l ↔ l = single p
  lost : ∀ r d q, Has 0 [] r (.arr (box s) s) → Has 0 [] d (.arr (box s) (T (box s))) →
    ¬trace forest (store s r) d (read (item z)) q
  noLaw : ∀ r f, Has 0 [] r (.arr (box s) s) →
    Has 0 [] f (Interaction.recursion (box s) (T a)) →
    ¬Algebra.Law (box s) (store s r) f

theorem bound {z} (o : s.ok 0) (h : Simple s) (v : StarSignal s z) : Boundary s z := by
  refine ⟨o,h,v,hide o v,?_,?_,fun _ _ => noF h,fun _ f => allInputs o f,
    fun _ _ _ f g => noTrace o h v f g _,?_⟩
  · exact fun _ _ _ f g a => incompatible h (through (hide o v) f g a)
  · exact fun _ _ _ f g a => incompatible h (through (direct v) f g a)
  intro r g f u w
  have t := stored o f
  exact noSplit o h v f (CarrierAmplification.Full.split t.1 t.2 u w)

theorem atChurch : Boundary Jty ChoiceUnions.child :=
  bound BinderPrices.jOK simpleJ ChoiceUnions.lower

end F17.EarlierChoice
