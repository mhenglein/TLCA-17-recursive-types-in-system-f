import FrontierResearch.PackageDepth.Copy
import FrontierResearch.PackageDepth.Base

/-! A taller package never retracts into a shorter one across the interval. Neither body splits into any nonempty tower there. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {s t : Ty} {z : Node} {e d : Tm}
open Bottom (floor initial)

open LimitedOffers (Excluded NoLaw)
variable {f g : Tm} {k n : Nat}

theorem separates (v : Embeds 0 Jty s e d) (w : Embeds 0 t M f g) (h : k ≤ n) :
    ∀ c r, ¬Embeds 0 (boxes s (n+1)) (boxes t k) c r :=
  moreThan v n (above w adjustM stableM h)

theorem impossible (v : Embeds 0 Jty s e d) (w : Embeds 0 s M f g) (n) :
    ¬ Copies (boxes s (n+2)) := by
  obtain ⟨_,a⟩ := BranchOffers.fromJ v
  obtain ⟨z,u⟩ := rises v.target a (n+1)
  intro c
  obtain ⟨q,p,r,b⟩ := c z u.1
  have h := above w adjustM stableM (Nat.le_refl (n+1))
  exact blocked (fitsBox v.target (n+1)) h p r
    ⟨(b _ 4).mpr u.2.1,(b _ 5).mpr u.2.2.1,fun k => u.2.2.2 ((b _ 0).mp k)⟩

theorem interval (v : Embeds 0 Jty s e d) (w : Embeds 0 s M f g) (n) :
    Excluded (boxes s (n+1)) ∧ NoLaw (boxes s (n+1)) := by
  cases n with
  | zero => exact BranchOffers.interval v w
  | succ n =>
    have h := impossible v w n
    have k : Excluded (boxes s (n+2)) := fun _ _ =>
      ⟨fun b => h (copyH b),fun b => h (copyF b)⟩
    exact ⟨k,LimitedOffers.noLaw (fitsBox v.target _) k⟩

def ident (s : Ty) : Tm := .lam s (.var 0)

theorem self (o : s.ok 0) : Embeds 0 s s (ident s) (ident s) :=
  ⟨o,o,.lam o (.var rfl),.lam o (.var rfl),
    .trans (.beta s (.var 0) _) (.beta s (.var 0) (.var 0))⟩

theorem atJ (n) : Excluded (boxes Jty (n+1)) ∧ NoLaw (boxes Jty (n+1)) :=
  interval (self BinderPrices.jOK) EarlierChoice.splitJM n

theorem atM (n) : Excluded (boxes M (n+1)) ∧ NoLaw (boxes M (n+1)) :=
  interval EarlierChoice.splitJM (self LimitChoices.Iteration.ok) n

theorem extremes (h : k ≤ n) :
    ∀ c r, ¬Embeds 0 (boxes Jty (n+1)) (boxes M k) c r :=
  separates (self BinderPrices.jOK) (self LimitChoices.Iteration.ok) h

end F17.PackageDepth
