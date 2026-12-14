import FrontierResearch.LimitedOffers.Transfer

/-! The existing retraction from the Church iterator into the Mendler iterator is strict for open typed retractions. -/
namespace F17.LimitedOffers
open SwappedModels (front)
open ExactResources (Bag bag single Pred nothing fits fitsOne fitsEmpty trace)
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M)
open ChoiceUnions (Tree World Tip Mark persistent Policy label key keyOK base y d markedOK
  reaches here below last chain later variance fromHere same included arr allT layer handler
  payload test interp need use omitArg useAt atLabel)
open EarlierChoice (box)
variable {s : Ty} {i : Nat}

open ExactResources (existsTrace)
open EarlierChoice (toM toJ splitJM)
variable {e r : Tm} {t : Ty} {z q : Node}

theorem detects (u : Embeds 0 s t e r) (v : trace forest e r z q)
    (g : distinguishes s z) : distinguishes t q := by
  have b (i) := ChoiceUnions.through u v (menu i) none
  exact ⟨(b 1).mp g.1,(b 2).mp g.2.1,fun h => g.2.2 ((b 0).mpr h)⟩

theorem misses (h : Stable t) (g : distinguishes s z) (u : Embeds 0 s t e r) : False := by
  obtain ⟨q,v⟩ := existsTrace forest u z
  have b := detects u v g
  exact b.2.2 (h 1 none (here _) q b.1)

theorem noM (h : Stable s) : ¬ Embeds 0 M s e r := misses h counter.1

theorem noBox (h : Stable t) (o : s.ok 0) : ¬ Embeds 0 (box s) t e r :=
  misses h (target o).2

theorem strict :
    Embeds 0 Jty M toM toJ ∧ ∀ f g, ¬Embeds 0 M Jty f g :=
  ⟨splitJM,fun _ _ => noM stableJ⟩

end F17.LimitedOffers
