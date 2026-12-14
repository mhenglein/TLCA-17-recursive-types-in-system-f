import FrontierResearch.BinderPrices.Control

/-! The same programs and the same injection carry all tests.
The law is used only to obtain the open split at H. -/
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
open TraceRelabeling (Y endAt Node forest leaf)
open MarkedObservations (member)


def carries (w : Web) (s t : Ty) (e d : Tm) :=
  ∃ f : w.D → w.D, Function.Injective f ∧ (∀ p, trace w e d p (f p)) ∧
    ∀ p, rigid w s p → rigid w t (f p) ∧
      ∀ r, count r s p = count r t (f p)

theorem every (w : Web) {s t e d} (h : Embeds 0 s t e d) : carries w s t e d := by
  obtain ⟨f,k,v⟩ := ExactResources.embedding w h
  exact ⟨f,k,fun p => (v p).1,fun p z => ⟨forces h (v p).1 z,preserve h (v p).1 z⟩⟩

def necessary (w : Web) (t : Ty) (e d : Tm) :=
  ∃ f : w.D → w.D, Function.Injective f ∧ (∀ p, trace w e d p (f p)) ∧
    retained w t f ∧ ∀ p, rigid w t p → ∀ l, rigid w t (run w f p l) ∧
      ∀ r, count r t (run w f p l) = changeBy r l + count r t p

theorem stages (w : Web) {t e d} (h : Embeds 0 (T t) t e d) : necessary w t e d := by
  obtain ⟨f,k,b,q⟩ := needed w h
  exact ⟨f,k,b,keep h b,q⟩

theorem full (w : Web) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    necessary w t e (CarrierAmplification.Full.decode t r) :=
  stages w (CarrierAmplification.Full.split o c h law)

open FiniteSpecialisation in
theorem packages (w : Web) :
    carries w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    carries w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨every w ErasedArguments.joint,every w Binary.reader⟩

theorem many {w : Web} {c f} (s : Embeds 0 (T Jty) Jty c f)
    {g : w.D → w.D} (v : ∀ p, trace w c f p (g p)) (u z) (l : List (Entry w))
    (d : (l.map Entry.k).Nodup) (a : ∀ i ∈ l, i.x ≠ i.y) :
    l.length ≤ (locations w (run w g (initial w u z Jty) l)).length := by
  rw [← List.length_map (f := Entry.k) (as := l)]
  apply lower u _ _ d
  intro k m
  obtain ⟨i,o,rfl⟩ := List.mem_map.mp m
  have h := a i o
  exact ⟨_,_,h,keep s v u z l i o h⟩

end F17.BinderPrices
