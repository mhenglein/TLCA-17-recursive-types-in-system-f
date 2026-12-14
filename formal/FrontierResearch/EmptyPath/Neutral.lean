import FrontierResearch.EmptyPath.Spine

/-! At the free tariff the supporting H input costs exactly
zero. At the variable answer the unrestricted assignment can
select precisely the previous test, including its cost. -/
namespace F17.EmptyPath
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing listRep supply
  Value oneSupply zeroSupply addSupply consB weight weightOne weightZero weightSum)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y require skip ask)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open NestedChoices (F W)
open PairedTraces (nilLeft onSingles Down)

variable {t : Ty} {w : Web}
open scoped ChargedTests
open ChargedTests (rigid guarded market freeRates)

open ExactResources (Cost)
open ChargedTests (Menu)
open TraceRelabeling (priceAt priceAsk priceSkip imp choice)

variable {R : Type} [Cost R]

theorem emptyChoice (m : Menu w R) (f) (i) :
    choice m 0 f i ↔ ∀ P, f P i := by
  constructor
  · intro h P
    simpa only [Cost.addZero] using h _ _ (m.all P) 0 ((zeroSupply _ _).mpr rfl)
  intro h L P _ u a
  rw [(zeroSupply _ _).mp a,Cost.addZero]
  exact h P

def zeroLabel (m : Menu forest R) :=
  (∃ L P, m.permits L P ∧ L 3 0) ∧ ∀ L P, m.permits L P → ∀ i, L 3 i → i = 0

theorem neutral (m : Menu forest R) (v : zeroLabel m) (t σ i) :
    ChargedTests.interp m (T t) σ support i ↔ i = 0 := by
  unfold support T RAlg silent need omitArg use
  simp only [priceAt,priceAsk,priceSkip]
  rw [emptyChoice]
  change (∀ P : Value Node R, ∀ j, choice m (single 3) (fun _ => P y) j → P y (i+j)) ↔ _
  constructor
  · intro h
    have k := h (fun _ j => j = 0) 0 (by
      intro L P a j g
      rw [v.2 L P a j ((oneSupply _ _ _).mp g),Cost.addZero])
    rwa [Cost.addZero] at k
  rintro rfl P j h
  obtain ⟨L,X,o,b⟩ := v.1
  simpa only [Cost.addZero,Cost.zeroAdd] using h L X o 0 ((oneSupply _ _ _).mpr b)

theorem value (m : Menu forest R) (v : zeroLabel m) (t z i) :
    ChargedTests.test m (F t) (N z) i ↔ ChargedTests.test m t z i := by
  unfold ChargedTests.test F N use
  have eq (P : Value Node R) :
      ChargedTests.interp m (t.liftAt 0) (front P (ExactResources.empty Node R)) =
        ChargedTests.interp m t (ExactResources.empty Node R) :=
    ChargedTests.weak m t 0 P _
  simp only [priceAt,priceAsk,eq]
  rw [emptyChoice]
  change (∀ P : Value Node R, (∀ j, (∀ k,
    ChargedTests.interp m (T a) (front P (ExactResources.empty _ _)) support k →
    ∀ r, ChargedTests.test m t z r → P y (j+k+r)) → P y (i+j))) ↔ _
  simp only [neutral m v,forall_eq,Cost.addZero]
  constructor
  · intro h
    simpa only [Cost.addZero,ChargedTests.test] using h (fun _ => ChargedTests.test m t z) 0
      (fun r u => by rwa [Cost.zeroAdd])
  intro h P j u
  rw [Cost.comm]
  exact u i h

theorem zeroOK : zeroLabel (market (freeRates forest)) := by
  exact ⟨⟨_,_,.inr ⟨rfl,rfl⟩,rfl⟩,by
    rintro _ _ (rfl|⟨rfl,rfl⟩) i h
    · exact False.elim h
    exact h⟩

theorem retains {z} (h : rigid forest t z) : rigid forest (F t) (N z) :=
  fun i => (value _ zeroOK _ _ i).trans (h i)

end F17.EmptyPath
