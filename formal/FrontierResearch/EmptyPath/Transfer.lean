import FrontierResearch.EmptyPath.Unique

/-! At any carrier the new layer transports all star tests
with the one inhabited label. At W(S) this is a single
conjunction of observations already at S. -/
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

def enabled (m : Policy forest) := ∃ L P, m.permits L P ∧ L 3

theorem supported (m : Policy forest) (v : enabled m) (U i) : layer m U i support := by
  unfold layer support require allT
  rw [forest.ty.right]
  intro L A o _
  rw [useAt]
  intro j _ g
  obtain ⟨M,X,b,k⟩ := v
  rw [handler,silent,need,require,allT,forest.ty.left,forest.ty.right] at g
  have s := g _ _ b ((fitsOne _ _).mpr k)
  unfold omitArg skip at s
  simp only [arr,forest,TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right] at s
  exact s _ (here _) (fitsEmpty _) _ (here _) (fitsEmpty _) _ (here _) (fitsEmpty _)

theorem transparent (m : Policy forest) (v : enabled m) (t z i) :
    test m (F t) i (N z) ↔ test m t i z := by
  unfold test F N require
  simp only [interp,unfoldT,weak,use,ask,forest,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,fitsOne]
  constructor
  · intro h
    let P : Mark := fun j _ => test m t j z
    have k : persistent P := fun e _ => later m t (initOK forest) e z
    exact h _ P (m.all _ k) (fitsEmpty _) _ (here _) (fun _ _ _ _ _ u => u)
  intro h L P o _ j e a
  exact a _ (here _) (supported m v _ _) j (here _) (later m t (initOK forest) e _ h)

variable {q : w.D}

theorem fitsLater (m : Policy w) (t) {j k} (e : reaches j k) {l}
    (u : fits (test m t j) l) : fits (test m t k) l :=
  included (later m t (initOK w) e) u

theorem singleRead (m : Policy w) {x} (e : w.ty.arg q = 0)
    (u : requests w q = single x) (v : w.tm.result x = lastNode w q) (i) :
    test m (W t) i q ↔ fits (test m t i) (w.tm.arg x) := by
  unfold test W
  unfold requests at u
  unfold lastNode at v
  simp only [interp,weak,e,u,fitsOne,v]
  constructor
  · intro h
    let P : Tree w.D := fun j _ => fits (test m t j) (w.tm.arg x)
    have k : persistent P := fun r _ => fitsLater m t r
    exact h _ P (m.all _ k) (fitsEmpty _) _ (here _) (fun _ _ b => b)
  intro h L P o _ j r b
  exact b j (here _) (fitsLater m t r h)

theorem factor {e r} (h : Embeds 0 (F (W t)) (W t) e r) {z}
    (a : rigid forest (W t) z) : ∃ q x,
    trace forest e r (N z) q ∧ emptyPath q ∧ requests forest q = single x ∧
    forest.tm.result x = lastNode forest q ∧
    (∀ (m : Policy forest), enabled m → ∀ i,
      test m (W t) i z ↔ fits (test m t i) (forest.tm.arg x)) ∧
    (∀ (R : Type) [ExactResources.Cost R] (m : ChargedTests.Menu forest R), zeroLabel m →
      ∀ i, ChargedTests.test m (W t) z i ↔
        supply (ChargedTests.test m t) (forest.tm.arg x) i) := by
  obtain ⟨q,b⟩ := ExactResources.existsTrace forest h (N z)
  have k := raw b
  have y := k q .start
  obtain ⟨x,u,v⟩ := unique y (ChargedTests.forces h b (retains a))
  refine ⟨q,x,b,k,u,v,?_,?_⟩
  · exact fun m o i => (transparent m o _ _ i).symm.trans
      ((through h b m i).trans (singleRead m y u v i))
  exact fun _ _ m o i => (value m o _ _ i).symm.trans
    ((ChargedTests.transport h b m i).trans (singleCost m y u v i))

end F17.EmptyPath
