import FrontierResearch.EmptyPath.Reflect

/-! A single injection works for the entire family. Each two
of its empty-path outputs compare by the same exact formula. -/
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

open PairedTraces (Reading)
open ExactResources (Cost)

theorem compare (b : Reading forest forest) (z z') :
    b.term (N z) (N z') ↔ b.term y y ∨ b.label 3 3 ∧ b.term z z' := by
  unfold N support silent need omitArg use ask skip require
  simp only [b.poly,b.arrow,onSingles,nilLeft,true_implies]
  by_cases h : b.term y y <;> simp [h]

def transfers (t : Ty) (z q : Node) :=
  emptyPath q ∧
  (∀ (m : Policy forest), enabled m → ∀ i, test m t i q ↔ test m t i z) ∧
  (∀ (R : Type) [Cost R] (m : ChargedTests.Menu forest R), zeroLabel m →
    ∀ i, ChargedTests.test m t q i ↔ ChargedTests.test m t z i)

def copies (t : Ty) (e r : Tm) :=
  ∃ f : Node → Node, Function.Injective f ∧ (∀ x, trace forest e r x (f x)) ∧
    (∀ z, transfers t z (f (N z))) ∧
    (∀ b : Reading forest forest, ∀ z z',
      b.term (f (N z)) (f (N z')) ↔ b.term y y ∨ b.label 3 3 ∧ b.term z z') ∧
    ∃ z, rigid forest t (f (N z)) ∧ separates t (f (N z))

theorem general {e r} (a : Embeds 0 (F t) t e r) : copies t e r := by
  obtain ⟨f,k,v,h⟩ := every forest a
  have g (z) (m : Policy forest) (b : enabled m) (i) :
      test m t i (f (N z)) ↔ test m t i z := (h _ _ _).symm.trans (transparent m b _ _ _)
  refine ⟨f,k,v,fun z => ⟨raw (v _),g z,?_⟩,?_,?_⟩
  · exact fun _ _ m b i => (ChargedTests.transport a (v _) m i).symm.trans (value m b _ _ _)
  · exact fun b z z' => (PairedTraces.compare b (v _) (v _)).symm.trans (compare _ _ _)
  obtain ⟨z,u,c,l⟩ := separateAt a
  exact ⟨z,ChargedTests.forces a (v _) (retains u),
    fun i s => (g z _ (onMode _) _).mpr (c i s),fun w => l ((g z _ (onMode _) _).mp w)⟩

theorem full {e r} (o : t.ok 0) (c : Has 0 [] e (.arr (F t) t))
    (h : Has 0 [] r (Interaction.recursion t (F a))) (l : Algebra.Law t e r) :
    copies t e (NestedChoices.decode t r) := general (NestedChoices.split o c h l)

def carries (s t : Ty) (e r : Tm) :=
  ∃ f : Node → Node, Function.Injective f ∧ (∀ x, trace forest e r x (f x)) ∧
    (∀ x, absent x → emptyPath (f x)) ∧
    (∀ p (m : Policy forest) i, test m s i p ↔ test m t i (f p)) ∧
    ∀ p (R : Type) [Cost R] (m : ChargedTests.Menu forest R) i,
      ChargedTests.test m s p i ↔ ChargedTests.test m t (f p) i

theorem carry {s t e r} (a : Embeds 0 s t e r) : carries s t e r := by
  obtain ⟨f,k,v,h⟩ := every forest a
  exact ⟨f,k,v,fun x u _ d => (emptySlot (down
    (fun b => u ((PairedTraces.compare never (v x) (v x)).mpr b)) d)).1,h,
    fun _ _ _ => ChargedTests.transport a (v _)⟩

open FiniteSpecialisation in
theorem controls :
    carries (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    carries (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨carry ErasedArguments.joint,carry Binary.reader⟩

end F17.EmptyPath
