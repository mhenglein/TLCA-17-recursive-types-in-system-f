import FrontierResearch.EmptyPath.Neutral

/-! At an empty answer binder over a closed argument, a
rigid price forces exactly one request, even with repetitions. -/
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

open ExactResources (Cost bag)
open ChargedTests (Menu)
variable {R : Type} [Cost R] {q : w.D}

def requests (w : Web) (p) := w.tm.arg (w.ty.result p)
def lastNode (w : Web) (p) := w.tm.result (w.ty.result p)

def call (m : Menu w R) (t : Ty) (P : Value w.D R) : Value w.D R :=
  fun h r => ∀ i, supply (ChargedTests.test m t) (w.tm.arg h) i →
    P (w.tm.result h) (r+i)

theorem costW (m : Menu w R) (t) (e : w.ty.arg q = 0) (r) :
    ChargedTests.test m (W t) q r ↔ ∀ P, ∀ i,
      supply (call m t P) (requests w q) i → P (lastNode w q) (r+i) := by
  unfold ChargedTests.test W
  simp only [ChargedTests.interp,e]
  have v (P : Value w.D R) : ChargedTests.interp m (t.liftAt 0)
      (front P (ExactResources.empty _ R)) = ChargedTests.test m t :=
    ChargedTests.weak m _ _ _ _
  simp only [v]
  exact emptyChoice m (fun P => fun r => ∀ i,
    supply (call m t P) (requests w q) i → P (lastNode w q) (r+i)) r

theorem localPrice (e : w.ty.arg q = 0) (h : rigid w (W t) q) (g : w.D → Int) :
    g (lastNode w q) = weight (fun z => g (w.tm.result z)) (requests w q) := by
  let m := market (freeRates w)
  let f (z) := g (w.tm.result z)
  let v := (costW m t e 0).mp ((h _).mpr rfl)
  apply Int.sub_eq_zero.mp
  apply (h _).mp
  apply (costW m t e _).mpr
  intro P
  let Q := ChargedTests.reprice (fun i => -g i) P
  have l : ChargedTests.moves g Q P := ChargedTests.down g P
  have k : ChargedTests.moves f (call m t Q) (call m t P) := by
    intro z j
    unfold call
    have a (i : Int) : j + f z + i = j + i + g (w.tm.result z) := by
      unfold f
      omega
    simp only [a,← l (w.tm.result z)]
  simpa only [Int.zero_add] using
    (ChargedTests.residual k (requests w q) (l (lastNode w q)) 0).mp (v Q)

theorem one {A : Type} (k : Bag A) (u : weight (fun _ => 1) k = 1) :
    ∃ a, k = single a := by
  obtain ⟨l,rfl⟩ := listRep k
  cases l with
  | nil => exact False.elim (by change (0 : Int) = 1 at u;omega)
  | cons x l =>
    rw [← consB,weightSum,weightOne] at u
    by_cases h : bag l = 0
    · exact ⟨x,by rw [← consB,h,ExactResources.Cost.addZero]⟩
    have v := BinderPrices.massPositive _ h
    unfold BinderPrices.mass at v
    omega

theorem unique (e : w.ty.arg q = 0) (h : rigid w (W t) q) :
    ∃ x, requests w q = single x ∧ w.tm.result x = lastNode w q := by
  classical
  obtain ⟨x,v⟩ := one _ (localPrice e h (fun _ => 1)).symm
  refine ⟨x,v,?_⟩
  have a := localPrice e h (fun i => if i = lastNode w q then 1 else 0)
  rw [v,weightOne,if_pos rfl] at a
  apply Classical.byContradiction
  intro b
  rw [if_neg b] at a
  omega


theorem singleCost (m : Menu w R) {x} (e : w.ty.arg q = 0)
    (u : requests w q = single x) (v : w.tm.result x = lastNode w q) (r) :
    ChargedTests.test m (W t) q r ↔ supply (ChargedTests.test m t) (w.tm.arg x) r := by
  rw [costW m t e,u]
  simp only [oneSupply,call,v]
  constructor
  · intro a
    simpa only [Cost.addZero] using a (fun _ => supply (ChargedTests.test m t) (w.tm.arg x))
      0 (fun i g => by rwa [Cost.zeroAdd])
  intro h P i u
  rw [Cost.comm]
  exact u r h

end F17.EmptyPath
