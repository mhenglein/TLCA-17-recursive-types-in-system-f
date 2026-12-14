import FrontierResearch.EmptyPath.Join

/-! Negation of integer prices is a symmetry of the free
tariff. This controls every occurrence in a rigid supply. -/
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


def opposite {A : Type} (P : Value A Int) : Value A Int := fun z i => P z (-i)

theorem oppositeSupply {A : Type} (P : Value A Int) (l : Bag A) (i : Int) :
    supply (opposite P) l i ↔ supply P l (-i) := by
  obtain ⟨l,rfl⟩ := listRep l
  induction l generalizing i with
  | nil => simp [show ExactResources.bag ([] : List A) = 0 from rfl]
  | cons a l ih =>
    rw [← consB,addSupply,addSupply]
    simp only [oneSupply,opposite,ih]
    constructor
    · rintro ⟨u,v,g,k,e⟩
      exact ⟨-u,-v,g,k,by omega⟩
    rintro ⟨u,v,g,k,e⟩
    exact ⟨-u,-v,by simpa using g,by simpa using k,by omega⟩

def reverseEnv (w : Web) (σ : ExactResources.Env w.D Int) := fun k => opposite (σ k)
def free (w : Web) := market (freeRates w)

theorem negated (w : Web) (t : Ty) (σ : ExactResources.Env w.D Int) :
    ChargedTests.interp (free w) t (reverseEnv w σ) =
      opposite (ChargedTests.interp (free w) t σ) := by
  induction t generalizing σ with
  | var _ => rfl
  | arr _ _ ih jh =>
    funext z r
    apply propext
    unfold opposite
    rw [ChargedTests.interp,ChargedTests.interp,ih,jh]
    simp only [oppositeSupply,opposite]
    constructor
    · intro h i b
      simpa [Int.neg_add] using h (-i) (by simpa using b)
    intro h i b
    simpa [Int.neg_add] using h (-i) b
  | all t ih =>
    have e (P) : reverseEnv w (front P σ) = front (opposite P) (reverseEnv w σ) := by
      funext i;cases i <;> rfl
    funext z r
    apply propext
    unfold opposite free
    by_cases a : w.ty.arg z = 0
    · rw [ChargedTests.unrestricted _ _ _ _ _ a,ChargedTests.unrestricted _ _ _ _ _ a]
      constructor
      · intro h P
        have v := ih (front P σ)
        rw [e] at v
        exact (show opposite (ChargedTests.interp (free w) t (front P σ)) _ _ from
          v ▸ h (opposite P))
      intro h P
      have v := ih (front (opposite P) σ)
      have g : opposite (opposite P) = P := by funext x i;simp [opposite]
      rw [e,g] at v
      rw [← show free w = market (freeRates w) from rfl,v]
      exact h _
    rw [ChargedTests.fixed _ _ _ _ _ a,ChargedTests.fixed _ _ _ _ _ a]
    have v := ih (front (ChargedTests.priced (freeRates w).term) σ)
    rw [e,show opposite (ChargedTests.priced (freeRates w).term) =
      ChargedTests.priced (freeRates w).term by funext x i;simp [opposite,ChargedTests.priced,freeRates]] at v
    rw [← show free w = market (freeRates w) from rfl,v]
    simp [opposite,freeRates,ChargedTests.labelZero]

theorem zeroParts (t : Ty) (l : Bag w.D) (r : Int)
    (h : ∀ i, supply (ChargedTests.test (free w) t) l i ↔ i = r) :
    ∀ x, member x l → rigid w t x := by
  intro x k
  obtain ⟨l,rfl,a⟩ := k
  induction l generalizing r with
  | nil => cases a
  | cons z l ih =>
    simp only [← consB,addSupply,oneSupply] at h
    obtain ⟨u,v,g,d,e⟩ := (h r).mpr rfl
    rcases List.mem_cons.mp a with rfl|a
    · have b : ChargedTests.test (free w) t x (-u) := by
        have m := negated w t (ExactResources.empty _ _)
        exact (show opposite (ChargedTests.interp (free w) t (ExactResources.empty _ _)) x u from
          m ▸ (show ChargedTests.interp (free w) t (reverseEnv w (ExactResources.empty _ _)) x u from g))
      have k := (h _).mp ⟨_,_,b,d,rfl⟩
      have zero : u = 0 := by omega
      intro i
      constructor
      · intro s
        have p := (h _).mp ⟨_,_,s,d,rfl⟩
        omega
      rintro rfl
      exact zero ▸ g
    apply ih v a
    intro i
    constructor
    · intro j
      have p := (h _).mp ⟨_,_,g,j,rfl⟩
      omega
    rintro rfl
    exact d

def rigidStable (t : Ty) := ∀ z, rigid forest t z →
  (∀ i, i < 2 → test (mode (fixed i false)) t none z) → test (mode both) t none z

theorem lowerObstruction (s : rigidStable t) (e r) : ¬ Embeds 0 (F (W t)) (W t) e r := by
  intro a
  obtain ⟨z,b,h,l⟩ := separateAt a
  obtain ⟨_,x,_,_,_,_,k,g⟩ := factor a b
  have u : ∀ i, supply (ChargedTests.test (free forest) t) (forest.tm.arg x) i ↔ i = 0 :=
    fun i => (g _ _ zeroOK i).symm.trans (b i)
  apply l
  apply (k _ (onMode _) _).mpr
  exact (fitsMembers _ _).mpr (fun y v => s y (zeroParts t _ _ u y v) (fun i o =>
    (fitsMembers _ _).mp ((k _ (onMode _) _).mp (h i o)) _ v))

end F17.EmptyPath
