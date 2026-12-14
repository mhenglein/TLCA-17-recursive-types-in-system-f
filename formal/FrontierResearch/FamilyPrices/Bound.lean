import FrontierResearch.FamilyPrices.Profiles

/-! The same finite book works regardless of the sizes of the bags, the choice of coloring and the token in the priced coordinate. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

theorem covered (V W : Web) (k : Nat) (φ : W.D → Bool) (n : Nat → W.D → Key k)
    (t : Ty) (b : W.D) (h : bounded W k t b) :
    ∃ f ∈ book V k t, represents V W φ n t b f := by
  classical
  induction t generalizing n b with
  | var i =>
    exact ⟨param V k i (n i b),List.mem_map.mpr ⟨_,inKeys _,rfl⟩,fun _ => rfl⟩
  | arr u t x y =>
    obtain ⟨l,j,e⟩ := group V W φ n u (W.tm.arg b) fun z v => x n z (h.1 z v)
    obtain ⟨f,a,r⟩ := y n _ h.2
    refine ⟨arrow V k l f,List.mem_flatMap.mpr ⟨l,j,List.mem_map.mpr ⟨f,a,rfl⟩⟩,?_⟩
    intro d
    funext p i
    rw [arrow,r d,e d,readArr]
  | all t y =>
    let z := W.ty.result b
    let N (x : W.D) : Key k := .inl (φ x)
    have pos : rate (paint V W φ) = lookup (privateRate V k) N := rfl
    obtain ⟨f,a,r⟩ := y (front N n) z h.2
    have free : ∃ M : W.D → Key k, W.ty.arg b = 0 →
        ∀ (c : Tariff V W) (σ : Nat → Fee V W) p i,
          (∀ P, read c t (front P σ) z p i) ↔
          (∀ q, read c t (front (lookup (extremes V k q) M) σ) z p i) := by
      by_cases v : W.ty.arg b = 0
      · obtain ⟨M,m⟩ := names (V := V) (h.1 v)
        exact ⟨M,fun _ => m⟩
      exact ⟨N,fun y => False.elim (v y)⟩
    obtain ⟨M,m⟩ := free
    obtain ⟨g,l,o⟩ := y (front M n) z h.2
    let b' := decide (W.ty.arg b = 0)
    have j : b' ∈ [false,true] := by cases b' <;> simp
    refine ⟨charge V k b' f g,List.mem_flatMap.mpr
      ⟨b',j,List.mem_flatMap.mpr ⟨f,a,List.mem_map.mpr ⟨g,l,rfl⟩⟩⟩,?_⟩
    intro d
    funext p i
    unfold represents at r o
    simp only [charge,r,useFront,o,readAll,b',decide_eq_true_eq,pos]
    by_cases v : W.ty.arg b = 0
    · simp only [v,true_implies]
      exact propext (and_congr Iff.rfl (imp_congr_right fun _ => (m v _ _ _ _).symm))
    simp [v,z]

def blank (V : Web) (k : Nat) : Nat → Dict V k := fun _ _ _ _ => False
def init (V W : Web) : Nat → Fee V W := fun _ _ _ _ => False

theorem finite (V W : Web) (k : Nat) (t : Ty) (φ : W.D → Bool) (b : W.D)
    (h : bounded W k t b) :
    ∃ f ∈ book V k t, f (blank V k) = read (paint V W φ) t (init V W) b := by
  obtain ⟨f,a,u⟩ := covered V W k φ (fun _ _ => .inl false) t b h
  exact ⟨f,a,u _⟩

end F17.FamilyPrices
