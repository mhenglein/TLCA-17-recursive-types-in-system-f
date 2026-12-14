import FrontierResearch.TraceRelabeling.Result

/-! A test forcing a reversible translation between an earlier
price set and an intermediate one. Use one choice of X and Y. -/
namespace F17.AddressPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w : Web}

def addSet (a b : Pred R) : Pred R :=
  fun z => ∃ i j, a i ∧ b j ∧ i+j = z

def step (x y c : Pred R) := imp (imp c x) y

def relay (x y c a : Pred R) :=
  imp (addSet (imp c a) (imp (step x y a) y)) y

theorem into (x y c a : Pred R) (r) : step x y c r → relay x y c a r := by
  rintro v _ ⟨i,j,u,t,rfl⟩
  have h := TraceRelabeling.reversed
    (z := y) (TraceRelabeling.reversed (d := i) (a := c) (b := a) u x)
  have b := t _ (h _ v)
  rw [← assoc,comm j i,comm _ r] at b
  exact b

def challenge (c a : Pred R) := addSet (imp c a) (imp a c)

theorem accepts (c a : Pred R) : relay c (challenge c a) c a 0 := by
  rintro _ ⟨u,v,h,g,rfl⟩
  have k : step c (challenge c a) a u := fun j l => ⟨u,j,h,l,rfl⟩
  rw [zeroAdd,comm]
  exact g _ k

theorem returns {c a : Pred R} (r : relay c (challenge c a) c a 0 →
    step c (challenge c a) c 0) :
    ∃ u v, imp c a u ∧ imp a c v ∧ u+v = 0 := by
  have h := r (accepts c a) 0 (fun i z => by rwa [zeroAdd])
  rw [zeroAdd] at h
  exact h

theorem forces (k : ∀ u v : R, u+v = 0 → u = 0 ∧ v = 0)
    {c a : Pred R} (r : relay c (challenge c a) c a 0 → step c (challenge c a) c 0) :
    c = a := by
  obtain ⟨u,v,l,h,o⟩ := returns r
  obtain ⟨rfl,rfl⟩ := k u v o
  funext i
  exact propext ⟨fun z => by simpa using l _ z,fun z => by simpa using h _ z⟩

end F17.AddressPrices
