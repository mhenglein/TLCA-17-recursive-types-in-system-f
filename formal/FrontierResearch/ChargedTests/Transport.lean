import FrontierResearch.ChargedTests.Typing

/-! The cost monoid, allowed pairs and price of the requested
token can all be chosen after fixing the trace. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web} {R : Type} [Cost R]

theorem atZero {e q l} (h : table w e q l) :
    val w e (empty _ R) (empty _ _) (w.tm.code l q) 0 := by
  have a := ExactResources.natural w e (ExactResources.erase (Bag w.D) R)
    (empty _ _) (empty _ _)
  rw [ExactResources.sendEmpty,ExactResources.sendEmpty] at a
  rw [← a]
  exact ⟨0,h,rfl⟩

def test (m : Menu w R) (t : Ty) := interp m t (empty _ R)

theorem transfers {s t e q l} (h : Has 0 [] e (.arr s t)) (a : table w e q l)
    (m : Menu w R) {r} (v : supply (test m s) l r) : test m t q r := by
  have f := typed h (m := m) (σ := empty _ R) (ξ := empty _ R) (ρ := empty _ R)
    (fun _ => m.all _) (by intro i j k; simp at k) _ _ (atZero a)
  rw [interp,w.tm.left,w.tm.right] at f
  simpa only [test,zeroAdd] using f _ v

theorem other {s t e k} (h : Has 0 [] e (.arr s t)) (a : supply (table w e) k 0)
    (m : Menu w R) : supply (test m t) k 0 := by
  apply widen (x := ExactResources.offer R (fun q => test m t q 0))
  · rintro q _ ⟨p,rfl⟩;exact p
  apply ExactResources.provided
  exact ExactResources.suppliesZero (fun _ b =>
    transfers h b m ((zeroSupply _ _).mpr rfl)) a

theorem transport {s t e d p q} (h : Embeds 0 s t e d) (a : trace w e d p q)
    (m : Menu w R) (r : R) : test m s p r ↔ test m t q r := by
  constructor
  · exact fun v => transfers h.code a.1 m ((oneSupply _ _ _).mpr v)
  intro v
  obtain ⟨k,b,z⟩ := a.2
  exact transfers h.decode b m ((addSupply _ _ _ _).mpr
    ⟨r,0,(oneSupply _ _ _).mpr v,other h.code z m,addZero _⟩)

end F17.ChargedTests
