import FrontierResearch.LocalCharges.ShiftAt

/-! A single paid entry of the actual encoder suffices.
The charge is local to the specified occurrence at each end. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
variable {s t b : Ty} {e d : Tm} {p : Bool} {u v x y z : Node} {r : List Bool}
  {w : Bag Nat} {k : Bag Node}

open ChargedTests (Menu interp rigid test priced fixed freeRates market moves zeros)
open MarkerChanges (free)
variable {h : Node → Int} {σ : Env Node Int} {c : Int}

variable {a : Ty} {u' v' q : Node} {l : List Bool}
open FiniteSpecialisation.Relative (T)
open MarkerChanges (dummy Station)


theorem cleanOf (n : count 3 x = 0) : clean t x :=
  original n ▸ washed t x

theorem isolate (f : Has 0 [] e (.arr s t))
    (m : table forest e y (single u')) (j : rigid forest s u) (g : rigid forest t x)
    (o : clean s u) (n : clean t x)
    (p : Place a 0 q true s u u' l) (d : Place b w z true t x y r) :
    w = 0 ∧ ∀ h, localBill b z h = localBill a q h := by
  have e (h : Node → Int) (c : Int) (k : w = 0 → c = localBill b z h) :
      0 + -localBill a q h + c = 0 := by
    have v := backwards p o h 0 ((j _).mpr rfl)
    have t := ChargedTests.transfers f m _ ((oneSupply _ _ _).mpr v)
    exact (g _).mp (forwards d n k _ t)
  constructor
  · apply Classical.byContradiction;intro t
    have i := e (fun _ => 0) 1 (fun v => False.elim (t v))
    have j := e (fun _ => 0) 0 (fun v => False.elim (t v))
    omega
  intro h
  have i := e h _ (fun _ => rfl)
  omega

theorem actual (f : Embeds 0 s t e d) (j : Input 1 3 s u u') (n : count 3 u = 0)
    (p : Place a 0 q true s u u' l) (m : trace forest e d u v) :
    trace forest e d u (wash.term v) ∧
    ∃ x y k b z r, Bridge 1 3 s t e d u u' (wash.term v) x y k ∧
      clean t x ∧ Place b 0 z true t x y r ∧ ∀ h, localBill b z h = localBill a q h := by
  have g := fresh n m
  obtain ⟨x,y,k,h⟩ := MarkerChanges.connect f j n g
  obtain ⟨b,w,z,r,d⟩ := MarkerChanges.choose h.visible
  have l := prior (washed _ _) h.previous
  obtain ⟨rfl,i⟩ := isolate f.code h.encode j.old h.before (cleanOf n) l p d
  exact ⟨g,_,_,_,_,_,_,h,l,d,i⟩

end F17.LocalCharges
