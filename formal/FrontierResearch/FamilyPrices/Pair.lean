import FrontierResearch.FamilyPrices.Trace

/-! A binary tariff. Either input can trigger the private tariff. Only the first pays. -/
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
abbrev lane (W : Web) : Unit → Web := fun _ => W
abbrev Fee (V W : Web) := Rate V (lane W) Int
abbrev Pay (V : Web) := Value V.D Int
abbrev Tariff (V W : Web) := V.D → W.D → Int
def rate (c : Tariff V W) : Fee V W := fun a b r => r = c a (b ())

open ChargedTests (priced labelZero exactly noEmpty)

def fixed (c : Tariff V W) : Menu V (lane W) Int where
  permits L K P := (L = noneV _ _ ∧ K = fun _ => nothing _) ∨
    (L = priced (fun _ => 0) ∧ K = (fun _ _ => True) ∧ P = rate c)
  all _ := .inl ⟨rfl,rfl⟩

def read (c : Tariff V W) (t : Ty) (σ : Nat → Fee V W) (b : W.D) : Pay V :=
  fun a r => test (fixed c) t σ a (fun _ => b) r

def allIn (W : Web) (l : Bag W.D) (f : W.D → Pay V) : Pay V :=
  fun x r => ∀ y, member y l → f y x r

variable (c : Tariff V W)

theorem readArr (s t σ a b r) :
    read c (.arr s t) σ b a r ↔
      ∀ u, supply (allIn W (W.tm.arg b) (read c s σ)) (V.tm.arg a) u →
        read c t σ (W.tm.result b) (V.tm.result a) (r+u) := by
  have eq : across (test (fixed c) s σ) (fun _ => W.tm.arg b) =
      allIn W (W.tm.arg b) (read c s σ) := by
    funext x i
    apply propext
    constructor
    · exact fun h y j => h (fun _ => y) fun _ => j
    intro h y j
    have e : (fun _ : Unit => y ()) = y := funext (by rintro ⟨⟩;rfl)
    rw [← e]
    exact h (y ()) (j ())
  simp only [read,test,eq]

theorem readAll (t σ a b r) :
    read c (.all t) σ b a r ↔
      read c t (front (rate c) σ) (W.ty.result b) (V.ty.result a) r ∧
      (V.ty.arg a = 0 → W.ty.arg b = 0 →
        ∀ P, read c t (front P σ) (W.ty.result b) (V.ty.result a) r) := by
  constructor
  · intro h
    constructor
    · have f := h _ _ _ (.inr ⟨rfl,rfl,rfl⟩)
        (fun _ => (fitsMembers _ _).mpr fun _ _ => trivial) 0
        (by rw [exactly,labelZero])
      rw [addZero] at f
      exact f
    · intro u v P
      have f := h _ _ P ((fixed c).all _) (fun _ => by rw [v]; exact fitsEmpty _) 0
        (by rw [u]; exact (zeroSupply _ _).mpr rfl)
      rw [addZero] at f
      exact f
  rintro ⟨x,y⟩ L K P (⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩) j i k
  · have v : V.ty.arg a = 0 := Classical.byContradiction fun n => noEmpty _ n _ k
    have u : W.ty.arg b = 0 := by
      have p : fits (nothing _) (W.ty.arg b) := j ()
      obtain ⟨l,h⟩ := listRep (W.ty.arg b)
      rw [← h,ExactResources.fitsAt] at p
      cases l with
      | nil => exact h.symm
      | cons => exact False.elim (p _ List.mem_cons_self)
    rw [v,zeroSupply] at k
    rw [k,addZero]
    exact y v u P
  rw [exactly,labelZero] at k
  rw [k,addZero]
  exact x

end F17.FamilyPrices
