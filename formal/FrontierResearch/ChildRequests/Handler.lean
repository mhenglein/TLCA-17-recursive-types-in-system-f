import FrontierResearch.ChildRequests.Syntax

/-! A fixed finite list of openings limits a single invocation, regardless of how the continuation uses the supplied maps. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

open Tm
variable {s : Mode}

def cap (W : Web) (ξ : Env W.L R) (ρ : Env W.D R)
    (s : Mode) (u : Tm) (l : List (Parameter s)) :=
  run W (liftV W.D (val W u ξ ρ))
    (l.map fun v => port W (slot W s) (value W ξ ρ s v))

theorem atHandler (W : Web) (ξ : Env W.L R) (ρ : Env W.D R)
    (u : Tm) (t) (l : List (Parameter s)) (b m z r) :
    val W (handler s t u l) ξ ρ (require W b (W.tm.code m z)) r ↔
    cap W (push ξ) (shift W.L ρ) s u l z ((r,b),m) := by
  rw [handler,val,require,unroll,val,unroll,runVal]
  unfold cap
  congr 2
  unfold push front
  rw [ExactResources.upTm,ExactResources.shifted]

theorem limit (W : Web) (ξ : Env W.L R) (ρ : Env W.D R)
    (u : Tm) (l : List (Parameter s)) (a : Letter W s) (z : W.D) :
    spare (marks W (slot W s) a z) l.length (cap W ξ ρ s u l) := by
  let g := marks W (slot W s) a z
  let ports := l.map fun v => port W (slot W s) (value W ξ ρ s v)
  have h : ∀ x ∈ ports, perCall g 1 x := by
    intro x p
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp p
    exact flexible _ a z
  simpa only [ports,g,cap,List.length_map,Nat.zero_add] using
    listAt (unused g (val W u ξ ρ)) ports h

def Below (x y : Value A R) := ∀ a c, x a c → y a c

omit [Cost R] in
theorem up {x y : Value A R} (h : Below x y) : Below (liftV B x) (liftV B y) :=
  fun _ _ g => ⟨h _ _ g.1,g.2⟩

theorem apBelow (J : Slot A B) {x y : Value B R} {p q : Value A R}
    (g : Below x y) (h : Below p q) : Below (ap J x p) (ap J y q) := by
  rintro a _ ⟨l,i,j,r,s,rfl⟩
  exact ⟨_,_,_,g _ _ r,ChargedTests.widen h s,rfl⟩

theorem portBelow (W : Web) (J : Slot A W.D) {x y : Value A R} (h : Below x y) :
    Below (port W J x) (port W J y) :=
  fun _ _ ⟨l,z,e⟩ => ⟨l,ChargedTests.widen h z,e⟩

theorem runBelow {C : Type} {x y : Value W.D R}
    (g : Below x y) (v w : C → Value W.D R) (l : List C) (h : ∀ i ∈ l, Below (v i) (w i)) :
    Below (run W x (l.map v)) (run W y (l.map w)) := by
  induction l generalizing x y with
  | nil => exact g
  | cons z l ih =>
    exact ih (apBelow W.tm g (h _ List.mem_cons_self)) fun i u => h i (List.mem_cons_of_mem _ u)

end F17.ChildRequests
