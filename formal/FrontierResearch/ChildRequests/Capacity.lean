import FrontierResearch.ChildRequests.Copies

/-! An application can add the bounds at its head and at its argument supply. The costs of the surrounding program must remain exactly the same. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

def spare (g : Marks A) (n : Nat) (x : Value B (R × Bag A)) :=
  ∀ b r k, x b (r,copies g.main k) → n < k → 2 ≤ k ∧ x b (r,change g k)

def perCall (g : Marks A) (n : Nat) (x : Value B (R × Bag A)) :=
  spare g n (supply x)

omit [Cost R] in
theorem unused (g : Marks A) (x : Value B R) : spare g 0 (liftV A x) := by
  intro b r k u a
  exact False.elim (Nat.ne_of_gt a (vanish u.2.symm))

theorem applyAt {C : Type} (J : Slot C B) {g : Marks A} {m n : Nat}
    {f : Value B (R × Bag A)} {x : Value C (R × Bag A)}
    (v : spare g m f) (h : perCall g n x) : spare g (m+n) (ap J f x) := by
  rintro b _ k ⟨l,⟨i,p⟩,⟨j,q⟩,z,y,e⟩ small
  obtain ⟨rfl,o⟩ := Prod.mk.inj e
  obtain ⟨a,c,rfl,rfl,rfl⟩ := summand o
  by_cases d : m < a
  · obtain ⟨u,t⟩ := v _ _ _ z d
    exact ⟨by omega,l,_,_,t,y,Prod.ext rfl (join g u c)⟩
  have u : n < c := by omega
  obtain ⟨s,t⟩ := h _ _ _ y u
  exact ⟨by omega,l,_,_,z,t,Prod.ext rfl (by
    change copies g.main a + change g c = change g (a+c)
    rw [comm _ (change g c),join g s,Nat.add_comm])⟩

def run (W : Web) {S : Type} [Cost S] (f : Value W.D S) :
    List (Value W.D S) → Value W.D S
  | [] => f
  | x::xs => run W (ap W.tm f x) xs

theorem listAt {g : Marks A} {m : Nat} {f : Value W.D (R × Bag A)}
    (v : spare g m f) (xs : List (Value W.D (R × Bag A))) (h : ∀ x ∈ xs, perCall g 1 x) :
    spare g (m+xs.length) (run W f xs) := by
  induction xs generalizing f m with
  | nil => exact v
  | cons x xs ih =>
    rw [run,List.length_cons,show m+(xs.length+1) = m+1+xs.length by omega]
    exact ih (applyAt W.tm v (h _ List.mem_cons_self)) fun z h' => h z (List.mem_cons_of_mem _ h')

end F17.ChildRequests
