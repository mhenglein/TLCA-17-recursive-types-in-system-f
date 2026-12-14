import FrontierResearch.ExactResources.Bags

/-! Supply one cost for every occurrence in a bag of tokens. -/
namespace F17.ExactResources
open Cost

variable {A B R S : Type} [Cost R] [Cost S]


abbrev Value (A R : Type) := A → R → Prop

def gather (x : Value A R) : List A → R → Prop
  | [], r => r = 0
  | a::l, r => ∃ u v, x a u ∧ gather x l v ∧ u+v = r

theorem concat (x : Value A R) (l k r) : gather x (l++k) r ↔
    ∃ u v, gather x l u ∧ gather x k v ∧ u+v = r := by
  induction l generalizing r with
  | nil => simp [gather]
  | cons a l h =>
    simp only [List.cons_append,gather,h]
    constructor
    · rintro ⟨u,_,p,⟨v,w,q,z,rfl⟩,rfl⟩
      exact ⟨u+v,w,⟨u,v,p,q,rfl⟩,z,assoc _ _ _⟩
    rintro ⟨_,w,⟨u,v,p,q,rfl⟩,z,rfl⟩
    exact ⟨u,v+w,p,⟨v,w,q,z,rfl⟩,(assoc _ _ _).symm⟩

theorem permute (x : Value A R) {l k} (e : List.Perm l k) (r) :
    gather x l r → gather x k r := by
  induction e generalizing r with
  | nil => exact id
  | cons _ _ h =>
    rintro ⟨u,v,p,q,b⟩
    exact ⟨u,v,p,h v q,b⟩
  | swap =>
    rintro ⟨u,_,p,⟨v,w,q,z,rfl⟩,rfl⟩
    exact ⟨v,u+w,q,⟨u,w,p,z,rfl⟩,by rw [← assoc,comm v,assoc]⟩
  | trans _ _ f g => exact fun h => g r (f r h)

def supply (x : Value A R) (k : Bag A) : R → Prop :=
  Quotient.liftOn k (gather x) (fun _ _ e => funext fun r =>
    propext ⟨permute x e r,permute x (List.Perm.symm e) r⟩)

@[simp] theorem zeroSupply (x : Value A R) (r) : supply x 0 r ↔ r = 0 := Iff.rfl
theorem addSupply (x : Value A R) (l k : Bag A) (r) : supply x (l+k) r ↔
    ∃ u v, supply x l u ∧ supply x k v ∧ u+v = r := by
  obtain ⟨l,rfl⟩ := listRep l
  obtain ⟨k,rfl⟩ := listRep k
  exact concat x l k r

@[simp] theorem oneSupply (x : Value A R) (a r) : supply x (single a) r ↔ x a r := by
  change gather x [a] r ↔ _
  simp [gather]

def coin (A : Type) : Value A (Bag A) := fun a r => r = single a
def fresh (A R : Type) [Cost R] : Value A (R × Bag A) := fun a r => r = (0,single a)
def liftV (B : Type) (x : Value A R) : Value A (R × Bag B) :=
  fun a r => x a r.1 ∧ r.2 = 0

theorem coinCost (x y : Bag A) : supply (coin A) x y ↔ y = x := by
  obtain ⟨l,rfl⟩ := listRep x
  induction l generalizing y with
  | nil => rfl
  | cons a l h =>
    rw [← consB,addSupply]
    simp [h,coin,eq_comm]

theorem freshCost (x : Bag A) (y : R × Bag A) : supply (fresh A R) x y ↔ y = (0,x) := by
  obtain ⟨l,rfl⟩ := listRep x
  induction l generalizing y with
  | nil => rfl
  | cons a l h =>
    rw [← consB,addSupply]
    simp only [oneSupply,h]
    change (∃ u v, u = ((0 : R),single a) ∧ v = (0,bag l) ∧ u+v = y) ↔ _
    simp [show ((0 : R),single a) + (0,bag l) = (0,single a + bag l) from
      Prod.ext (addZero _) rfl,eq_comm]

end F17.ExactResources
