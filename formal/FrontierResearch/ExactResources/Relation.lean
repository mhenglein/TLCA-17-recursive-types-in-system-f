import FrontierResearch.ExactResources.Gather

/-! A change of costs preserves zero and sums as relations, in
both directions. Substituting a value for a multiset of formal
requests is such a change. -/
namespace F17.ExactResources
open Cost

variable {A B R S : Type} [Cost R] [Cost S]


structure Change (R S : Type) [Cost R] [Cost S] where
  rel : R → S → Prop
  empty : ∀ s, rel 0 s ↔ s = 0
  sum : ∀ u v s, rel (u+v) s ↔ ∃ i j, rel u i ∧ rel v j ∧ i+j = s

def send (f : Change R S) (x : Value A R) : Value A S :=
  fun a s => ∃ r, x a r ∧ f.rel r s

theorem sendSupply (f : Change R S) (x : Value A R) (l : Bag A) (s) :
    supply (send f x) l s ↔ ∃ r, supply x l r ∧ f.rel r s := by
  obtain ⟨l,rfl⟩ := listRep l
  induction l generalizing s with
  | nil =>
    change s = 0 ↔ ∃ r, r = 0 ∧ f.rel r s
    simp [f.empty]
  | cons a l h =>
    rw [← consB,addSupply]
    simp only [h,addSupply,oneSupply]
    constructor
    · rintro ⟨i,j,⟨u,p,k⟩,⟨v,q,g⟩,rfl⟩
      exact ⟨_,⟨u,v,p,q,rfl⟩,(f.sum _ _ _).mpr ⟨i,j,k,g,rfl⟩⟩
    rintro ⟨_,⟨u,v,p,q,rfl⟩,t⟩
    obtain ⟨i,j,k,g,rfl⟩ := (f.sum _ _ _).mp t
    exact ⟨i,j,⟨u,p,k⟩,⟨v,q,g⟩,rfl⟩

def more (A : Type) (f : Change R S) : Change (R × Bag A) (S × Bag A) where
  rel r s := f.rel r.1 s.1 ∧ r.2 = s.2
  empty := by
    rintro ⟨s,b⟩
    change (f.rel 0 s ∧ 0 = b) ↔ (s,b) = (0,0)
    simp [f.empty,eq_comm]
  sum := by
    rintro ⟨r,a⟩ ⟨t,b⟩ ⟨s,c⟩
    change (f.rel (r+t) s ∧ a+b = c) ↔ _
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨i,j,k,g,rfl⟩ := (f.sum _ _ _).mp u
      exact ⟨(i,a),(j,b),⟨k,rfl⟩,⟨g,rfl⟩,rfl⟩
    rintro ⟨⟨i,d⟩,⟨j,e⟩,⟨k,l⟩,⟨g,h⟩,eq⟩
    change a = d at l
    change b = e at h
    subst d e
    exact ⟨(f.sum _ _ _).mpr ⟨i,j,k,g,congrArg Prod.fst eq⟩,congrArg Prod.snd eq⟩

theorem sendLift (B : Type) (f : Change R S) (x : Value A R) :
    send (more B f) (liftV B x) = liftV B (send f x) := by
  funext a s
  apply propext
  constructor
  · rintro ⟨⟨r,b⟩,⟨p,e⟩,⟨k,g⟩⟩
    exact ⟨⟨r,p,k⟩,g.symm.trans e⟩
  rintro ⟨⟨r,p,k⟩,e⟩
  exact ⟨(r,0),⟨p,rfl⟩,⟨k,e.symm⟩⟩

theorem sendFresh (A : Type) (f : Change R S) :
    send (more A f) (fresh A R) = fresh A S := by
  funext a s
  apply propext
  constructor
  · rintro ⟨_,rfl,k,g⟩
    exact Prod.ext ((f.empty _).mp k) g.symm
  intro h
  subst s
  exact ⟨_,rfl,(f.empty _).mpr rfl,rfl⟩

def evaluate (x : Value A R) : Change (R × Bag A) R where
  rel u r := ∃ i, supply x u.2 i ∧ u.1 + i = r
  empty := by
    intro r
    change (∃ i, supply x 0 i ∧ 0 + i = r) ↔ _
    simp [eq_comm]
  sum := by
    rintro ⟨r,l⟩ ⟨t,k⟩ s
    change (∃ i, supply x (l+k) i ∧ (r+t)+i = s) ↔ _
    constructor
    · rintro ⟨_,p,rfl⟩
      obtain ⟨u,v,h,g,rfl⟩ := (addSupply _ _ _ _).mp p
      exact ⟨_,_,⟨u,h,rfl⟩,⟨v,g,rfl⟩,(rearrange _ _ _ _).symm⟩
    rintro ⟨_,_,⟨u,h,rfl⟩,⟨v,g,rfl⟩,rfl⟩
    exact ⟨u+v,(addSupply _ _ _ _).mpr ⟨u,v,h,g,rfl⟩,rearrange _ _ _ _⟩

theorem evaluateLift (x : Value A R) (y : Value B R) :
    send (evaluate x) (liftV A y) = y := by
  funext b r
  apply propext
  constructor
  · rintro ⟨⟨s,l⟩,⟨p,e⟩,i,h,k⟩
    change l = 0 at e
    change s+i = r at k
    change supply x l i at h
    rw [e,zeroSupply] at h
    rwa [← k,h,addZero]
  intro p
  exact ⟨(r,0),⟨p,rfl⟩,0,(zeroSupply _ _).mpr rfl,addZero _⟩

theorem evaluateFresh (x : Value A R) :
    send (evaluate x) (fresh A R) = x := by
  funext a r
  apply propext
  change (∃ u : R × Bag A, u = (0,single a) ∧ ∃ i, supply x u.2 i ∧ u.1+i = r) ↔ _
  simp

end F17.ExactResources
