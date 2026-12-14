import FrontierResearch.ExactResources.Relation

/-! Argument slots at term and type abstractions can have different
sets of tokens. Each application charges the entire requested bag. -/
namespace F17.ExactResources
open Cost

variable {A B R S : Type} [Cost R] [Cost S]


structure Slot (A B : Type) where
  code : Bag A → B → B
  arg : B → Bag A
  result : B → B
  left : ∀ l p, arg (code l p) = l
  right : ∀ l p, result (code l p) = p
  eta : ∀ p, code (arg p) (result p) = p

structure Web where
  D : Type
  L : Type
  tm : Slot D D
  ty : Slot L D

def ap (w : Slot A B) (f : Value B R) (x : Value A R) : Value B R :=
  fun p r => ∃ l i j, f (w.code l p) i ∧ supply x l j ∧ i+j = r

def absV (w : Slot A B) (f : Value B (R × Bag A)) : Value B R :=
  fun p r => f (w.result p) (r,w.arg p)

omit [Cost R] in
theorem unroll (w : Slot A B) (f : Value B (R × Bag A)) (l p r) :
    absV w f (w.code l p) r ↔ f p (r,l) := by
  simp only [absV,w.left,w.right]

theorem beta (w : Slot A B) (f : Value B (R × Bag A)) (x : Value A R) :
    ap w (absV w f) x = send (evaluate x) f := by
  funext p r
  apply propext
  constructor
  · rintro ⟨l,i,j,h,k,e⟩
    exact ⟨(i,l),(unroll _ _ _ _ _).mp h,j,k,e⟩
  rintro ⟨⟨i,l⟩,h,j,k,e⟩
  exact ⟨l,i,j,(unroll _ _ _ _ _).mpr h,k,e⟩

theorem eta (w : Slot A B) (f : Value B R) :
    absV w (ap w (liftV A f) (fresh A R)) = f := by
  funext p r
  apply propext
  constructor
  · rintro ⟨l,⟨i,b⟩,t,⟨h,q⟩,k,e⟩
    change b = 0 at q
    subst b
    rw [freshCost] at k
    subst t
    change (i+0,0+l) = (r,w.arg p) at e
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    simp only [w.eta] at h
    exact h
  intro h
  refine ⟨w.arg p,(r,0),(0,w.arg p),⟨?_,rfl⟩,(freshCost _ _).mpr rfl,
    Prod.ext (addZero _) (zeroAdd _)⟩
  rwa [w.eta]

theorem sendApp (w : Slot A B) (c : Change R S) (f : Value B R) (x : Value A R) :
    send c (ap w f x) = ap w (send c f) (send c x) := by
  funext p s
  apply propext
  constructor
  · rintro ⟨_,⟨l,i,j,h,k,rfl⟩,t⟩
    obtain ⟨u,v,a,b,rfl⟩ := (c.sum _ _ _).mp t
    exact ⟨l,u,v,⟨i,h,a⟩,(sendSupply _ _ _ _).mpr ⟨j,k,b⟩,rfl⟩
  rintro ⟨l,u,v,⟨i,h,a⟩,g,rfl⟩
  obtain ⟨j,k,b⟩ := (sendSupply _ _ _ _).mp g
  exact ⟨_,⟨l,i,j,h,k,rfl⟩,(c.sum _ _ _).mpr ⟨u,v,a,b,rfl⟩⟩

theorem sendAbs (w : Slot A B) (c : Change R S) (f : Value B (R × Bag A)) :
    send c (absV w f) = absV w (send (more A c) f) := by
  funext p s
  apply propext
  constructor
  · rintro ⟨r,h,k⟩
    exact ⟨(r,w.arg p),h,k,rfl⟩
  rintro ⟨⟨r,l⟩,h,k,e⟩
  change l = w.arg p at e
  subst l
  exact ⟨r,h,k⟩

def inclusion (A R : Type) [Cost R] : Change R (R × Bag A) where
  rel r y := (r, (0 : Bag A)) = y
  empty s := eq_comm
  sum r t s := by
    have e : (r, (0 : Bag A)) + (t,0) = (r+t,0) := Prod.ext rfl (addZero _)
    constructor
    · intro h; exact ⟨_,_,rfl,rfl,e.trans h⟩
    rintro ⟨_,_,rfl,rfl,h⟩
    exact e.symm.trans h

theorem inc (B : Type) (x : Value A R) :
    send (inclusion B R) x = liftV B x := by
  funext a y
  obtain ⟨r,b⟩ := y
  apply propext
  change (∃ t, x a t ∧ (t, (0 : Bag B)) = (r,b)) ↔ x a r ∧ b = 0
  constructor
  · rintro ⟨t,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨h,rfl⟩
  rintro ⟨h,rfl⟩; exact ⟨r,h,rfl⟩

end F17.ExactResources
