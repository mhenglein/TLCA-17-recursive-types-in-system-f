import FrontierResearch.ExactResources.One

/-! A closed program has weight zero. In particular a token carried
with exactly one use retains its weight. Both sorts contribute. -/
namespace F17.ExactResources
open Cost
open SwappedModels (add front next head tail)

variable {A B R S : Type} [Cost R] [Cost S]


def sum (g : A → Int) : List A → Int
  | [] => 0
  | a::l => g a + sum g l

theorem sumPerm (g : A → Int) {l r} (p : List.Perm l r) : sum g l = sum g r := by
  induction p with
  | nil => rfl
  | cons _ _ h => rw [sum,sum,h]
  | swap => rw [sum,sum,sum,sum]; omega
  | trans _ _ i j => exact i.trans j

def weight (g : A → Int) (l : Bag A) : Int := Quotient.liftOn l (sum g) fun _ _ => sumPerm g

theorem weightSum (g : A → Int) (l r) : weight g (l+r) = weight g l + weight g r := by
  obtain ⟨k,rfl⟩ := listRep l
  obtain ⟨m,rfl⟩ := listRep r
  change sum g (k++m) = sum g k + sum g m
  induction k with
  | nil => simp [sum]
  | cons a k ih => rw [List.cons_append,sum,sum,ih,Int.add_assoc]

@[simp] theorem weightZero (g : A → Int) : weight g 0 = 0 := rfl
@[simp] theorem weightOne (g : A → Int) (a) : weight g (single a) = g a :=
  Int.add_zero _

structure Grade (w : Web) where
  term : w.D → Int
  label : w.L → Int
  app : ∀ l p, term (w.tm.code l p) + weight term l = term p
  inst : ∀ l p, term (w.ty.code l p) + weight label l = term p

structure Charge (R : Type) [Cost R] where
  rate : R → Int
  zero : rate 0 = 0
  sum : ∀ i j, rate (i+j) = rate i + rate j

def raise (c : Charge R) (g : A → Int) : Charge (R × Bag A) where
  rate u := c.rate u.1 + weight g u.2
  zero := by change c.rate 0 + weight g 0 = 0; simp [c.zero]
  sum u v := by
    change c.rate (u.1+v.1) + weight g (u.2+v.2) = _ + _
    rw [c.sum,weightSum];omega

def balanced (c : Charge R) (g : A → Int) (x : Value A R) :=
  ∀ a r, x a r → c.rate r = g a

theorem totalCost {c : Charge R} {g : A → Int} {x l r} (b : balanced c g x)
    (z : supply x l r) : c.rate r = weight g l := by
  obtain ⟨l,rfl⟩ := listRep l
  induction l generalizing r with
  | nil => rw [show r = 0 from z,c.zero];rfl
  | cons a l ih =>
    obtain ⟨u,v,p,q,rfl⟩ := (show gather x (a::l) r from z)
    rw [c.sum,b _ _ p,ih q,← consB,weightSum,weightOne]

theorem balanceAp {c : Charge R} {g : A → Int} {d : B → Int} {x f} {z : Slot A B}
    (a : ∀ l p, d (z.code l p) + weight g l = d p)
    (u : balanced c d f) (v : balanced c g x) : balanced c d (ap z f x) := by
  rintro p _ ⟨l,i,j,h,q,rfl⟩
  rw [c.sum,u _ _ h,totalCost v q,a]

theorem balanceAbs {c : Charge R} {g : A → Int} {d : B → Int} {f} {z : Slot A B}
    (a : ∀ l p, d (z.code l p) + weight g l = d p)
    (u : balanced (raise c g) d f) : balanced c d (absV z f) := by
  intro p r h
  have b : c.rate r + weight g (z.arg p) = d (z.result p) :=
    u _ (r,z.arg p) h
  have y := a (z.arg p) (z.result p)
  rw [z.eta] at y
  omega


theorem balanceShift {c : Charge R} (u : B → Int) {g : A → Int} {ρ}
    (a : ∀ i, balanced c g (ρ i)) : ∀ i, balanced (raise c u) g (shift B ρ i) := by
  rintro i p ⟨r,l⟩ ⟨h,k⟩
  change l = 0 at k
  change c.rate r + weight u l = _
  rw [k,weightZero,Int.add_zero]
  exact a i _ _ h

theorem balancePush {c : Charge R} {g : A → Int} {ρ}
    (a : ∀ i, balanced c g (ρ i)) : ∀ i, balanced (raise c g) g (push ρ i) := by
  rintro (_|i)
  · intro p r h
    change r = (0,single p) at h
    subst r
    change c.rate 0 + weight g (single p) = _
    rw [c.zero,Int.zero_add,weightOne]
  exact balanceShift g a i

variable {w : Web}

theorem balanceVal (g : Grade w) (m : Tm) {c : Charge R}
    {ξ : Env w.L R} {ρ : Env w.D R} (a : ∀ i, balanced c g.label (ξ i))
    (b : ∀ i, balanced c g.term (ρ i)) : balanced c g.term (val w m ξ ρ) := by
  induction m generalizing R with
  | var i => exact b i
  | app f x ih is => exact balanceAp g.app (ih a b) (is a b)
  | inst f t ih =>
    apply balanceAp g.inst (ih a b)
    cases t with
    | var i => exact a i
    | _ => exact fun _ _ e => False.elim e
  | lam a' x ih => exact balanceAbs g.app (ih (balanceShift _ a) (balancePush b))
  | gen x ih => exact balanceAbs g.inst (ih (balancePush a) (balanceShift _ b))

def trivialCost (R : Type) [Cost R] : Charge R :=
  ⟨fun _ => 0,rfl,fun _ _ => rfl⟩

theorem conserved (g : Grade w) {m q l} (v : table w m q l) : g.term q = weight g.term l := by
  have a : balanced (trivialCost (Bag w.D)) g.term (raw w m) :=
    balanceVal g _ (fun _ _ _ z => False.elim z) (fun _ _ _ z => False.elim z)
  have h : 0 = g.term (w.tm.code l q) := a _ _ v
  rw [← g.app l q,← h,Int.zero_add]

theorem sameWeight (g : Grade w) {e d p q} (u : trace w e d p q) :
    g.term q = g.term p := (conserved g u.1).trans (weightOne _ _)

end F17.ExactResources
