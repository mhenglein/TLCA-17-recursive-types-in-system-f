import FrontierResearch.SelectorReader.Typing

/-! Only the new predicates for I and B must admit unions.
The arbitrary candidate at a free tag can still reject unions. -/
namespace F17.SelectorReader
open Pure.Model
open Height (sub)
open Tags (Can ap bot cb closedAp)
open ProperSubtree.Interval (Pred le)

def B := Ty.all (.arr (.arr I (.var 0)) (.var 0))

inductive Slot where
  | one
  | read

def ty : Slot → Ty
  | .one => I
  | .read => B

def Free (t : Ty) := t ≠ I ∧ t ≠ B

theorem shape (i) : (ty i).ok 0 ∧ ∀ p, Diagonal.check p (ty i) := by
  cases i <;> simp [ty,B,I,Ty.ok,Diagonal.check,Diagonal.safe,Instances.sign]

theorem spare (n) : ∃ t, Ty.ok 0 t ∧ t ≠ n ∧ Free t := by
  obtain ⟨t,o,h⟩ := ProperSubtree.spare [n,I,B]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact ⟨t,o,h⟩

def Covered (P : Pred) (x : D) :=
  ∀ a, Visible a → x a → ∃ y, P y ∧ y a
def Complete (P : Pred) := ∀ x, Covered P x → P x

theorem Complete.base {P} (b : Complete P) : P bot :=
  b bot (fun _ _ v => False.elim v)

theorem Complete.down {P} (b : Complete P) {x y} (p : below x y) (u : P y) : P x :=
  b x (fun a o v => ⟨y,u,p a o v⟩)

def largest (P : Pred) : D := fun a => ∃ x, Closed x ∧ P x ∧ x a

theorem closedLargest (P) : Closed (largest P) := by
  rintro a b h ⟨x,c,u,v⟩
  exact ⟨x,c,u,c h v⟩

theorem Complete.top {P} (b : Complete P) : P (largest P) :=
  b _ (by rintro a _ ⟨x,_,u,v⟩; exact ⟨x,u,v⟩)

theorem includes {P x} (c : Closed x) (h : P x) : sub x (largest P) :=
  fun _ u => ⟨x,c,h,u⟩

abbrev Family := Slot → Pred
def incl (A B : Family) := ∀ i, le (A i) (B i)
def stable (A : Family) := ∀ i, Complete (A i)
theorem same (A) : incl A A := fun _ _ h => h

def act (f : D) (t : Ty) (x : D) := ap (ap f (code t)) x

def Input (s : Slot) (P R : Pred) (x : D) : Prop :=
  match s with
  | .one => R x
  | .read => ∀ y, Closed y → P y → R (ap x y)

def Test (s : Slot) (P R S : Pred) (t : Ty) (f : D) :=
  ∀ x, Closed x → Clean x → Input s P R x → S (act f t x)

def F (A C : Family) (s : Slot) (f : D) :=
  (∀ t, Ty.ok 0 t → Free t → ∀ q : Can, Good q.holds →
     Test s (C .one) q.holds q.holds t f) ∧
  ∀ i, Test s (C .one) (A i) (C i) (ty i) f

theorem inputMono {s P P' R R' x} (p : le P' P) (q : le R R') (v : Input s P R x) :
    Input s P' R' x := by
  cases s
  · exact q _ v
  exact fun y c u => q _ (v y c (p y u))

theorem variance {A A' C C'} (i : incl A' A) (j : incl C C') : incl (F A C) (F A' C') :=
  fun _ _ h => ⟨fun t o d q g x c m v => h.1 t o d q g x c m
    (inputMono (j .one) (fun _ y => y) v),
    fun k x c m v => j k _ (h.2 k x c m (inputMono (j .one) (i k) v))⟩

theorem support {P f} (h : Covered P f) (t) {x} (c : Closed x) (d : Clean x)
    (a) (o : Visible a) (v : act f t x a) : ∃ g, P g ∧ act g t x a := by
  obtain ⟨us,⟨vs,k,l⟩,m⟩ := v
  obtain ⟨g,u,w⟩ := h _ (.next (tagLegal t) l (.next ⟨c,.inl d⟩ m o)) k
  exact ⟨g,u,us,⟨vs,w,l⟩,m⟩

/-- At a free tag, shrink the arbitrary output candidate to a
principal one. For B the generator is x applied to the greatest I input. -/
theorem refineInput {s P} (b : Complete P) {q : Can} (g : Good q.holds)
    {x} (c : Closed x) (u : Input s P q.holds x) :
    ∃ z, Clean z ∧ q.holds z ∧ Input s P (principal z).holds x := by
  cases s with
  | one => exact ⟨x,g.cap c u,u,below.refl _⟩
  | read =>
    have v := u _ (closedLargest P) b.top
    exact ⟨_,g.cap (closedAp c _) v,v,
      fun _ e p => below.ofSub ((sub.refl _).app (includes e p))⟩

theorem preserved (A) {C} (b : stable C) : stable (F A C) := by
  intro s f h
  constructor
  · intro t o d q g x c m u
    obtain ⟨z,v,w,p⟩ := refineInput (b .one) g c u
    apply g.down _ w
    intro a y e
    obtain ⟨r,k,l⟩ := support h t c m a y e
    exact k.1 t o d (principal z) (principalGood v) x c m p a y l
  intro i x c m u
  apply b i
  intro a y e
  obtain ⟨r,k,l⟩ := support h (ty i) c m a y e
  exact ⟨_,k.2 i x c m u,l⟩

structure Bounds (A C : Family) : Prop where
  complete : stable A
  down : incl (F C A) A
  up : incl C (F A C)

def L (i : Slot) (x : D) := ∀ A C, Bounds A C → A i x
def U (i : Slot) (x : D) := ∃ A C, Bounds A C ∧ C i x

theorem lower {A C} (p : Bounds A C) : incl L A := fun _ _ h => h A C p
theorem upper {A C} (p : Bounds A C) : incl C U := fun _ _ h => ⟨A,C,p,h⟩

theorem bounds : Bounds L U where
  complete := by
    intro i x v A C p
    apply p.complete i
    intro a o m
    obtain ⟨y,k,h⟩ := v a o m
    exact ⟨y,lower p i y k,h⟩
  down := fun i x h _ _ p => p.down i x (variance (upper p) (lower p) i x h)
  up := by
    rintro i x ⟨A,C,p,h⟩
    exact variance (lower p) (upper p) i x (p.up i x h)

theorem improved : Bounds (F U L) (F L U) :=
  ⟨preserved _ bounds.complete,variance bounds.up bounds.down,variance bounds.down bounds.up⟩

theorem coupled (s x) :
    (L s x ↔ F U L s x) ∧ (U s x ↔ F L U s x) :=
  ⟨⟨lower improved s x,bounds.down s x⟩,⟨bounds.up s x,upper improved s x⟩⟩

theorem stableU : stable U := by
  let C := fun i => Covered (U i)
  have k : incl U C := fun _ x h _ _ v => ⟨x,h,v⟩
  have b : stable C := by
    intro i x h a o v
    obtain ⟨_,p,m⟩ := h a o v
    exact p a o m
  have p : Bounds L C := by
    refine ⟨bounds.complete,fun s x h => bounds.down s x (variance k (same _) s x h),?_⟩
    intro i x h
    apply preserved L b i
    intro a o v
    obtain ⟨y,u,m⟩ := h a o v
    exact ⟨y,variance (same _) k i y (bounds.up i y u),m⟩
  intro i x h
  exact upper p i x (b i x (by
    intro a o v
    obtain ⟨y,u,m⟩ := h a o v
    exact ⟨y,k i y u,m⟩))

theorem inside : incl L U :=
  lower (show Bounds U L from ⟨stableU,upper improved,lower improved⟩)

end F17.SelectorReader
