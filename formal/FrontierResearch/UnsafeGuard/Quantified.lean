/- Four-coordinate transfer with a fresh type variable for a finite
sequence of direct inputs. The same candidate governs the whole sequence. -/
namespace F17.UnsafeGuard.Quantified

abbrev Index := Bool × Bool
abbrev Vec (D : Type) := Index → D
abbrev Test (D : Type) := Vec D → Prop
abbrev Pair (D : Type) := D → D → Prop
abbrev Link := Index → Index → Prop

def full : Link := fun _ _ => True
def rows : Link := fun i j => i.1 = j.1
def cols : Link := fun i j => i.2 = j.2

variable {D T : Type}

def per (r : Pair D) :=
  (∀ x y, r x y → r y x) ∧ (∀ x y z, r x y → r y z → r x z)

def block (e : Link) (r : Pair D) (x : Vec D) :=
  ∀ i j, i ≠ j → e i j → r (x i) (x j)

def lifts (q : Test D) (r : Pair D) (i j : Index) :=
  ∀ x y, r x y → ∃ u, q u ∧ u i = x ∧ u j = y

theorem duplicate {e : Link} {r : Pair D} (s : per r) {i j : Index} (ne : i ≠ j) :
    lifts (block e r) r i j := by
  intro x y p
  have q := s.1 _ _ p
  refine ⟨fun k => if k = i then x else y, ?_, if_pos rfl, if_neg (Ne.symm ne)⟩
  intro k l _ _
  dsimp only
  split <;> split
  · exact s.2 _ _ _ p q
  · exact p
  · exact q
  · exact s.2 _ _ _ q p

variable (ap : D → D → D)

def act (f x : Vec D) : Vec D := fun i => ap (f i) (x i)

def inputs (q b : Test D) : Nat → Test D
  | 0 => b
  | n+1 => fun f => ∀ u, q u → inputs q b n (act ap f u)

def related (r s : Pair D) : Nat → Pair D
  | 0 => s
  | n+1 => fun f g => ∀ x y, r x y → related r s n (ap f x) (ap g y)

theorem relatedPer {r s : Pair D} (a : per r) (b : per s) (n) :
    per (related ap r s n) := by
  induction n with
  | zero => exact b
  | succ n ih =>
    constructor
    · intro f g h x y p
      exact ih.1 _ _ (h _ _ (a.1 _ _ p))
    · intro f g k h l x y p
      exact ih.2 _ _ _ (h x y p) (l y y (a.2 _ _ _ (a.1 _ _ p) p))

theorem extract {e : Link} {q b : Test D} {r s : Pair D}
    {i j : Index} (ne : i ≠ j) (edge : e i j) (a : lifts q r i j)
    (z : ∀ f, b f ↔ block e s f) (n) (f : Vec D)
    (h : inputs ap q b n f) : related ap r s n (f i) (f j) := by
  induction n generalizing f with
  | zero => exact (z f).mp h i j ne edge
  | succ n ih =>
    intro x y p
    obtain ⟨u,w,rfl,rfl⟩ := a x y p
    exact ih _ (h u w)

theorem assemble {e : Link} {q b : Test D} {r s : Pair D}
    (a : ∀ u, q u → block e r u) (z : ∀ f, b f ↔ block e s f)
    (n) (f : Vec D) (h : block e (related ap r s n) f) : inputs ap q b n f := by
  induction n generalizing f with
  | zero => exact (z f).mpr h
  | succ n ih =>
    intro u w
    apply ih
    intro i j ne edge
    exact h i j ne edge _ _ (a u w i j ne edge)

inductive Shape where
  | base
  | arr (a b : Shape)
  | family (arity : Nat) (body : Shape)

variable (C : D → Prop) (code : T → D) (W : T → Test D → Prop) (R : T → Pair D)

def eqOn : Pair D := fun x y => C x ∧ x = y

/-- One fixed allowed test must lift every related pair at these two
positions. It can be chosen before seeing any of the inputs. -/
structure Projects (W : T → Test D → Prop) (R : T → Pair D) : Prop where
  valid : ∀ t, per (R t)
  sound : ∀ t q, W t q → ∀ u, q u → block full (R t) u
  onto : ∀ t i j, i ≠ j → ∃ q, W t q ∧ lifts q (R t) i j

def interp (baseSet : Test D) : Shape → Test D
  | .base => baseSet
  | .arr a b => inputs ap (interp baseSet a) (interp baseSet b) 1
  | .family n b => fun f => ∀ t q, W t q →
      inputs ap q (interp baseSet b) n (fun i => ap (f i) (code t))

def agreement : Shape → Pair D
  | .base => eqOn C
  | .arr a b => related ap (agreement a) (agreement b) 1
  | .family n b => fun f g => ∀ t,
      related ap (R t) (agreement b) n (ap f (code t)) (ap g (code t))

theorem eqPer : per (eqOn C) := by
  constructor
  · rintro x y ⟨h,rfl⟩; exact ⟨h,rfl⟩
  · rintro x y z ⟨h,rfl⟩ ⟨_,rfl⟩; exact ⟨h,rfl⟩

theorem characterize (p : Projects W R) (e : Link) (s : Shape) :
    per (agreement ap C code R s) ∧
    ∀ f, interp ap code W (block e (eqOn C)) s f ↔ block e (agreement ap C code R s) f := by
  induction s with
  | base => exact ⟨eqPer C, fun _ => Iff.rfl⟩
  | arr a b ha hb =>
    refine ⟨relatedPer ap ha.1 hb.1 1, ?_⟩
    intro f
    constructor
    · intro h i j ne edge
      have lift : lifts (interp ap code W (block e (eqOn C)) a) (agreement ap C code R a) i j := by
        intro x y xy
        obtain ⟨u,l,m,n⟩ := duplicate (e := e) ha.1 ne x y xy
        exact ⟨u,(ha.2 u).mpr l,m,n⟩
      exact extract ap ne edge lift hb.2 1 f h
    · exact assemble ap (fun u w => (ha.2 u).mp w) hb.2 1 f
  | family n b hb =>
    constructor
    · constructor
      · intro x y h t
        exact (relatedPer ap (p.valid t) hb.1 n).1 _ _ (h t)
      · intro x y z h k t
        exact (relatedPer ap (p.valid t) hb.1 n).2 _ _ _ (h t) (k t)
    intro f
    constructor
    · intro h i j ne edge t
      obtain ⟨q,w,a⟩ := p.onto t i j ne
      exact extract ap ne edge a hb.2 n (fun k => ap (f k) (code t)) (h t q w)
    · intro h t q w
      exact assemble ap (r := R t) (fun u m i j ne _ => p.sound t q w u m i j ne trivial)
        hb.2 n (fun k => ap (f k) (code t)) (fun i j ne edge => h i j ne edge t)


/-- No test at an unrelated tag needs to be discarded. At the carrier
tag the total predicate still contains the guarded constructor value. -/
inductive Kind where
  | ordinary
  | fixed
  | spare

def projection : Kind → Pair D
  | .ordinary => fun _ _ => True
  | .fixed => eqOn C
  | .spare => fun x y => C x ∧ C y

def option (e : Link) : Test D :=
  fun u => (∀ i, C (u i)) ∧ (∀ i j, e i j → u i = u j)

def atTag (w : Test D → Prop) : Kind → Prop
  | .ordinary => w (fun _ => True)
  | .fixed => ∀ q, w q ↔ q = option C full
  | .spare => w (option C rows) ∧ w (option C cols) ∧
      ∀ q, w q → ∀ u, q u → ∀ i, C (u i)

theorem separated {e : Link} (coord : Index → Bool)
    (same : ∀ i j, e i j → coord i = coord j)
    {i j} (ne : coord i ≠ coord j) :
    lifts (option C e) (projection C .spare) i j := by
  intro x y h
  refine ⟨fun k => if coord k = coord i then x else y, ?_, if_pos rfl, if_neg (Ne.symm ne)⟩
  constructor
  · intro k
    dsimp only
    split
    · exact h.1
    · exact h.2
  · intro k l eq
    dsimp only
    rw [same k l eq]

variable (kind : T → Kind)

theorem projects (h : ∀ t, atTag C (W t) (kind t)) :
    Projects W (fun t => projection C (kind t)) := by
  constructor
  · intro t
    cases kind t with
    | ordinary => exact ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
    | fixed => exact eqPer C
    | spare => exact ⟨fun _ _ w => ⟨w.2,w.1⟩, fun _ _ _ a b => ⟨a.1,b.2⟩⟩
  · intro t q w u m i j _ _
    have k := h t
    cases z : kind t <;> rw [z] at k
    · trivial
    · rw [(k q).mp w] at m
      exact ⟨m.1 i,m.2 i j trivial⟩
    · exact ⟨k.2.2 q w u m i,k.2.2 q w u m j⟩
  · intro t i j ne
    have k := h t
    cases z : kind t <;> rw [z] at k
    · exact ⟨_,k,fun x y _ => ⟨fun a => if a = i then x else y,trivial,if_pos rfl,
        if_neg (Ne.symm ne)⟩⟩
    · refine ⟨_,(k _).mpr rfl,?_⟩
      rintro x y ⟨c,rfl⟩
      exact ⟨fun _ => x,⟨fun _ => c, fun _ _ _ => rfl⟩,rfl,rfl⟩
    · by_cases r : i.1 = j.1
      · have c : i.2 ≠ j.2 := fun eq => ne (Prod.ext r eq)
        exact ⟨_,k.2.1,separated C Prod.snd (fun _ _ w => w) c⟩
      · exact ⟨_,k.1,separated C Prod.fst (fun _ _ w => w) r⟩

theorem transfer {V : T → Test D → Prop}
    (large : ∀ t, atTag C (W t) (kind t)) (small : ∀ t, atTag C (V t) (kind t))
    {e d : Link} (sub : ∀ i j, d i j → e i j) (s : Shape) (f : Vec D)
    (ok : interp ap code W (block e (eqOn C)) s f) : interp ap code V (block d (eqOn C)) s f := by
  have a := (characterize ap C code W _ (projects C W kind large) e s).2 f
  have b := (characterize ap C code V _ (projects C V kind small) d s).2 f
  exact b.mpr fun i j ne edge => a.mp ok i j ne (sub _ _ edge)


/-- Common B choices need not be equivalence relations. -/
def cofinal (V W : T → Test D → Prop) :=
  ∀ t q, V t q → ∃ r, W t r ∧ ∀ u, q u → r u

theorem restrictInputs {q r b : Test D} (sub : ∀ u, q u → r u)
    (n) (f) (h : inputs ap r b n f) : inputs ap q b n f := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih => exact fun x hx => ih _ (h x (sub x hx))

theorem sameBase {V : T → Test D → Prop} (a : cofinal V W) (b : cofinal W V)
    (q : Test D) (s : Shape) :
    interp ap code W q s = interp ap code V q s := by
  induction s with
  | base => rfl
  | arr x y hx hy => rw [interp,interp,hx,hy]
  | family n z hz =>
    rw [interp,interp,hz]
    funext f
    apply propext
    constructor
    · intro h t u m
      obtain ⟨v,w,l⟩ := a t u m
      exact restrictInputs ap l n _ (h t v w)
    · intro h t u m
      obtain ⟨v,w,l⟩ := b t u m
      exact restrictInputs ap l n _ (h t v w)

theorem optionBlock (e : Link) (paired : ∀ i, ∃ j, i ≠ j ∧ e i j) :
    option C e = block e (eqOn C) := by
  funext u
  apply propext
  constructor
  · exact fun h i j _ link => ⟨h.1 i,h.2 i j link⟩
  · intro h
    constructor
    · intro i
      obtain ⟨j,ne,d⟩ := paired i
      exact (h i j ne d).1
    · intro i j link
      by_cases eq : i = j
      · rw [eq]
      · exact (h i j eq link).2

theorem missingBase {V : T → Test D → Prop}
    (large : ∀ t, atTag C (W t) (kind t)) (small : ∀ t, atTag C (V t) (kind t))
    (s : Shape) (f : Vec D) (ok : interp ap code W (option C full) s f) :
    interp ap code V (option C rows) s f ∧ interp ap code V (option C cols) s f := by
  have r : ∀ i, ∃ j, i ≠ j ∧ rows i j := by
    rintro ⟨a,b⟩
    exact ⟨(a,!b),by cases a <;> cases b <;> decide,rfl⟩
  have c : ∀ i, ∃ j, i ≠ j ∧ cols i j := by
    rintro ⟨a,b⟩
    exact ⟨(!a,b),by cases a <;> cases b <;> decide,rfl⟩
  have p : ∀ i, ∃ j, i ≠ j ∧ full i j := by
    intro i
    obtain ⟨j,n,_⟩ := r i
    exact ⟨j,n,trivial⟩
  rw [optionBlock C full p] at ok
  rw [optionBlock C rows r,optionBlock C cols c]
  constructor <;> exact transfer ap C code W kind large small (fun _ _ _ => trivial) s f ok

end F17.UnsafeGuard.Quantified
