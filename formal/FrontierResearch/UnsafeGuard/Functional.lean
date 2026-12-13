/- Four-copy transfer for (∀Y.(Y→B)→B)→B. The arbitrary semantic
carrier D consists of closed values, with total application on D. -/
namespace F17.UnsafeGuard.Functional

abbrev I := Bool × Bool
abbrev Vec (D : Type) := I → D
abbrev Test (D : Type) := Vec D → Prop
abbrev Policy (T D : Type) := T → Test D → Prop
abbrev Link := I → I → Prop

def full : Link := fun _ _ => True
def rows : Link := fun i j => i.1 = j.1
def cols : Link := fun i j => i.2 = j.2

variable {T D : Type}

def diag (x : D) : Vec D := fun _ => x
def diagonal (a : D → Prop) : Test D := fun x => ∃ v, a v ∧ x = diag v

def option (C : D → Prop) (e : Link) : Test D :=
  fun x => (∀ i, C (x i)) ∧ ∀ i j, e i j → x i = x j

/-- At each tag use the same family of diagonal supports in both policies.
There can be several incomparable supports at the carrier. -/
structure Basis (W : Policy T D) (A : T → (D → Prop) → Prop) : Prop where
  allowed : ∀ t a, A t a → W t (diagonal a)
  below : ∀ t q, W t q → ∃ a, A t a ∧ ∀ x, diagonal a x → q x

variable (ap : D → D → D) (code : T → D)

def act (f x : Vec D) : Vec D := fun i => ap (f i) (x i)

def arr (q r : Test D) : Test D :=
  fun f => ∀ x, q x → r (act ap f x)

def family (W : Policy T D) (b : Test D) : Test D :=
  fun d => ∀ t q, W t q → ∀ h, arr ap q b h →
    b (act ap (act ap d (diag (code t))) h)

def input (W : Policy T D) (b : Test D) := arr ap (family ap code W b) b

variable {W V : Policy T D} {A : T → (D → Prop) → Prop}

theorem reduce (p : Basis W A) (b : Test D) (d : Vec D) :
    family ap code W b d ↔ ∀ t a, A t a → ∀ h, arr ap (diagonal a) b h →
      b (act ap (act ap d (diag (code t))) h) := by
  constructor
  · exact fun h t a z => h t _ (p.allowed t a z)
  · intro h t q w g m
    obtain ⟨a,z,l⟩ := p.below t q w
    exact h t a z g (fun x r => m x (l x r))

theorem sameBase (p : Basis W A) (q : Basis V A) (b : Test D) :
    input ap code W b = input ap code V b := by
  have k : family ap code W b = family ap code V b :=
    funext fun d => propext ((reduce ap code p b d).trans (reduce ap code q b d).symm)
  rw [input,input,k]

/-- Repeat two selected coordinates in arbitrary positions. -/
def pull (s : I → I) (x : Vec D) : Vec D := fun k => x (s k)

theorem pullMap {C : D → Prop} {a : D → Prop} {h : Vec D}
    (ok : arr ap (diagonal a) (option C full) h) (s : I → I) (e : Link) :
    arr ap (diagonal a) (option C e) (pull s h) := by
  rintro _ ⟨x,w,rfl⟩
  have k := ok (diag x) ⟨x,w,rfl⟩
  exact ⟨fun i => k.1 (s i),fun i j _ => k.2 (s i) (s j) trivial⟩

/-- Every within-block pair of a small family can be completed to a
large family at full equality. The completion retains the original values. -/
theorem complete (p : Basis W A) (q : Basis V A)
    {C : D → Prop} {e : Link} {d : Vec D}
    (ok : family ap code V (option C e) d)
    {i j} (ne : i ≠ j) (edge : e i j) :
    ∃ u, family ap code W (option C full) u ∧ u i = d i ∧ u j = d j := by
  let s := fun k => if k = i then i else j
  refine ⟨pull s d,?_,by simp [pull,s],by simp [pull,s,Ne.symm ne]⟩
  refine (reduce ap code p (option C full) (pull s d)).mpr ?_
  intro t a w h good
  let z := act ap d (diag (code t))
  have run (m : I → I) := (reduce ap code q _ _).mp ok t a w
    (pull m h) (pullMap ap good m e)
  have equal (x y : I) : ap (z i) (h x) = ap (z j) (h y) := by
    have k := (run (fun l => if l = i then x else y)).2 i j edge
    simpa [act,pull,z,ne,Ne.symm ne] using k
  have value (k : I) : C (ap (z (s k)) (h k)) :=
    (run (fun _ => k)).1 (s k)
  have common (k : I) : ap (z (s k)) (h k) = ap (z j) (h j) := by
    dsimp [s]
    split
    · exact equal k j
    · exact (equal i k).symm.trans (equal i j)
  exact ⟨value,fun k l _ => (common k).trans (common l).symm⟩

theorem transfer (p : Basis W A) (q : Basis V A) {C : D → Prop}
    {e : Link} (cover : ∀ i, ∃ j, i ≠ j ∧ e i j) {f : Vec D}
    (ok : input ap code W (option C full) f) :
    input ap code V (option C e) f := by
  intro d good
  constructor
  · intro i
    obtain ⟨j,ne,edge⟩ := cover i
    obtain ⟨u,h,a,_⟩ := complete ap code p q good ne edge
    have k := (ok u h).1 i
    simpa only [act,a] using k
  · intro i j edge
    by_cases ne : i = j
    · rw [ne]
    obtain ⟨u,h,a,b⟩ := complete ap code p q good ne edge
    have k := (ok u h).2 i j trivial
    simpa only [act,a,b] using k

theorem missingBase (p : Basis W A) (q : Basis V A) {C : D → Prop} {f : Vec D}
    (ok : input ap code W (option C full) f) :
    input ap code V (option C rows) f ∧ input ap code V (option C cols) f := by
  constructor
  · apply transfer ap code p q _ ok
    rintro ⟨a,b⟩
    exact ⟨(a,!b),by cases a <;> cases b <;> decide,rfl⟩
  · apply transfer ap code p q _ ok
    rintro ⟨a,b⟩
    exact ⟨(!a,b),by cases a <;> cases b <;> decide,rfl⟩

/-- Both spare-tag policies and all free tags satisfy the first clause.
The other two describe the fixed output tag and the guard at N. -/
inductive Kind where
  | ordinary
  | fixed
  | carrier

variable (bot : D) (C guard : D → Prop)

def supports : Kind → (D → Prop) → Prop
  | .ordinary => fun a => a = (fun x => x = bot)
  | .fixed => fun a => a = C
  | .carrier => fun a => ∃ v, guard v ∧ a = (fun x => x = bot ∨ x = v)

def policyAt (w : Test D → Prop) : Kind → Prop
  | .ordinary => w (diagonal (fun x => x = bot)) ∧ ∀ q, w q → q (diag bot)
  | .fixed => ∀ q, w q ↔ q = diagonal C
  | .carrier => ∀ q, w q ↔ q (diag bot) ∧ ∃ v, guard v ∧ q (diag v)

theorem basisFor (kind : T → Kind)
    (conditions : ∀ t, policyAt bot C guard (W t) (kind t)) :
    Basis W (fun t => supports bot C guard (kind t)) := by
  constructor
  · intro t a w
    have p := conditions t
    cases e : kind t <;> rw [e] at p w
    · rw [show a = _ from w]
      exact p.1
    · exact (p _).mpr (congrArg diagonal w)
    · obtain ⟨v,h,rfl⟩ := w
      exact (p _).mpr ⟨⟨bot,Or.inl rfl,rfl⟩,v,h,v,Or.inr rfl,rfl⟩
  · intro t q w
    have p := conditions t
    cases e : kind t <;> rw [e] at p
    · refine ⟨fun x => x = bot,rfl,?_⟩
      rintro _ ⟨_,rfl,rfl⟩
      exact p.2 q w
    · exact ⟨C,rfl,fun _ h => (p q).mp w ▸ h⟩
    · obtain ⟨b,v,g,a⟩ := (p q).mp w
      refine ⟨fun x => x = bot ∨ x = v,⟨v,g,rfl⟩,?_⟩
      rintro _ ⟨x,h,rfl⟩
      rcases h with rfl|rfl
      · exact b
      · exact a

end F17.UnsafeGuard.Functional
