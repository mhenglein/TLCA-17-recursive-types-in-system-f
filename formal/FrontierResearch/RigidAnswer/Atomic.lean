import FrontierResearch.RigidAnswer.Polarity

/-! Large, rigid labels cannot be fabricated by filling any of the
compound operands in the two programs. They can come from a variable. -/
namespace F17.RigidAnswer.Polarity
open Pure.Model Diagonal
open Tags (Can Assignment ap bot extendAt)
open Instances (sign)

structure Atom (b : Ty) : Prop where
  ok : b.ok 0
  root : ∃ t, b = Ty.all t
  rigid : bare b
  outer : blank ≠ b
  inner : I ≠ b

theorem existsAtom (k) : ∃ b, Atom b ∧ k < sizeOf b := by
  let n := k + sizeOf blank + sizeOf I + 1
  have l (j) : j ≤ sizeOf (Probes.line j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [Probes.line,Ty.arr.sizeOf_spec]
      omega
  let b := Ty.all (Probes.line n)
  have y : n < sizeOf b := by
    unfold b
    rw [Ty.all.sizeOf_spec]
    have := l n
    omega
  unfold n at y
  have f (t : Ty) (u : sizeOf t < sizeOf b) : t ≠ b := fun h => Nat.ne_of_lt u (congrArg sizeOf h)
  obtain ⟨o,e,h,_⟩ := Probes.shape n
  exact ⟨b,⟨o,⟨_,rfl⟩,⟨e,h⟩,f _ (by omega),f _ (by omega)⟩,by omega⟩

variable {b : Ty}

theorem noInner {a t} (m : t ∈ ProperSubtree.below a) (k : bare a) : ¬ t.ok 0 := by
  induction a with
  | var => cases m
  | arr a c u v =>
    simp only [ProperSubtree.below,List.mem_cons,List.mem_append] at m
    rcases m with rfl|rfl|e|e
    · exact k.1.1
    · exact k.2.1
    · exact u e k.1.2
    · exact v e k.2.2
  | all a ih =>
    rw [ProperSubtree.below,List.mem_cons] at m
    rcases m with rfl|e
    · exact k.1
    · exact ih e k.2

theorem apart (p : Atom b) {τ} (l : legal τ) {a d}
    (s : sizeOf (Ty.all a) < sizeOf b) : Ty.all (fill τ a (d+1)) ≠ b := by
  intro h
  have e : fill τ (.all a) d = b := h
  have ne : Ty.all a ≠ fill τ (.all a) d := by
    rw [e]; exact fun z => Nat.ne_of_lt s (congrArg sizeOf z)
  obtain ⟨i,u⟩ := ProperSubtree.replaced _ _ ne
  rw [e] at u
  rcases u with ⟨⟨j,z⟩,_⟩|m
  · contradiction
  exact noInner m p.rigid (l i)

theorem signOfClosed {t d} (o : Ty.ok d t) {i : Nat} (h : d ≤ i) (z) : sign z i t := by
  induction t generalizing d i z with
  | var j => exact fun e => False.elim (Nat.not_lt_of_ge h (e ▸ (show j < d from o)))
  | arr _ _ u v => exact ⟨u o.1 h _,v o.2 h _⟩
  | all t ih => exact ih o (Nat.succ_le_succ h) z

theorem signFill {τ} (l : legal τ) (t z) {j d : Nat} (e : j < d) :
    sign z j (fill τ t d) ↔ sign z j t := by
  induction t generalizing j d z with
  | var i =>
    rw [fill]
    split
    · rfl
    next g =>
      exact iff_of_true (signOfClosed (l _) (Nat.zero_le _) _)
        (fun w => False.elim (g (w.symm ▸ e)))
  | arr _ _ u v => exact and_congr (u _ e) (v _ e)
  | all t ih => exact ih _ (Nat.succ_lt_succ e)

theorem ignoredAt {τ : Assign} (p : Atom b) (l : legal τ) (a d σ x)
    (s : sizeOf a < sizeOf b) (h : ∀ i, menu b (τ i) (σ (i+d)))
    (k : ignores b (fill τ a d)) : holds (menu b) a σ x := by
  induction a generalizing d σ x with
  | var i =>
    rw [fill] at k
    split at k
    · exact False.elim k
    next e =>
      have y := (unfoldMenu _ _ _).mp (h (i-d)) (skip k true) x (ignored k _ _ _)
      rwa [Nat.sub_add_cancel (Nat.le_of_not_lt e)] at y
  | arr a c _ r =>
    rw [Ty.arr.sizeOf_spec] at s
    exact fun _ _ _ => r d σ _ (by omega) h k
  | all a ih =>
    have y := apart (d := d) p l s
    rw [Ty.all.sizeOf_spec] at s
    exact fun _ _ q _ => ih (d+1) (extendAt 0 q σ) _ (by omega) (fun j => h j) (k.resolve_left y)

theorem fits {τ : Assign} (p : Atom b) (l : legal τ)
    (a d σ x) (s : sizeOf a < sizeOf b) (h : ∀ i, menu b (τ i) (σ (i+d))) :
    (shape b true (fill τ a d) → read b (menu b) (fill τ a d) σ x → holds (menu b) a σ x) ∧
    (shape b false (fill τ a d) → holds (menu b) a σ x → read b (menu b) (fill τ a d) σ x) := by
  induction a generalizing d σ x with
  | var i =>
    by_cases e : i < d
    · simp [fill,e,read,holds]
    rw [fill,if_neg e,holds,fixed (l _) b _ σ total (by intro j u; omega)]
    have u := (unfoldMenu _ _ _).mp (h (i-d))
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt e)] at u
    exact ⟨fun z => u z x,fun z _ => upper z _ _ _ (fun _ => .inr rfl)⟩
  | arr a c u v =>
    by_cases k : ignores b (fill τ (.arr a c) d)
    · exact ⟨fun _ _ => ignoredAt p l _ _ _ _ s h k,fun _ _ => ignored k _ _ _⟩
    rw [Ty.arr.sizeOf_spec] at s
    constructor
    · intro z y t ct g
      have j := z.resolve_left k
      exact (v d σ _ (by omega) h).1 j.2 (y t ct ((u d σ _ (by omega) h).2 j.1 g))
    · intro z y t ct g
      have j := z.resolve_left k
      exact (v d σ _ (by omega) h).2 j.2 (y t ct ((u d σ _ (by omega) h).1 j.1 g))
  | all a ih =>
    by_cases k : ignores b (fill τ (.all a) d)
    · exact ⟨fun _ _ => ignoredAt p l _ _ _ _ s h k,fun _ _ => ignored k _ _ _⟩
    have y := apart (d := d) p l s
    rw [Ty.all.sizeOf_spec] at s
    rw [fill,shape,shape,read,if_neg y]
    constructor
    · exact fun z r i o q v => (ih (d+1) (extendAt 0 q σ) _ (by omega) (fun j => h j)).1
        (z.resolve_left k).2 (r i o q v)
    intro z r i o q v
    exact (ih (d+1) (extendAt 0 q σ) _ (by omega) (fun j => h j)).2 (z.resolve_left k).2 (r i o q v)

theorem allowed (p : Atom b) : permits (menu b) (fun a _ => sizeOf b ≤ sizeOf a) := by
  intro a t τ σ f l h u g
  apply g _ (filledClosed l _ _)
  apply (unfoldMenu _ _ _).mpr
  have z (x) := fits p l a 0 σ x (Nat.lt_of_not_ge u) h
  simp only [fixed (filledClosed l a 0) b _ σ total (by intro j e; omega)] at z
  exact fun s x => (z x).1 s

theorem thin (m : Tm) (s : sizeOf m < sizeOf b) (k Γ) :
    ¬ contains (fun a _ => sizeOf b ≤ sizeOf a) k Γ m := by
  induction m generalizing k Γ with
  | var => exact fun e => e
  | app f x u v =>
    rw [Tm.app.sizeOf_spec] at s
    exact fun y => y.elim (u (by omega) _ _) (v (by omega) _ _)
  | lam _ _ ih => rw [Tm.lam.sizeOf_spec] at s; exact ih (by omega) _ _
  | gen _ ih => rw [Tm.gen.sizeOf_spec] at s; exact ih (by omega) _ _
  | inst m a ih =>
    rw [Tm.inst.sizeOf_spec] at s
    rintro (h|⟨_,_,h⟩)
    · exact ih (by omega) _ _ h
    omega

def same (b : Ty) : Assign := fun _ => b
def value (b m) := val m (coded (same b)) Stream.Raw.empty

theorem atomTest (p : Atom b) (W σ x) : read b W b σ x = topCan.holds x := by
  obtain ⟨t,rfl⟩ := p.root
  simp [read,topCan]

theorem program {m k t} (p : Atom b) (s : sizeOf m < sizeOf b) (v : Has k [] m t) :
    holds (menu b) t total (value b m) := by
  have y := allTop b b
  exact typing (allowed p) v (thin m s k []) (fun _ => p.ok) (fun _ => y)
    Stream.Raw.valid (by intro i a e; simp at e)

def endsFree (d : Nat) : Ty → Prop
  | .var j => d ≤ j
  | .arr _ t => endsFree d t
  | .all t => endsFree (d+1) t

def testable (z : Bool) (d : Nat) : Ty → Prop
  | .var _ => True
  | .arr a c => endsFree d c ∨ testable (!z) d a ∧ testable z d c
  | .all a => endsFree (d+1) a ∨ (z = true ∨ sign false 0 a) ∧ testable z (d+1) a

theorem freeEnd (p : Atom b) {t d} (g : endsFree d t) : ignores b (fill (same b) t d) := by
  induction t generalizing d with
  | var i =>
    rw [fill,if_neg (Nat.not_lt_of_ge (show d ≤ i from g)),same]
    obtain ⟨a,rfl⟩ := p.root
    exact Or.inl rfl
  | arr _ _ _ v => exact v g
  | all _ ih => exact Or.inr (ih g)

theorem literal {t z d} (p : Atom b) (g : testable z d t) : shape b z (fill (same b) t d) := by
  induction t generalizing d z with
  | var i =>
    rw [fill]
    split
    · trivial
    obtain ⟨a,rfl⟩ := p.root
    exact .inl (.inl rfl)
  | arr _ _ u v =>
    rcases g with h|k
    · exact .inl (freeEnd p h)
    exact .inr ⟨u k.1,v k.2⟩
  | all a ih =>
    rcases g with h|k
    · exact .inl (.inr (freeEnd p h))
    exact .inr ⟨k.1.imp_right ((signFill (τ := same b) (fun _ => p.ok) a false
      (Nat.zero_lt_succ d)).mpr),ih k.2⟩

theorem positive {t z} (g : ProperSubtree.positive z t) (d) : testable z d t := by
  induction t generalizing d z with
  | var => trivial
  | arr _ _ u v => exact .inr ⟨u g.1 _,v g.2 _⟩
  | all _ ih => exact .inr ⟨.inl g.1,ih g.2 _⟩

theorem sameReadWith (W : Policy) (p : Atom b) (t d σ x) (s : sizeOf t < sizeOf b)
    (h : ∀ i, σ (i+d) = topCan) :
    read b W (fill (same b) t d) σ x ↔ holds W t σ x := by
  induction t generalizing d σ x with
  | var i =>
    rw [fill,holds]
    split
    · rfl
    next e =>
      have u := h (i-d)
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt e)] at u
      rw [u,same,atomTest p]
  | arr u v l r =>
    rw [Ty.arr.sizeOf_spec] at s
    rw [fill,read,holds]
    exact forall_congr' fun y => forall_congr' fun _ =>
      imp_congr (l d σ y (by omega) h) (r d σ _ (by omega) h)
  | all a ih =>
    have y := apart (τ := same b) (d := d) p (fun _ => p.ok) s
    rw [Ty.all.sizeOf_spec] at s
    rw [fill,read,holds,if_neg y]
    exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun q =>
      forall_congr' fun _ => ih (d+1) (extendAt 0 q σ) _ (by omega) (fun j => h j)

def label (b n : Ty) := fill (same b) n 0

theorem allChoices {n x} (p : Atom b) (s : sizeOf n < sizeOf b)
    (g : testable true 0 n) (u : holds (menu b) n total x)
    {q} (v : menu b (label b n) q) : q.holds x := by
  apply ((unfoldMenu _ _ _).mp v) (literal p g) x
  exact (sameReadWith _ p n 0 total _ s (fun _ => rfl)).mpr u

end F17.RigidAnswer.Polarity
