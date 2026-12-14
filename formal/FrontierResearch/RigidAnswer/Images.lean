import FrontierResearch.RigidAnswer.Coverage

/-! Two ways to eliminate a hidden type after receiving a function.
Every earlier variable may itself have a graph-dependent definition. -/
namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (Can Assignment bot cb extendAt ap cp)
open Halving (pack)
open Instances (sign)

theorem Formula.negative {P} (p : Formula P) : Formula (fun a x => ¬ P a x) :=
  p.imp (.atom fun {_ _} _ _ h => h)
theorem Formula.conj {P Q} (p : Formula P) (q : Formula Q) :
    Formula (fun a x => P a x ∧ Q a x) := by
  apply (p.imp q.negative).negative.equiv
  intro a x _
  constructor
  · intro h
    exact ⟨Classical.byContradiction fun n => h fun w => (n w).elim,
      Classical.byContradiction fun n => h fun _ => n⟩
  · exact fun w f => f w.1 w.2

theorem Formula.disj {P Q} (p : Formula P) (q : Formula Q) :
    Formula (fun a x => P a x ∨ Q a x) := by
  apply (p.negative.imp q).equiv
  intro a x _
  exact ⟨fun r => (Classical.em (P a x)).elim Or.inl (fun n => .inr (r n)),
    fun v n => v.resolve_left n⟩

theorem Formula.exist {P} (p : Formula P) :
    Formula (fun a x => ∃ y, Closed y ∧ P a (pack x y)) := by
  apply p.negative.all.negative.equiv
  intro a x _
  exact ⟨fun v => Classical.byContradiction fun h =>
    v fun y cy k => h ⟨y,cy,k⟩,fun ⟨y,cy,k⟩ v => v y cy k⟩

abbrev Context := Can → D → Assignment
def known (ρ : Context) := ∀ (i : Nat) (f g : D → D),
  Formula (fun a x => (ρ a (f x) i).holds (g x))
def elementary (t : Ty) := ∀ ρ, known ρ → ∀ (f : D → D),
  Formula (fun a x => holds full t (ρ a x) (f x))

theorem known.reindex {ρ} (r : known ρ) (k : D → D) :
    known (fun a z => ρ a (k z)) := fun i f g => r i (fun z => k (f z)) g

theorem known.extend {ρ} (r : known ρ) {b : Can → D → Can}
    (s : ∀ f g : D → D, Formula (fun a z => (b a (f z)).holds (g z))) :
    known (fun a x => extendAt 0 (b a x) (ρ a x)) := by
  intro i f g
  cases i with
  | zero => exact s f g
  | succ j => exact r j f g

theorem elementary.var (i) : elementary (.var i) :=
  fun _ r f => r i (fun x => x) f

theorem elementary.closed {t} (u : t.ok 0) : elementary t := by
  intro ρ _ f
  apply Formula.atom
  intro a b _ x
  dsimp only
  rw [fixed u full (ρ a x) (ρ b x)]
  exact id

theorem elementary.arr {u v} (p : elementary u) (q : elementary v) :
    elementary (.arr u v) := by
  intro ρ r f
  have l := p _ (r.reindex fst) snd
  have k := q _ (r.reindex fst) (fun z => ap (f (fst z)) (snd z))
  exact ((l.imp k).all).equiv fun a x _ => by simp only [getFst,getSnd]; rfl

theorem elementary.atAnswer {t} (p : elementary t) : Formula (fun a => test a t) := by
  have r : known (fun a _ => env a) := by
    intro i f g
    apply Formula.atom
    intro a b s x
    cases i with
    | zero => exact s (g x)
    | succ _ => exact id
  exact p _ r (fun x => x)

theorem excludes {t k e d} (p : elementary t) : ¬ Embeds k (body t) t e d :=
  fun a => notFirstOrder a p.atAnswer

def imageOf (u : Ty) (σ : Assignment) (f : D) : Can where
  holds z := z = bot ∨ ∃ y, Closed y ∧ holds full u σ y ∧ z = ap f y
  base := .inl rfl

def preimageOf (u : Ty) (σ : Assignment) (f : D) : Can where
  holds z := ¬ Closed z ∨ z = bot ∨ holds full u σ (ap f z)
  base := .inr (.inl rfl)

theorem imageKnown {ρ u} (r : known ρ) (p : elementary u) (m : D → D) :
    known (fun a x => extendAt 0 (imageOf u (ρ a x) (m x)) (ρ a x)) := by
  apply r.extend (b := fun a x => imageOf u (ρ a x) (m x))
  intro f g
  have b : Formula (fun _ x => g x = bot) := .atom fun {_ _} _ _ h => h
  have e : Formula (fun _ x => g (fst x) = ap (m (f (fst x))) (snd x)) :=
    .atom fun {_ _} _ _ h => h
  have k := p _ (r.reindex (fun z => f (fst z))) snd
  exact (b.disj (k.conj e).exist).equiv fun a x _ => by simp only [getFst,getSnd]; rfl

theorem preimageKnown {ρ u} (r : known ρ) (p : elementary u) (m : D → D) :
    known (fun a x => extendAt 0 (preimageOf u (ρ a x) (m x)) (ρ a x)) := by
  apply r.extend (b := fun a x => preimageOf u (ρ a x) (m x))
  intro f g
  have b : Formula (fun _ x => g x = bot) := .atom fun {_ _} _ _ h => h
  have c : Formula (fun _ x => ¬ Closed (g x)) := .atom fun {_ _} _ _ h => h
  exact c.disj (b.disj (p _ (r.reindex f) (fun x => ap (m (f x)) (g x))))

def into (u v : Ty) := Ty.all (.arr (.arr (u.liftAt 0) (.var 0)) v)
def fromX (u v : Ty) := Ty.all (.arr (.arr (.var 0) (u.liftAt 0)) v)

theorem intoTest {v} (s : sign true 0 v) (u σ x) :
    holds full (into u v) σ x ↔
    ∀ y, Closed y → label y → ∀ f, Closed f →
      holds full v (extendAt 0 (imageOf u σ f) σ) (ap (ap x y) f) := by
  constructor
  · rintro h _ _ ⟨i,hi,rfl⟩ f cf
    apply h i hi _ trivial f cf
    intro w cw p
    rw [weaken] at p
    exact .inr ⟨w,cw,p,rfl⟩
  · intro h i hi c _ f cf pass
    have subc : sub (imageOf u σ f) c := by
      rintro _ (rfl|⟨w,cw,p,rfl⟩)
      · exact c.base
      · exact pass w cw (by rwa [weaken])
    exact (vary subc v σ 0 _).1 s (h _ (cp _) ⟨i,hi,rfl⟩ f cf)

theorem fromTest {v} (s : sign false 0 v) (u σ x) :
    holds full (fromX u v) σ x ↔
    ∀ y, Closed y → label y → ∀ f, Closed f → holds full u σ (ap f bot) →
      holds full v (extendAt 0 (preimageOf u σ f) σ) (ap (ap x y) f) := by
  constructor
  · rintro h _ _ ⟨i,hi,rfl⟩ f cf b
    apply h i hi _ trivial f cf
    intro w cw p
    rw [weaken]
    rcases (show (preimageOf u σ f).holds w from p) with n|e|u
    · exact (n cw).elim
    · exact e.symm ▸ b
    exact u
  · intro h i hi c _ f cf pass
    have b := pass _ cb c.base
    rw [weaken] at b
    -- A candidate need not impose any condition on nonclosed graphs.
    have subc : sub c (preimageOf u σ f) := by
      intro w p
      by_cases cw : Closed w
      · exact .inr (.inr (by have r := pass _ cw p; rwa [weaken] at r))
      exact .inl cw
    have good := h _ (cp _) ⟨i,hi,rfl⟩ f cf b
    exact (vary subc v σ 0 _).2 s good

theorem elementary.into {u v} (p : elementary u) (q : elementary v) (s : sign true 0 v) :
    elementary (RigidAnswer.into u v) := by
  intro ρ r f
  have l : Formula (fun _ z => label (snd z)) := .atom fun {_ _} _ _ h => h
  have k := q _ (imageKnown (r.reindex (fun z => fst (fst z))) p snd)
    (fun z => ap (ap (f (fst (fst z))) (snd (fst z))) (snd z))
  apply (l.imp k.all).all.equiv
  intro a x _
  simp only [getFst,getSnd]
  exact (intoTest s u _ _).symm

theorem elementary.fromX {u v} (p : elementary u) (q : elementary v) (s : sign false 0 v) :
    elementary (RigidAnswer.fromX u v) := by
  intro ρ r f
  have l : Formula (fun _ z => label (snd z)) := .atom fun {_ _} _ _ h => h
  have b := p _ (r.reindex (fun z => fst (fst z))) (fun z => ap (snd z) bot)
  have k := q _ (preimageKnown (r.reindex (fun z => fst (fst z))) p snd)
    (fun z => ap (ap (f (fst (fst z))) (snd (fst z))) (snd z))
  apply (l.imp (b.imp k).all).all.equiv
  intro a x _
  simp only [getFst,getSnd]
  exact (fromTest s u _ _).symm

end F17.RigidAnswer
