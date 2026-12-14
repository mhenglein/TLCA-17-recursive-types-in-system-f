import FrontierResearch.RuleTests.Induction

/-! The constructor is an embedding on closed graphs, including inputs
that fail the type test. Omission gives induction relative to the
passing graphs outside this image. -/
namespace F17.RuleTests.Image
open Pure.Model Diagonal
open Tags (Can extendAt initial ap absD closedAp closedAbs constFin finAp eval bot cb)
open Instances (sign)
open Interaction (recursion)

def put (n : Ty) (c : Tm) (p : D) := ap (raw n c) p
def read (n r) := absD fun x => snd (snd (ap (ExactStep.call n r) x))
def imageOf (n c) (x) := ∃ p, Closed p ∧ x = put n c p
def seed (W n c x) := carrier W n x ∧ ¬ imageOf n c x
def test (W f) (q : Can) := holds W f (extendAt 0 q initial)
def algebra (W f n c) (L : SetD) :=
  ∀ q : Can, allOf q.holds L → ∀ p, Closed p → test W f q p → L (put n c p)

variable {n f : Ty} {c r : Tm} {W : Policy}
theorem putClosed (n c p) : Closed (put n c p) := closedAp (closedRaw _ _) _

theorem readFin (n r) : Tags.Fin (fun x => snd (snd (ap (ExactStep.call n r) x))) :=
  sndFin (sndFin (finAp (constFin _) Tags.Boundary.finId))

theorem readClosed (n r) : Closed (read n r) :=
  closedAbs (readFin n r) fun _ _ => by
    unfold snd Square.obs ExactStep.call
    repeat' apply closedAp
    exact closedRaw _ _

theorem inverse (o : n.ok 0) (law : Algebra.Law n c r) {p} (h : Closed p) :
    ap (read n r) (put n c p) = p := by
  rw [read,eval (readFin _ _) (putClosed _ _ _),put,ExactStep.equation o law h,
    ExactStep.output,ExactStep.record,right,right]

theorem dropResult (u : f.ok 1) (W q a) :
    holds W f (extendAt 0 q (extendAt 0 a initial)) = test W f q := by
  have h := weaken W f 1 a (extendAt 0 q initial)
  rw [Stream.liftClosed u,Tags.next] at h
  exact h

theorem monotone {q d : Can} (e : allOf q.holds d.holds)
    (t : Ty) (σ j x) :
    (sign true j t → Closed x →
      holds W t (extendAt j q σ) x → holds W t (extendAt j d σ) x) ∧
    (sign false j t → holds W t (extendAt j d σ) x → holds W t (extendAt j q σ) x) := by
  induction t generalizing σ j x with
  | var i =>
    by_cases h : i = j
    · subst i
      simp only [sign,holds,extendAt,Nat.lt_irrefl,↓reduceIte]
      exact ⟨fun _ => e _,fun s => False.elim (by have := s trivial; contradiction)⟩
    · simp [sign,holds,extendAt,h]
  | arr a b ha hb =>
    constructor
    · intro p g y z h w
      exact (hb _ _ _).1 p.2 (closedAp g _) (y _ h ((ha _ _ _).2 p.1 w))
    · intro p y z h w
      exact (hb _ _ _).2 p.2 (y _ h ((ha _ _ _).1 p.1 h w))
  | all b ih =>
    constructor
    · intro p g y i o m l
      rw [← Tags.next]
      exact (ih _ _ _).1 p (closedAp g _) (by rw [Tags.next]; exact y i o m l)
    · intro p y i o m l
      rw [← Tags.next]
      exact (ih _ _ _).2 p (by rw [Tags.next]; exact y i o m l)

theorem build (pos : sign true 0 f)
    (hc : holds W (.arr (Ty.put 0 n f) n) initial (raw n c)) :
    algebra W f n c (carrier W n) := by
  intro q e p h v
  apply hc p h
  rw [substitute]
  exact (monotone (W := W) (q := q) (d := interp W n initial) e _ _ _ _).1 pos h v

structure TestAt (W : Policy) (n f : Ty) (c r : Tm) : Prop where
  ok : n.ok 0
  scope : f.ok 1
  law : Algebra.Law n c r
  recursor : holds W (recursion n f) initial (raw n r)
  free : ∀ q, W (other n) q

theorem TestAt.atMenu (o : n.ok 0) (u : f.ok 1) (law : Algebra.Law n c r)
    (hr : Has 0 [] r (recursion n f)) (m : CarrierAmplification.menu W c r)
    (v : ∀ q, W (other n) q) : TestAt W n f c r :=
  ⟨o,u,law,PredicateChoices.term _ m v (fun _ w => w.2.2.2) hr,v⟩

variable (a : TestAt W n f c r)
include a

theorem bottom : seed W n c bot := by
  refine ⟨basic _ _ _,?_⟩
  rintro ⟨p,h,e⟩
  have t : carrier W n (put n c p) := e ▸ (show carrier W n bot from basic _ _ _)
  obtain ⟨v,q,z⟩ := ExactStep.extract (S := fun _ => True) a.ok a.law a.recursor (a.free _)
    h trivial t
  exact z.omits a.ok a.law h trivial (show q.holds (put n c p) from e ▸ q.base)

theorem induction {L : SetD} (s : allOf (seed W n c) L) (k : algebra W f n c L) :
    allOf (carrier W n) L := by
  intro x h j
  apply Classical.byContradiction
  intro bad
  by_cases e : imageOf n c x
  · obtain ⟨p,cp,rfl⟩ := e
    obtain ⟨v,q,z⟩ := ExactStep.extract (S := fun p => ¬ L (put n c p))
      a.ok a.law a.recursor (a.free _) cp bad j
    apply z.chosen
    apply k q _ v z.clean
    · rw [← dropResult a.scope _ q (ExactStep.outside n r (fun p => ¬ L (put n c p)))]
      exact z.shape
    intro y cy u
    by_cases g : imageOf n c y
    · obtain ⟨t,d,rfl⟩ := g
      exact Classical.byContradiction fun no => z.omits a.ok a.law d no u
    exact s _ cy ⟨z.inside _ cy u,g⟩
  exact bad (s _ h ⟨j,e⟩)

theorem reflect (pos : sign true 0 f) {p} (h : Closed p) (j : carrier W n (put n c p)) :
    test W f (interp W n initial) p := by
  obtain ⟨v,q,z⟩ := ExactStep.extract (S := fun v => v = p) a.ok a.law a.recursor
    (a.free _) h rfl j
  have e := z.chosen
  subst v
  apply (monotone (W := W) (q := q) (d := interp W n initial) z.inside _ _ _ _).1 pos h
  change test W f q p
  rw [← dropResult a.scope _ q (ExactStep.outside n r (fun v => v = p))]
  exact z.shape

theorem leastCarrier (pos : sign true 0 f)
    (hc : holds W (.arr (Ty.put 0 n f) n) initial (raw n c)) {x} (h : Closed x) :
    carrier W n x ↔ ∀ L, allOf (seed W n c) L → algebra W f n c L → L x :=
  ⟨fun j _ s k => induction a s k _ h j,
   fun k => k _ (fun _ _ y => y.1) (build pos hc)⟩

theorem atInput (pos : sign true 0 f)
    (hc : holds W (.arr (Ty.put 0 n f) n) initial (raw n c)) {p} (h : Closed p) :
    carrier W n (put n c p) ↔ holds W (Ty.put 0 n f) initial p := by
  refine ⟨?_,fun v => hc _ h v⟩
  rw [substitute]
  exact reflect a pos h

/-- The least closure with the usual formulation using a single
candidate for the induction hypothesis. -/
theorem candidates (pos : sign true 0 f)
    (hc : holds W (.arr (Ty.put 0 n f) n) initial (raw n c)) {x} (h : Closed x) :
    carrier W n x ↔ ∀ L : Can, allOf (seed W n c) L.holds →
      (∀ p, Closed p → test W f L p → L.holds (put n c p)) → L.holds x := by
  constructor
  · intro j L s k
    apply induction a s _ _ h j
    intro q e p t u
    exact k p t ((monotone (W := W) (q := q) (d := L) e _ _ _ _).1 pos t u)
  intro u
  exact u (interp W n initial) (fun _ _ v => v.1) (build pos hc _ (fun _ _ v => v))

omit a in
theorem general (o : n.ok 0) (u : f.ok 1) (pos : sign true 0 f)
    (hc : Has 0 [] c (.arr (Ty.put 0 n f) n)) (hr : Has 0 [] r (recursion n f))
    (law : Algebra.Law n c r) (m : CarrierAmplification.menu W c r)
    (v : ∀ q, W (other n) q) :
    Closed (read n r) ∧
    (∀ p, Closed p → ap (read n r) (put n c p) = p) ∧
    (∀ p, Closed p → (carrier W n (put n c p) ↔ holds W (Ty.put 0 n f) initial p)) ∧
    seed W n c bot ∧
    ∀ x, Closed x → (carrier W n x ↔ ∀ L : Can, allOf (seed W n c) L.holds →
      (∀ p, Closed p → test W f L p → L.holds (put n c p)) → L.holds x) := by
  have t := TestAt.atMenu o u law hr m v
  have b := PredicateChoices.term _ m v (fun _ w => w.2.2.1) hc
  exact ⟨readClosed _ _,fun _ h => inverse o law h,
    fun _ h => atInput t pos b h,bottom t,fun _ h => candidates t pos b h⟩

end F17.RuleTests.Image
