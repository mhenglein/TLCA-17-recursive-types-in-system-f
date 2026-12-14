import FrontierResearch.RuleTests.Seeds

/-! Iteration alone also omits whole families. It has no premise
that the allowed predicate is included in the actual carrier. -/
namespace F17.RuleTests.Iteration
open Pure.Model Diagonal
open Tags (Can ap bot cb cp initial closedAp extendAt)
open ArbitraryCarrier (iterator iterLaw entry iterStep call iterClosed runIter iterEquation)
open CarrierAmplification (menu free wide closedRequest)
open FiniteSpecialisation.Relative (T a)

def output (n r p) := entry bot (code n) Joins.identity (call n r (iterStep bot)) p
def outside (n : Ty) (r : Tm) (S : SetD) : Can where
  holds x := ∀ p, S p → x ≠ output n r p
  base _ _ := (ExactStep.present _ _ _ _).symm

variable {n f b : Ty} {W : Policy} {R : Table} {c r : Tm}

theorem extract (o : n.ok 0) (law : iterLaw n c r)
    (hr : holds W (iterator n f) initial (raw n r))
    {S : SetD} (u : W (other n) (outside n r S))
    {p} (h : Closed p) (sp : S p) (j : carrier W n (Image.put n c p)) :
    ∃ v, ∃ q : Can, Closed v ∧ S v ∧ W n q ∧
      holds W f (extendAt 0 q (extendAt 0 (outside n r S) initial)) v ∧
      ∀ z, Closed z → S z → ¬ q.holds (Image.put n c z) := by
  apply Classical.byContradiction
  intro no
  have k : (outside n r S).holds (ap (call n r (iterStep bot)) (Image.put n c p)) := by
    apply hr _ (differs n).1 _ u _ (iterClosed cb) _ _ (Image.putClosed _ _ _)
    · rw [weaken]; exact j
    intro i _ q d t ct ht x cx hx
    rw [runIter _ (show Closed (code i) from cp _) ct cx]
    intro v hv e
    obtain ⟨tagEq,_,recEq,argEq⟩ := ExactStep.fields e
    have same : i = n := (hit i n).mp (tagEq.symm ▸ (show code n (key n) from Ent.refl))
    have arg := (ExactStep.unpack argEq).2
    subst i t v
    apply no
    refine ⟨x,q,cx,hv,d,hx,?_⟩
    intro z cz sz qz
    exact ht _ (Image.putClosed _ _ _) qz z sz (iterEquation o law cz cb)
  exact k p sp (iterEquation o law h cb)

structure Programs (n : Ty) (c r : Tm) : Prop where
  ok : n.ok 0
  ctor : Has 0 [] c (.arr (T n) n)
  iteratorTyped : Has 0 [] r (iterator n (T a))
  law : iterLaw n c r

def avoid (g : D) (L : SetD) (v : D) := ∀ y, Closed y → v = ap g y → L y
def closedRules (R : Table) (g : D) (L : SetD) := allOf (step R (avoid g L) L) L

theorem necessary (p : Programs n c r) (o : b.ok 0) (m : encodes W b R)
    (u : menu W c r) (v : ∀ q, W (other n) q)
    {L} (t : closedRules R (states n c b) L) :
    allOf (accepts W n c b) L := by
  have hr := PredicateChoices.term n u v (fun _ w => w.2.2.2) p.iteratorTyped
  intro s h j
  apply Classical.byContradiction
  intro no
  let g := states n c b
  let S := fun x => ∃ z, Closed z ∧ ¬ L z ∧ x = payload b g z
  have sp : S (payload b g s) := ⟨_,h,no,rfl⟩
  unfold accepts at j
  rw [atState _ _ _ h] at j
  obtain ⟨x,q,_,⟨z,cz,nz,rfl⟩,_,d,miss⟩ := extract p.ok p.law hr (v _)
    (show Closed (payload b g s) from closedRequest _ _ _) sp j
  obtain ⟨N,E,k,children,values⟩ := (shape o m (free u) (closed n c b) cz a _).mp d
  have safe : allOf q.holds (avoid (states n c b) L) := by
    rintro _ _ qx y cy rfl
    apply Classical.byContradiction
    intro bad
    rw [atState _ _ _ cy] at qx
    exact miss _ (show Closed (payload b g y) from closedRequest _ _ _) ⟨_,cy,bad,rfl⟩ qx
  apply nz
  apply t _ cz
  exact ⟨N,E,k,fun y cy ny => safe _ (closedAp (closed n c b) y) (children _ cy ny) y cy rfl,
    fun y cy ey => safe _ cy (values _ cy ey)⟩

/-- External values known to be states cannot distinguish the laws. -/
def internal (R : Table) (g : D) :=
  ∀ s, Closed s → ∀ N E, R s N E → ∀ x, Closed x → E x → ∃ y, Closed y ∧ x = ap g y

theorem exact (p : Programs n c r) (o : b.ok 0) (m : encodes W b R)
    (u : menu W c r) (v : ∀ q, W (other n) q)
    (i : internal R (states n c b)) {s} (h : Closed s) :
    accepts W n c b s ↔ least R (carrier W n) s := by
  have hc := PredicateChoices.term n u v (fun _ w => w.2.2.1) p.ctor
  have g := closedUnder o m (free u) hc
  refine ⟨?_,fun k => k _ g⟩
  intro j
  apply necessary (L := least R (carrier W n)) p o m u v _ s h j
  rintro z cz ⟨N,E,k,a,d⟩
  apply introduce _ cz
  refine ⟨N,E,k,a,?_⟩
  intro x cx ex
  obtain ⟨y,cy,rfl⟩ := i z cz N E k _ cx ex
  exact d _ cx ex y cy rfl _ g

def pure (R : Table) := ∀ s N E, R s N E → ∀ x, Closed x → ¬ E x

theorem pureRules (p : Programs n c r) (w : wide c r b) (d : b ≠ other n)
    (e : pure R) {s} (h : Closed s) :
    accepts (policy b R) n c b s ↔ least R (carrier (policy b R) n) s :=
  exact p w.1 (codes _ _) (allows w _) (atOther d _)
    (fun _ _ _ _ u _ a k => False.elim (e _ _ _ u _ a k)) h

end F17.RuleTests.Iteration
