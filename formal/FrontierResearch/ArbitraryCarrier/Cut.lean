import FrontierResearch.ArbitraryCarrier.Record

/-! A prescribed payload, with recursion and iteration compared at
the same answer predicate. The payload type is still arbitrary. -/
namespace F17.ArbitraryCarrier
open Pure.Model Diagonal ProperSubtree Tm
open Tags (Can initial ap cb cp bot closedAp extendAt)
open Joins (identity ci)

/-- The iterator has no map from X to the carrier. The payload
expression f is under Y, X with X at index zero. -/
def iterator (n f : Ty) : Ty :=
  .all (.arr (.all (.arr (.arr (.var 0) (.var 1)) (.arr f (.var 1))))
    (.arr (n.liftAt 0) (.var 0)))

def iterLaw (n : Ty) (c r : Tm) :=
  Conv (app (Algebra.foldAt r) (app (Algebra.under c) (var 0)))
    (app (app (inst (var 1) (n.liftAt 0)) (Algebra.foldAt r)) (var 0))

def carrier (W : Policy) (n : Ty) (x : D) := Closed x ∧ holds W n initial x
def member (q : Can) (x : D) := Closed x ∧ q.holds x
def inside (W : Policy) (n : Ty) (q : Can) := ∀ x, member q x → carrier W n x

structure Cut (W : Policy) (n f : Ty) (p w : D) (q : Can) : Prop where
  allowed : W n q
  shape : holds W f (extendAt 0 q (extendAt 0 answer initial)) p
  omits : ¬ q.holds w

def call (n r g) := ap (ap (raw n r) (code (other n))) g

-- Both open equations use the same weakening and semantic environments.
private theorem compute {n : Ty} {p g : D} (o : n.ok 0) (r : Tm) :
    let ξ := push (code (other n)) (coded (base n))
    let ρ := push p (push g Stream.Raw.empty)
    (∀ m, val (Algebra.under m) ξ ρ = raw n m) ∧
    val (Algebra.foldAt r) ξ ρ = call n r g ∧
    tag (n.liftAt 0) ξ = code n ∧
    val (.inst ident (n.liftAt 0)) ξ ρ = identity := by
  intro ξ ρ
  have lift (m) : val (Algebra.under m) ξ ρ = raw n m := by
    unfold Algebra.under raw ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have tn : tag (n.liftAt 0) ξ = code n := by
    rw [show ξ = insert 0 (code (other n)) (coded (base n)) from (insert_zero _ _).symm,
      tagUp,packed (legalBase _),literal o]
  refine ⟨lift,?_,tn,?_⟩
  · simp only [Algebra.foldAt,val,lift]; rfl
  · rw [val,tn]
    exact Tags.eval (Tags.constFin identity) (cp _)

variable {W : Policy} {n f : Ty} {c r : Tm} {p : D}

theorem recEquation (o : n.ok 0) (law : Algebra.Law n c r) (hp : Closed p) {s} (hs : Closed s) :
    let w := ap (raw n c) p
    let u := call n r (recStep s)
    ap u w = entry s (code n) identity u p := by
  have hg := recClosed hs
  have e := sound law ((valid (base n)).pushD (show Closed (code (other n)) from cp _))
    ((Stream.Raw.valid.pushD hg).pushD hp)
  obtain ⟨lift,fr,tn,idEq⟩ := compute (p := p) (g := recStep s) o r
  let ξ := push (code (other n)) (coded (base n))
  let ρ := push p (push (recStep s) Stream.Raw.empty)
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) p) =
    ap (ap (ap (ap (recStep s) (tag (n.liftAt 0) ξ)) (val (.inst ident (n.liftAt 0)) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) p at e
  rw [fr,lift,tn,idEq,runRec _ (show Closed (code n) from cp _) ci
    (show Closed (call n r (recStep s)) from closedAp (closedAp (closedRaw _ _) _) _) hp] at e
  exact e

theorem iterEquation (o : n.ok 0) (law : iterLaw n c r) (hp : Closed p) {s} (hs : Closed s) :
    let w := ap (raw n c) p
    let u := call n r (iterStep s)
    ap u w = entry s (code n) identity u p := by
  have hg := iterClosed hs
  have e := sound law ((valid (base n)).pushD (show Closed (code (other n)) from cp _))
    ((Stream.Raw.valid.pushD hg).pushD hp)
  obtain ⟨lift,fr,tn,_⟩ := compute (p := p) (g := iterStep s) o r
  let ξ := push (code (other n)) (coded (base n))
  let ρ := push p (push (iterStep s) Stream.Raw.empty)
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) p) =
    ap (ap (ap (iterStep s) (tag (n.liftAt 0) ξ)) (val (Algebra.foldAt r) ξ ρ)) p at e
  rw [fr,lift,tn,runIter _ (show Closed (code n) from cp _)
    (show Closed (call n r (iterStep s)) from closedAp (closedAp (closedRaw _ _) _) _) hp] at e
  exact e

theorem recCut (o : n.ok 0) (law : Algebra.Law n c r)
    (hr : holds W (Interaction.recursion n f) initial (raw n r))
    (permit : W (other n) answer) (hp : Closed p) (hw : carrier W n (ap (raw n c) p)) :
    ∃ q, Cut W n f p (ap (raw n c) p) q ∧ inside W n q := by
  let w := ap (raw n c) p
  let s := proposal n p w
  have hs : Closed s := proposalClosed _ hp hw.1
  apply Classical.byContradiction
  intro none
  have pass : answer.holds (ap (call n r (recStep s)) w) := by
    apply hr _ (differs n).1 _ permit _ (recClosed hs) _ _ hw.1
    · rw [weaken]; exact hw.2
    intro i _ q h j cj hj u cu hu x cx hx
    rw [runRec _ (show Closed (code i) from cp _) cj cu cx]
    apply Classical.byContradiction
    intro bad
    obtain ⟨rfl,rfl,rfl,loop⟩ := rejected.mp bad
    apply none
    refine ⟨q,⟨h,hx,fun a => bad (loop ▸ hu w hw.1 a : answer.holds _)⟩,?_⟩
    intro z hz
    have good := hj z hz.1 hz.2
    rw [weaken,weaken,Joins.identity,Tags.eval Tags.Boundary.finId hz.1] at good
    exact ⟨hz.1,good⟩
  have eq := recEquation o law hp hs
  exact pass n p w _ eq rfl

theorem iterCut (o : n.ok 0) (law : iterLaw n c r)
    (hr : holds W (iterator n f) initial (raw n r))
    (permit : W (other n) answer) (hp : Closed p) (hw : carrier W n (ap (raw n c) p)) :
    ∃ q, Cut W n f p (ap (raw n c) p) q := by
  let w := ap (raw n c) p
  let s := proposal n p w
  have hs : Closed s := proposalClosed _ hp hw.1
  apply Classical.byContradiction
  intro none
  have pass : answer.holds (ap (call n r (iterStep s)) w) := by
    apply hr _ (differs n).1 _ permit _ (iterClosed hs) _ _ hw.1
    · rw [weaken]; exact hw.2
    intro i _ q h u cu hu x cx hx
    rw [runIter _ (show Closed (code i) from cp _) cu cx]
    apply Classical.byContradiction
    intro bad
    obtain ⟨rfl,_,rfl,loop⟩ := rejected.mp bad
    exact none ⟨q,h,hx,fun a => bad (loop ▸ hu w hw.1 a : answer.holds _)⟩
  have eq := iterEquation o law hp hs
  exact pass n p w _ eq rfl

end F17.ArbitraryCarrier
