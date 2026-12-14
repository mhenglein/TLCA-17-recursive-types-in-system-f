import FrontierResearch.LimitChoices.Relaxation
import FrontierResearch.LayerRecovery.Semantic

/-! A typed countertest. The standard Mendler iterator for H
can use a different hidden predicate for each outer label. -/
namespace F17.LimitChoices.Iteration
open Tm Pure.Model Diagonal
open Tags (Can initial ap absD closedAp closedAbs bot cb cp eval constFin finAp)
open Tags.Boundary (finId)
open PredicateChoices (F)
open FiniteSpecialisation.Relative (a b)
open FiniteSpecialisation.Check (sound norm)
open LayerRecovery (appLam appGen)
open ArbitraryCarrier (iterator iterLaw)

def alg := Ty.all (.arr (.arr a b) (.arr (F 0 a) b))
def M := Ty.all (.arr alg a)
def recFn := lam M (app (inst (var 0) a) (var 1))
def iter := gen (lam alg recFn)
def wrap := lam (F 0 M) (gen (lam alg (app (app (inst (var 0) M) recFn) (var 1))))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ok : M.ok 0 := FiniteSpecialisation.Check.ok rfl
theorem typed : Has 0 [] wrap (.arr (F 0 M) M) := sound rfl
theorem typedIter : Has 0 [] iter (iterator M (F 0 a)) := sound rfl

theorem law : iterLaw M wrap iter := by
  apply Conv.trans (norm 12 _).property
  apply Conv.symm
  apply (norm 12 _).property

def answer (i : Ty) (q : Can) (s : D) : Can where
  holds x := q.holds (ap (ap x (code i)) s)
  base := by rw [Tags.apBot,Tags.apBot]; exact q.base

def call (i s) := absD fun x => ap (ap x (code i)) s

theorem callFin (i s) : Tags.Fin (fun x => ap (ap x (code i)) s) :=
  finAp (finAp finId (constFin _)) (constFin _)
theorem callClosed (i s) : Closed (call i s) :=
  closedAbs (callFin _ _) fun _ h => closedAp (closedAp h _) _

theorem equationAt {x s} (cx : Closed x) {i} (oi : i.ok 0) (cs : Closed s) :
    ap (ap (ap (raw M wrap) x) (code i)) s =
    ap (ap (ap s (code M)) (call i s)) x := by
  rw [raw,wrap,appLam _ _ _ _ cx,appGen _ _ _ (show Closed (code i) from cp _),
    appLam _ _ _ _ cs,val,val,val]
  have h : legal (extend i (Diagonal.base M)) := by
    intro j; cases j with
    | zero => exact oi
    | succ j => exact legalBase M j
  rw [envEq,val,packed h,literal ok]
  rfl

def check (W : Policy) (i : Ty) (x : D) :=
  ∀ q, W i q → ∀ s, Closed s → holds W alg (Tags.extendAt 0 q initial) s →
    (answer i q s).holds x

theorem localize {W : Policy} (u : ∀ q, W M q)
    {i} (oi : i.ok 0) {L : Can} (h : ∀ x, Closed x → L.holds x → check W i x)
    {p} (g : Closed p) (t : input W 0 L p) :
    check W i (ap (raw M wrap) p) := by
  intro q v s cs hs
  unfold answer
  simp only
  rw [equationAt g oi cs]
  apply hs M ok L (u _) _ (callClosed _ _) _ _ g
  · have l := weaken W (F 0 a) 1 q (Tags.extendAt 0 L initial)
    rw [Stream.liftClosed (PredicateChoices.positive 0).1,Tags.next] at l
    rw [l]
    exact t
  intro x cx e
  rw [call,eval (callFin _ _) cx]
  exact h x cx e q v s cs hs

def skip (W : Policy) (t : Ty) : Can where
  holds x := ∀ i : Ty, i.ok 0 → i ≠ t → check W i x
  base := by
    intro i _ _ q _ s _ _
    exact (answer i q s).base

def outsider t := MenuDiagonal.atTag t (absD fun _ => code vv)

theorem strict {W : Policy} {t} (o : t.ok 0) (u : W t Tags.tiny) :
    PredicateChoices.subset (J W M) (skip W t) ∧
    ¬ PredicateChoices.subset (skip W t) (J W M) := by
  have g : Closed (outsider t) :=
    MenuDiagonal.tagGood _ (closedAbs (constFin _) fun _ _ => cp _)
  constructor
  · intro x _ h i v _
    exact h i v
  intro f
  have p : (skip W t).holds (outsider t) := by
    intro i _ e q _ s _ _
    change q.holds (ap (ap (outsider t) (code i)) s)
    rw [outsider,MenuDiagonal.atTag,PositiveRequests.atCode,if_neg e,Tags.apBot]
    exact q.base
  have a : ap (ap (outsider t) (code t)) bot = bot := f _ g p t o _ u _ cb (basic _ _ _)
  rw [outsider,MenuDiagonal.atTag,PositiveRequests.atCode,if_pos rfl,eval (constFin _) cb] at a
  exact (show bot (key vv) from a ▸ (show code vv (key vv) from Ent.refl))

theorem pair {W : Policy} (u : ∀ q, W M q)
    {p} (g : Closed p) (x : input W 0 (skip W vv) p) (y : input W 0 (skip W I) p) :
    (J W M).holds (ap (raw M wrap) p) := by
  intro i o
  by_cases e : i = vv
  · exact localize u o (L := skip W I) (fun _ _ h => h i o (by rw [e]; decide)) g y
  exact localize u o (L := skip W vv) (fun _ _ h => h i o e) g x

theorem noFull {W b r} (s : Setting W M b wrap r 0) (u : ∀ q, W M q)
    (v : W I Tags.tiny)
    (t : Has 0 [] r (Interaction.recursion M (F 0 a))) : ¬ Algebra.Law M wrap r := by
  intro f
  let L := fun i : Nat => if i = 0 then skip W vv else skip W I
  have h (i) : ¬ PredicateChoices.subset (L i) (J W M) := by
    unfold L
    split
    · exact (strict validVV (CarrierAmplification.free s.narrow _)).2
    exact (strict (by simp [Ty.ok,I]) v).2
  obtain ⟨p,g,q,_,_,_,_,bad⟩ := simultaneous s t f L h
  exact bad (pair u g (q 0) (q 1))

end F17.LimitChoices.Iteration
