import FrontierResearch.SimultaneousRetractions.Records

/-! A private menu indexed by all subsets of the natural numbers.
A different handler can be specified for each subset. -/
namespace F17.SimultaneousRetractions
open Pure.Model ContinuumRequests
open Tags (ap absD bot cb cp closedAbs closedAp eval constFin finAp)
open Tags.Boundary (finId)
open Diagonal (code vv)
open FiniteSpecialisation (a)
open ArbitraryCarrier (label legalLabel)

def active := label 2
def answer := label 3
def option (i : Colour) : Can :=
  ⟨fun x => x = diag bot ∨ x = trial answer i,Or.inl rfl⟩
def menu (h : Colour → Row) : Policy :=
  fun t q => (t = active → ∃ i, q = option i) ∧
    (t = answer → ∃ i, q = candidate i (h i))

theorem available (h) : free (menu h) :=
  ⟨fun _ => ⟨fun e => (nomatch e),fun e => (nomatch e)⟩,
    fun _ => ⟨fun e => (nomatch e),fun e => (nomatch e)⟩⟩

theorem allow (h i) : menu h active (option i) :=
  ⟨fun _ => ⟨_,rfl⟩,fun e => (nomatch e)⟩

theorem answerAllowed (h i) : menu h answer (candidate i (h i)) :=
  ⟨fun e => (nomatch e),fun _ => ⟨_,rfl⟩⟩

def point (h : Colour → Row) (i : Colour) :=
  extendAt 0 (candidate i (h i)) initial

theorem outsider {h : Colour → Row} {i} (u : good (h i))
    (t : holds (menu h) (K a) (point h i) (h i)) :
    ¬ holds (menu h) N initial (trial answer i) := by
  intro g
  have v := g answer (legalLabel 3) _ (answerAllowed h i) _ u t
  rw [trialAt _ _ _ u,if_pos rfl] at v
  exact (accepts.mp v).elim (fun k => k rfl) (fun k => k rfl)

/-- All of these trials have to be rejected in one and the same
policy. The encoder in this statement is arbitrary. -/
theorem challenge {h : Colour → Row} (u : ∀ i, good (h i))
    (t : ∀ i, holds (menu h) (K a) (point h i) (h i))
    {e d} (p : Embeds 0 (FiniteSpecialisation.Relative.T N) N e d) :
    ¬ holds (menu h) N initial (encode e (query active)) := by
  rw [active,exactChoice p (legalLabel 2) (available h)]
  rintro ⟨q,v,k⟩
  obtain ⟨i,rfl⟩ := v.1 rfl
  exact outsider (u i) (t i) (k _ (goodTrial _ _) (Or.inr rfl))

def test : D := absD fun _ => absD fun _ => absD fun r => absD fun _ => ap r bot
def chosen : Colour → Row := fun _ => diag test
def W := menu chosen
abbrev B (i : Colour) := candidate i (chosen i)

theorem testFin : Tags.Fin (fun r => absD fun _ => ap r bot) :=
  fun x a => finAp finId (constFin _) x (cod a)
theorem testGood (i) : good (chosen i) :=
  fun _ => closedAbs (constFin _) fun _ _ => closedAbs (constFin _) fun _ _ =>
    closedAbs testFin fun _ g => closedAbs (constFin _) fun _ _ => closedAp g _

theorem runTest (X : Ty) {t r p} (u : good t) (v : good r) (w : good p) :
    act (act (act (act (diag test) (diag (code X))) t) r) p = act r (diag bot) := by
  funext j
  simp only [act,diag,test]
  rw [eval (constFin _) (show Closed (code X) from cp _),eval (constFin _) (u j),
    eval testFin (v j),eval (constFin _) (w j)]

theorem passes (i) : holds W (K a) (point chosen i) (chosen i) := by
  intro X _ q _ t u _ r v a p w _
  rw [chosen,runTest X u v w]
  exact a _ goodBot q.base

end F17.SimultaneousRetractions
