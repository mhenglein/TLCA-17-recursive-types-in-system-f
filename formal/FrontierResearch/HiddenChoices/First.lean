import FrontierResearch.HiddenChoices.Reader

/-! One first map is admissible precisely on the hidden relation
among the permitted choices, independent of the closed carrier. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code vv validVV)
open Tags (ap apBot bot cb eval)
open Positions (big bigAp)
open Joins (identity ci)
open Classical

def tiny : Can := ⟨fun x => x = diag bot,rfl⟩
def nothing : Assignment := fun _ => tiny

variable {W : Policy} {x j : Row} {n : Ty}

theorem impossible (a : free W) (g : x guard = big) : ¬ holds W n nothing x := by
  induction n generalizing x with
  | var i =>
    intro h
    have e : x = diag bot := h
    exact show bot .ground from (show big = bot from g.symm.trans (congrFun e guard)) ▸ (show big .ground from trivial)
  | arr b _ _ ih =>
    intro h
    exact ih (x:=act x (diag bot)) (by simp only [act,g,bigAp]) (h _ goodBot (basic _ _ _))
  | all _ ih =>
    intro h
    have k := h vv validVV tiny (a.1 _)
    have e : extendAt 0 tiny nothing = nothing := by
      funext i; cases i <;> rfl
    rw [e] at k
    exact ih (by simp only [act,g,bigAp]) k

theorem forbidden (a : free W) (o : n.ok 0) (g : x guard = big) :
    ¬ holds W n initial x := by
  rw [fixed o W initial nothing]
  exact impossible a g

def maps (W : Policy) (n : Ty) (q : Can) (j : Row) :=
  ∀ x, good x → q.holds x → holds W n initial (act j x)

def gate : Row
  | .flag i => if i = nil then identity else bot
  | _ => bot

theorem gateGood : good gate := by
  intro i; cases i <;> simp only [gate] <;> try split
  all_goals first | exact cb | exact ci

theorem gateGuard : gate guard = identity := by simp [gate,guard]

theorem gateHidden (W n) : maps W n hidden gate := by
  intro x c h
  have g : x guard = bot := by rcases h with rfl|⟨i,rfl⟩; exact rfl; exact edgeGuard _
  have e : act gate x = diag bot := by
    funext j
    cases j with
    | main | bit => exact apBot _
    | flag i =>
      by_cases v : i = nil
      · subst i
        change ap (gate guard) (x guard) = bot
        rw [gateGuard,g]; exact eval Tags.Boundary.finId cb
      simp [act,gate,v,apBot,diag]
  rw [e]; exact basic _ _ _

def detects (j : Row) := act j extra guard .ground

theorem fires : detects gate := by
  change ap (gate guard) (extra guard) .ground
  rw [gateGuard,extraGuard,identity,eval Tags.Boundary.finId Positions.bigClosed]
  trivial

theorem unique {q} (o : n.ok 0) (a : free W) (v : atHidden q)
    (c : good j) (u : maps W n q j) (b : detects j) : q = hidden := by
  apply canTest v
  intro k
  have g : act j extra guard = big := by
    have z : Closed (act j extra guard) := Tags.closedAp (c _) _
    exact funext fun t => propext ⟨fun _ => trivial,fun _ => z (Square.greatest t) b⟩
  exact forbidden a o g (u _ extraGood k)

theorem separation (o : n.ok 0) (a : free W) (f : finite W) :
    good gate ∧ maps W n hidden gate ∧
    (∀ p, good p → reads W hidden p → ∃ q, competitor q ∧ reads W q p) ∧
    ∀ q, competitor q → ¬ maps W n q gate := by
  refine ⟨gateGood,gateHidden _ _,fun _ c u => alternate f c u,?_⟩
  intro q v h
  have e := unique o a (Or.inr (Or.inl v)) gateGood h fires
  obtain ⟨b,_,_,rfl⟩ := v
  have u : hidden.holds extra := e ▸ (show (add b).holds extra from Or.inr rfl)
  rcases u with v|⟨i,v⟩
  · exact show bot .ground from (show big = bot from extraGuard.symm.trans (congrFun v guard)) ▸
      (show big .ground from trivial)
  exact show bot .ground from
    (extraGuard.symm.trans ((congrFun v guard).trans (edgeGuard i))) ▸ (show big .ground from trivial)

end F17.HiddenChoices
