import FrontierResearch.NegChoices.Matching

/-! The input to the negative control is polymorphic. An auxiliary
function can ask separately about every letter in its finite copy. -/
namespace F17.NegChoices.Boundary
open Pure.Model Arrays
open Tags (ap absD closedAbs closedAp finAp constFin eval cp bot cb apBot)
open Tags.Boundary (finId)
open Diagonal (code)
open Probes (spike)
open Fibre (hi)

theorem finiteList {X : D} {p : Ty → D → Prop} (v : ∀ i, FiniteAt X (p i))
    (l : List Ty) : FiniteAt X (fun y => ∀ i ∈ l, p i y) := by
  induction l with
  | nil => exact fun _ => ⟨[],by simp [Fits],by simp⟩
  | cons i l ih =>
    simp only [List.forall_mem_cons]
    exact both (v i) ih

def each (l : List Ty) (g : D) : D := fun _ => ∀ i ∈ l, ap g (spike i) .ground
def one (l : List Ty) (h : D) : D := fun _ => ∃ i ∈ l, ap (ap h (code i)) hi .ground

theorem eachFin (l) : Tags.Fin (each l) := fun g _ =>
  finiteList (p := fun i x => ap x (spike i) .ground)
    (fun i => finAp finId (constFin (spike i)) g .ground) l

theorem oneFin (l) : Tags.Fin (one l) := by
  rintro h _ ⟨i,v,y⟩
  obtain ⟨u,b,z⟩ := finAp (finAp finId (constFin (code i))) (constFin hi) h .ground y
  exact ⟨u,b,fun x a => ⟨i,v,z x a⟩⟩

def allLetters (k : Lists) : Row
  | (_,none) => bot
  | (m,some _) => absD (each (k m))

def anyLetter (k : Lists) (i : Letters) : Row
  | (_,none) => bot
  | (m,some j) => if j = i m then absD (one (k m)) else bot

theorem allGood (k) : good (allLetters k) := by
  rintro ⟨m,_|i⟩
  · exact cb
  · exact closedAbs (eachFin _) (fun _ _ _ _ _ h => h)

theorem anyGood (k i) : good (anyLetter k i) := by
  rintro ⟨m,_|j⟩
  · exact cb
  · simp only [anyLetter]; split
    · exact closedAbs (oneFin _) (fun _ _ _ _ _ h => h)
    exact cb

theorem atChosen (k i m) :
    act (allLetters k) (anyLetter k i) (m,some (i m)) .ground := by
  change ap (absD (each (k m))) _ .ground
  rw [eval (eachFin _) (anyGood k i _)]
  intro a v
  simp only [anyLetter,if_true]
  rw [eval (oneFin _) (show Closed (spike a) from cp _)]
  refine ⟨a,v,?_⟩
  rw [Probes.onTag,Fibre.hiAp (show Closed hi from cp _)]
  exact Ent.refl

def S := Ty.all (.arr (.var 0) (.var 1))
def G := Ty.arr S (.var 0)
def double := Ty.arr G (.var 0)
def env (q : Can) : Assignment := fun _ => q

/-- The total candidate is available at every allowed sequence. -/
theorem testS {W k} (a : Alphabet W k) {q n x} :
    holds W S (env q) n x ↔
    ∀ r, n ≤ r → ∀ t, over k t → ∀ z, good z →
      q.holds r (act (act x (markTag t)) z) := by
  constructor
  · intro h r e t v z c
    exact h r e t (a.valid _ v) _ (a.total _ v) r (stay _) z c trivial
  · intro h r e t _ u v m b z c _
    exact h m (move e b) t (a.only _ _ v) z c

end F17.NegChoices.Boundary
