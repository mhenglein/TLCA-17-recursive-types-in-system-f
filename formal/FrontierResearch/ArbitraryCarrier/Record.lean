import FrontierResearch.ExactStep.Cut

/-! One answer predicate, independent of the programs, types and payload.
A proposal is data in the semantic step. No test for graph equality
appears in that step. -/
namespace F17.ArbitraryCarrier
open Pure.Model Diagonal
open Tags (Can ap absD bot cb cp closedAp closedAbs constFin eval)
open Tags.Boundary (finId)
open Halving (pack packFin packClosed)
open ExactStep (record unpack fields present)
open Joins (identity ci)

def proposal (n : Ty) (p w : D) := pack (code n) (pack p w)
def entry (s t j u x : D) := record t j u (pack s x)

/-- At the answer type reject an exact self-reference, with both
the type and the payload agreeing with the stored proposal. -/
def answer : Can where
  holds y := ∀ n p w u, y = entry (proposal n p w) (code n) identity u p → ap u w ≠ y
  base n _ _ _ e := False.elim (present n _ _ _ e.symm)

theorem proposalClosed (n) {p w} (hp : Closed p) (hw : Closed w) :
    Closed (proposal n p w) :=
  packClosed (cp _) (packClosed hp hw)

def body (s t j : D) := absD fun u => absD (entry s t j u)
def recStep (s : D) := absD fun t => absD (body s t)
def iterStep (s : D) := absD fun t => body s t identity

theorem finite (s) {t j u x : D → D} (a : Tags.Fin t) (b : Tags.Fin j)
    (c : Tags.Fin u) (d : Tags.Fin x) :
    Tags.Fin (fun y => entry s (t y) (j y) (u y) (x y)) :=
  ExactStep.finite a b c (packFin (constFin s) d)

theorem lastFin s t j u : Tags.Fin (entry s t j u) :=
  finite _ (constFin _) (constFin _) (constFin _) finId

theorem callFin s t j : Tags.Fin (fun u => absD (entry s t j u)) :=
  fun y a => finite s (constFin t) (constFin j) finId (constFin _) y (cod a)

theorem mapFin s t : Tags.Fin (body s t) :=
  fun y a => finite s (constFin t) finId (constFin _) (constFin _) y (cod (cod a))

theorem recFin s : Tags.Fin (fun t => absD (body s t)) :=
  fun y a => finite s finId (constFin _) (constFin _) (constFin _) y (cod (cod (cod a)))

theorem iterFin s : Tags.Fin (fun t => body s t identity) :=
  fun y a => finite s finId (constFin identity) (constFin _) (constFin _) y (cod (cod a))

theorem bodyClosed {s t j} (a : Closed s) (b : Closed t) (c : Closed j) :
    Closed (body s t j) :=
  closedAbs (callFin _ _ _) fun _ d => closedAbs (lastFin _ _ _ _) fun _ e =>
    packClosed (packClosed b c) (packClosed d (packClosed a e))

theorem recClosed {s} (a : Closed s) : Closed (recStep s) :=
  closedAbs (recFin _) fun _ b => closedAbs (mapFin _ _) fun _ c => bodyClosed a b c

theorem iterClosed {s} (a : Closed s) : Closed (iterStep s) :=
  closedAbs (iterFin _) fun _ b => bodyClosed a b ci

theorem runRec (s) {t j u x} (a : Closed t) (b : Closed j) (c : Closed u) (d : Closed x) :
    ap (ap (ap (ap (recStep s) t) j) u) x = entry s t j u x := by
  rw [recStep, eval (recFin _) a, eval (mapFin _ _) b, body, eval (callFin _ _ _) c,
    eval (lastFin _ _ _ _) d]

theorem runIter (s) {t u x} (a : Closed t) (c : Closed u) (d : Closed x) :
    ap (ap (ap (iterStep s) t) u) x = entry s t identity u x := by
  rw [iterStep, eval (iterFin _) a, body, eval (callFin _ _ _) c, eval (lastFin _ _ _ _) d]

theorem rejected {n p w i j u x} :
    ¬ answer.holds (entry (proposal n p w) (code i) j u x) ↔
      i = n ∧ j = identity ∧ x = p ∧
      ap u w = entry (proposal n p w) (code i) j u x := by
  constructor
  · intro bad
    have same : i = n ∧ j = identity ∧ x = p ∧ ap u w = entry (proposal n p w) (code i) j u x := by
      apply Classical.byContradiction
      intro ne
      apply bad
      intro k v z r eq loop
      obtain ⟨et,ej,eu,el⟩ := fields eq
      obtain ⟨es,ex⟩ := unpack el
      obtain ⟨ek,ep⟩ := unpack es
      obtain ⟨ev,ez⟩ := unpack ep
      have tag : i = n := (hit i n).mp (by rw [et,← ek]; exact Ent.refl)
      rw [← ev] at ex
      rw [← eu,← ez] at loop
      exact ne ⟨tag,ej,ex,loop⟩
    exact same
  · rintro ⟨rfl,rfl,rfl,e⟩ h
    exact h _ _ _ _ rfl e

end F17.ArbitraryCarrier
