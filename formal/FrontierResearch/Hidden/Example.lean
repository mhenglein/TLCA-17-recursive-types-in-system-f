import FrontierResearch.Hidden.Bound

namespace F17.Hidden
open Tm F17.Stream

/-- A binding occurrence under the result quantifier of G shifts by one. -/
def g := Scott.G (.var 0)
def right := gen Tower.Option.right
def defaultG := app (wrap g) (Scott.inZero (M g))
def unright := Scott.project (M g) defaultG

theorem gOk : g.ok 1 := Scott.goodG (Nat.zero_lt_succ _)

theorem rightHas : Has 0 [] right (sectionTy g) :=
  .gen (.lam (Nat.zero_lt_succ _) (.gen (.lam (Nat.zero_lt_succ _)
    (.lam ⟨Nat.lt_succ_self _,Nat.zero_lt_succ _⟩ (.app (a := .var 1)
      (.var rfl) (.var rfl))))))

theorem defaultHas : Has 0 [] defaultG (M g) :=
  .app (wrapHas gOk) (Scott.zeroTyped (good gOk))

theorem rightSplit : Embeds 0 (M g) (arg g) (inst right (M g)) unright := by
  have h := Scott.reverse (good gOk) defaultHas
  have r : Conv (inst right (M g)) (Scott.inSucc (M g)) := by
    apply Conv.trans (Conv.betaTy _ _)
    simp [Tower.Option.right,Tm.putTy,Ty.put,liftClosed (good gOk),Scott.inSucc]
    exact .refl
  exact ⟨h.source,h.target,.inst rightHas (good gOk),h.decode,
    (Conv.app .refl (.app r .refl)).trans h.left⟩

theorem scott (d) : ¬ Embeds 0 (Scott.G (M g)) (M g) (wrap g) d :=
  noDecoder rightHas rightSplit

theorem noScottRec (r) : ¬ Scott.Rule (M g) (wrap g) r :=
  fun h => scott _ (Scott.embedding h)

def polyK := gen (K (.var 0))
def word := P (.var 0)
theorem polyKHas : Has 0 [] polyK (sectionTy word) :=
  .gen (Ktyped (Nat.zero_lt_succ _))

theorem noP (d) : ¬ Embeds 0 (P (M word)) (M word) (wrap word) d := by
  apply noDecoder polyKHas (r := E (M word))
  have q := good (f := word) (Pok (Nat.zero_lt_succ _))
  have h := reverseEmbedding q
  have b : Conv (inst polyK (M word)) (K (M word)) := Conv.betaTy _ _
  exact ⟨q,h.target,.inst polyKHas q,h.decode,
    (Conv.app .refl (.app b .refl)).trans h.left⟩

theorem idExample :
    (∀ d, ¬ Embeds 0 (M (.var 0)) (M (.var 0)) (wrap (.var 0)) d) ∧
    Embeds 0 (M (.var 0)) (M (.var 0)) (Tower.unitFn (M (.var 0)))
      (Tower.unitFn (M (.var 0))) := by
  have a := good (f := .var 0) (Nat.zero_lt_succ _)
  have p := Tower.idHas a
  have i : Has 0 [] ident (sectionTy (.var 0)) := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
  constructor
  · intro d
    apply noDecoder i (r := Tower.unitFn (M (.var 0)))
    refine ⟨a,a,.inst i a,p,?_⟩
    apply Conv.trans (Conv.beta _ _ _)
    apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
    exact Conv.beta _ _ _
  · exact ⟨a,a,p,p,(Conv.beta _ _ _).trans (Conv.beta _ _ _)⟩

end F17.Hidden
