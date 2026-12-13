import FrontierResearch.SelectorReader.Answer

/-! Variant of Diagonal.Test. The identity transmits both finite tests.
A map passing at a guarded candidate can transmit both only if that
candidate accepts the constructor value. -/
namespace F17.SelectorReader
open Pure.Model
open Tags (ap bot cp point absD closedAbs closedAp constFin eval)
open Tags.Boundary (finId)

variable {n : Ty}

def detect (j : D) (a : Tok) := ap j (point a) a
def fire (k : Keys n) (t j : D) :=
  t (key n) ∧ detect j (trap k.a n) ∧ detect j (trap k.b n)

def output (k : Keys n) (w t j u : D) : D :=
  fun a => fire k t j ∧ grow (ap u w) a

def ask (k : Keys n) (w t j) := absD (fun u => absD (fun _ => output k w t j u))
def probe (k : Keys n) (w) := absD (fun t => absD (ask k w t))

theorem finOut (k : Keys n) (w) {t j u : D → D} (a : Tags.Fin t) (b : Tags.Fin j)
    (c : Tags.Fin u) : Tags.Fin (fun x => output k w (t x) (j x) (u x)) := by
  have v (x z) : FiniteAt x (fun y => detect (j y) z) :=
    Tags.finAp b (constFin (point z)) x z
  exact fun x z => both (both (a x _) (both (v x _) (v x _)))
    (finGrow (Tags.finAp c (constFin w)) x z)

theorem outer (k : Keys n) (w) : Tags.Fin (fun t => absD (ask k w t)) :=
  fun x a => finOut k w finId (constFin (hull (dom a))) (constFin (hull (dom (cod a))))
    x (cod (cod (cod a)))

theorem middle (k : Keys n) (w t) : Tags.Fin (ask k w t) :=
  fun x a => finOut k w (constFin t) finId (constFin (hull (dom a))) x (cod (cod a))

theorem inner (k : Keys n) (w t j) : Tags.Fin (fun u => absD (fun _ => output k w t j u)) :=
  fun x a => finOut k w (constFin t) (constFin j) finId x (cod a)

theorem probeClosed (k : Keys n) (w) : Closed (probe k w) := by
  apply closedAbs (outer _ _)
  intro t _
  apply closedAbs (middle _ _ _)
  intro j _
  apply closedAbs (inner _ _ _ _)
  intro u h
  apply closedAbs (constFin _)
  intro p _
  have g : Closed (grow (ap u w)) :=
    growClosed (closedAp h w)
  exact fun _ _ e a => ⟨a.1,g e a.2⟩

theorem run (k : Keys n) (w) {t j u p} (a : Closed t) (b : Closed j) (c : Closed u) (d : Closed p) :
    ap (ap (ap (ap (probe k w) t) j) u) p = output k w t j u := by
  rw [probe,eval (outer _ _) a,eval (middle _ _ _) b,ask,eval (inner _ _ _ _) c,
    eval (constFin _) d]

theorem success {k : Keys n} {t j} (a : fire k t j) (w u) :
    output k w t j u = grow (ap u w) := by
  funext b; exact propext ⟨And.right,fun h => ⟨a,h⟩⟩

theorem silent {k : Keys n} {t j} (a : ¬ fire k t j) (w u) :
    output k w t j u = bot := by
  funext b; exact propext ⟨fun h => a h.1,fun h => False.elim h⟩

end F17.SelectorReader
