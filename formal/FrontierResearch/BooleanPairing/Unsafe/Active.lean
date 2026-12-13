import FrontierResearch.BooleanPairing.Unsafe.Bound

namespace F17.BooleanPairing.Unsafe.Example
open Tm Diagonal
open FiniteSpecialisation (a)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- q, b, j, g, f, h, m
def modified :=
  lam (Q a) (app (app (inst (var 2) T)
    (lam T ((app (var 3) (app (var 5) up)).liftAt 0))) (app (var 6) (var 1)))
def active := shell (app (inst (app (var 5) (var 0)) a) modified)

theorem activeReader : Embeds 0 (F T) T active D := by
  refine ⟨reader.source,ok,FiniteSpecialisation.Check.sound rfl,reader.decode,?_⟩
  apply Conv.trans _ (fullE (var 0)).property
  exact (FiniteSpecialisation.Check.norm 32 (app D (app active (var 0)))).property

theorem activeSite : atSite T false active := by
  refine Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ?_)))))
  refine ⟨Ty.arr (.arr a (.var 1)) (.arr a (.var 1)),.var rfl,
    ⟨by simp [T],base T,legalBase T,literal ok _⟩,by simp,?_⟩
  simp [safe,Instances.sign,a]

theorem activePair : Pair 0 T (pack T active) (proj T D 1) (proj T D 0) :=
  toPair activeReader

theorem noActive {r} (hr : Has 0 [] r (.all (body T))) : ¬ law T active r :=
  noSpine (.term (.typeArg (.term .here (var 0)) a) modified) activeReader.code hr

end F17.BooleanPairing.Unsafe.Example
