import FrontierResearch.BooleanPairing.Unsafe.Active

namespace F17.BooleanPairing.Head
open Tm Unsafe.Example
open FiniteSpecialisation (a)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Under u the free term indices are b=1, j=2, g=3, f=4, h=5, m=6.
def old := lam (Q a) (app (var 3) (app (var 5) up))
def hole (k : Tm) :=
  app (app (inst (var 1) T) (lam T (app (inst (var 0) a) k))) (app (var 5) (var 0))
def encoder := shell (hole (old.liftAt 0))

theorem readerHead : Embeds 0 (F T) T encoder D := by
  refine ⟨Unsafe.Example.reader.source,ok,FiniteSpecialisation.Check.sound rfl,Unsafe.Example.reader.decode,?_⟩
  apply Conv.trans _ (fullE (var 0)).property
  exact (FiniteSpecialisation.Check.norm 32 (app D (app encoder (var 0)))).property

theorem pairingHead : Pair 0 T (pack T encoder) (proj T D 1) (proj T D 0) :=
  toPair readerHead

theorem openHead (b : Tm) :
    Conv (app (app D (pack T encoder)) b) (choose T b (var 1) (var 0)) :=
  select readerHead b

end F17.BooleanPairing.Head
