import FrontierResearch.CombinedCalls.Calls

namespace F17.Layered.CombinedCalls
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp initial)
open Diagonal (Assign legal code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open F17.Layered.Rows

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Family
open Tm

def query (m) := pack (.var 2) m
def ask (m) := Tm.gen (Tm.lam a (app (var 4) (app (var 6) (query m))))
def view (m) := Tm.lam N (app (app (var 2) (ask m)) Live.direct)
def content (m) := app (app (var 0) keep) (Probes.field (view m))
def package (m) := pack a (app (var 2) (content m))
def ctor (m) := Probes.shell (view m)
def output (m) := input N (ctor m)

variable {m} (p : Expr m (.var 3))
include p

theorem queryType : Has 3 ΓZ (query m) (Q (.var 2)) :=
  .gen (.lam (FiniteSpecialisation.Check.ok rfl) (.lam (FiniteSpecialisation.Check.ok rfl)
    (.lam (FiniteSpecialisation.Check.ok rfl) p.typed)))

theorem supplied : Has 3 ΓZ (app (var 6) (query m)) (.var 2) :=
  .app (.var rfl) (queryType p)

theorem askType : Has 2 ΓN (ask m) (P a) :=
  .gen (.lam (FiniteSpecialisation.Check.ok rfl) (.app (.var rfl) (supplied p)))

theorem viewType : Has 2 ΓK (view m) (.arr N a) :=
  .lam (FiniteSpecialisation.Check.ok rfl) (.app (a := .arr (FiniteSpecialisation.Joint.K a) a)
    (.app (.var rfl) (askType p)) (FiniteSpecialisation.Check.sound rfl))

theorem fieldType : Has 2 ΓB (Probes.field (view m)) (.arr (FiniteSpecialisation.Joint.K a) a) :=
  .lam (FiniteSpecialisation.Check.ok rfl) (.app (a := P N)
    (.app (a := .arr N a) (FiniteSpecialisation.Check.sound rfl) (viewType p)) (.var rfl))

theorem contentType : Has 2 ΓB (content m) a :=
  .app (a := .arr (FiniteSpecialisation.Joint.K a) a)
    (FiniteSpecialisation.Check.sound rfl) (fieldType p)

theorem packageType : Has 1 ΓA (package m) (Q a) :=
  .gen (.lam (FiniteSpecialisation.Check.ok rfl) (.lam (FiniteSpecialisation.Check.ok rfl)
    (.lam (FiniteSpecialisation.Check.ok rfl) (.app (.var rfl) (contentType p)))))

theorem ctorType : Has 0 [] (ctor m) (.arr (P N) N) :=
  .lam (FiniteSpecialisation.Check.ok rfl) (.gen (.lam (FiniteSpecialisation.Check.ok rfl)
    (.app (.var rfl) (packageType p))))

end Family
end F17.Layered.CombinedCalls
