import FrontierResearch.Layered.Environment

/-! Replace just the reply. All other types and application sites stay fixed. -/
namespace F17.Layered.Request
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open Tm

def query (m) := pack (.var 2) (app (var 2) (app (inst (var 4) a) m))
def ask (m) := Tm.gen (Tm.lam a (app (var 4) (app (var 6) (query m))))
def view (m) := Tm.lam N (app (app (var 2) (ask m)) Live.direct)
def content (m) := app (app (var 0) keep) (Probes.field (view m))
def package (m) := pack a (app (var 2) (content m))
def ctor (m) := Probes.shell (view m)
def output (m) := input N (ctor m)
def policy (m) := withOutput (output m)

structure Test (m : Tm) where
  sample : Sample := reader
  typed : Has 4 ΓD m (H a)
  target : Ty → Ty
  fresh : ∀ d, d ≠ large (target d)
  different : ∀ {d dB dZ ζ s}, Good (extendAt 0 (name (large (target d)))
      (extendAt 0 (name dZ) (extendAt 0 (name dB) (extendAt 0 (name d) seed)))) ΓD ζ s →
    ζ 0 = codes.get 1 → Tags.val m ζ s ≠ sample.value

/-- The typing of the surrounding program is independent of when
the target is selected. -/
structure Shape (m : Tm) where
  sample : Sample
  typed : Has 4 ΓD m (H a)

namespace Shape
variable {m} (u : Shape m)
include u

def world := u.sample.withOutput (output m)

theorem callType : Has 4 ΓD (app (inst (var 4) a) m) a :=
  .app (a := H a) (FiniteSpecialisation.Check.sound rfl) u.typed

theorem queryType : Has 3 ΓZ (query m) (Q (.var 2)) :=
  .gen (.lam (FiniteSpecialisation.Check.ok rfl) (.lam (FiniteSpecialisation.Check.ok rfl)
    (.lam (FiniteSpecialisation.Check.ok rfl) (.app (.var rfl) u.callType))))

theorem supplied : Has 3 ΓZ (app (var 6) (query m)) (.var 2) :=
  .app (.var rfl) u.queryType

theorem askType : Has 2 ΓN (ask m) (P a) :=
  .gen (.lam (FiniteSpecialisation.Check.ok rfl) (.app (.var rfl) u.supplied))

theorem viewType : Has 2 ΓK (view m) (.arr N a) :=
  .lam (FiniteSpecialisation.Check.ok rfl) (.app (a := .arr (FiniteSpecialisation.Joint.K a) a)
    (.app (.var rfl) u.askType) (FiniteSpecialisation.Check.sound rfl))

theorem fieldType : Has 2 ΓB (Probes.field (view m)) (.arr (FiniteSpecialisation.Joint.K a) a) :=
  .lam (FiniteSpecialisation.Check.ok rfl) (.app (a := P N)
    (.app (a := .arr N a) (FiniteSpecialisation.Check.sound rfl) u.viewType) (.var rfl))

theorem contentType : Has 2 ΓB (content m) a :=
  .app (a := .arr (FiniteSpecialisation.Joint.K a) a)
    (FiniteSpecialisation.Check.sound rfl) u.fieldType

theorem packageType : Has 1 ΓA (package m) (Q a) :=
  .gen (.lam (FiniteSpecialisation.Check.ok rfl) (.lam (FiniteSpecialisation.Check.ok rfl)
    (.lam (FiniteSpecialisation.Check.ok rfl) (.app (.var rfl) u.contentType))))

theorem ctorType : Has 0 [] (ctor m) (.arr (P N) N) :=
  .lam (FiniteSpecialisation.Check.ok rfl) (.gen (.lam (FiniteSpecialisation.Check.ok rfl)
    (.app (.var rfl) u.packageType)))

end Shape

namespace Test
variable {m} (u : Test m)
include u

def shape : Shape m := ⟨u.sample,u.typed⟩
def world := u.sample.withOutput (output m)

theorem callType : Has 4 ΓD (app (inst (var 4) a) m) a := u.shape.callType

theorem queryType : Has 3 ΓZ (query m) (Q (.var 2)) := u.shape.queryType

theorem supplied : Has 3 ΓZ (app (var 6) (query m)) (.var 2) := u.shape.supplied

theorem askType : Has 2 ΓN (ask m) (P a) := u.shape.askType

theorem viewType : Has 2 ΓK (view m) (.arr N a) := u.shape.viewType

theorem fieldType : Has 2 ΓB (Probes.field (view m)) (.arr (FiniteSpecialisation.Joint.K a) a) := u.shape.fieldType

theorem contentType : Has 2 ΓB (content m) a := u.shape.contentType

theorem packageType : Has 1 ΓA (package m) (Q a) := u.shape.packageType

theorem ctorType : Has 0 [] (ctor m) (.arr (P N) N) := u.shape.ctorType

end Test

def original : Test Live.reply where
  typed := FiniteSpecialisation.Check.sound rfl
  target := id
  fresh := notLarge
  different := by
    intro d dB dZ ζ s v _
    exact replyNe (t := d) (π := seed) v.g v.r (v.p 2 (.arr a (.var 3)) rfl)
      (v.p 1 (.arr (.var 3) a) rfl) (v.p 9 (H (.var 3)) rfl)

end F17.Layered.Request
