import FrontierResearch.AllPredicates.Single

/-! Put the hit atom at index zero. Unlike ΓD, this context has arbitrary
length, allows repeats, and includes no handler on the hit atom. -/
namespace F17.PairedRange
open Pure.Model
open Tags (ap bot codes Can Assignment)
open Layered (low add name large Good)
open FiniteSpecialisation (a)
open FiniteSpecialisation
open FiniteSpecialisation.Joint (Q H)
open Cofinal (total)

inductive Slot (π : Assignment) : Ty → D → Prop where
  | silent (b) : Slot π b bot
  | atom (i x) : Slot π (.var i) x
  | toOld (i x) (h : ∀ z, Closed z → (π i).holds (ap x z)) :
      Slot π (.arr a (.var (i+1))) x
  | fromOld (i j x) : Slot π (.arr (.var (i+1)) (.var j)) x
  | iter (i x) : Slot π (Joint.K (.var i)) x
  | op (i x) : Slot π (Joint.L (.var i)) x
  | handler (i x) : Slot π (H (.var (i+1))) x

def Fits (π : Assignment) (Γ : List Ty) (s : Env) :=
  ∀ i t, Γ[i]? = some t → Slot π t (s i)

theorem transfer {π S t x} (slot : Slot π t x) (p : low t (add S π) x) :
    low t (add total π) x ∧ Layered.Refine.holds 0 t (add total π) (add S π) x := by
  cases slot with
  | silent => exact ⟨Tags.basic _ _ _ _, Layered.Refine.basic _ _ _ _⟩
  | atom i x =>
    cases i with
    | zero => exact ⟨trivial,p⟩
    | succ => exact ⟨p,p⟩
  | toOld i x h => exact ⟨fun z c _ => h z c,fun z c _ _ => h z c⟩
  | fromOld i j x =>
    refine ⟨?_,fun z c e _ => p z c e⟩
    cases j with
    | zero => intro z _ _; trivial
    | succ => exact p
  | iter i x =>
    cases i with
    | zero =>
      refine ⟨?_, Layered.Refine.iter p⟩
      intro k _ X f _ _ r _ _
      trivial
    | succ i =>
      exact ⟨p, Layered.Refine.iter (π := add (π i) Layered.seed)
        (δ := add (π i) Layered.seed) p⟩
  | op i x =>
    cases i with
    | zero =>
      refine ⟨?_, Layered.Refine.operation p⟩
      intro r _ _ f _ _
      trivial
    | succ => exact ⟨p, fun r c e _ f d u _ => p r c e f d u⟩
  | handler => exact ⟨p,fun z c e _ => p z c e⟩

theorem miss {n Γ π ζ s t j m} (ht : Has (n+1) Γ m (H a))
    (v : Good (add (name (large t)) π) Γ ζ s)
    (slots : Fits π Γ s) (tag : ζ 0 = codes.get (j+2)) :
    Tags.val m ζ s ≠ FixedPrefix.Separation.read := by
  intro eq
  have change : Good (add total π) Γ ζ s :=
    ⟨v.g, v.r, v.l, fun i b e => (transfer (slots i b e) (v.p i b e)).1⟩
  have comp : Layered.Refine.Compatible 0 (n+1) ζ (add total π) (add (name (large t)) π) := by
    rintro (_|i) _
    · exact ⟨j+2,tag,by intro e; omega⟩
    obtain ⟨k,_,e⟩ := v.l (i+1)
    exact ⟨k,e,fun _ => rfl⟩
  have p := Layered.Refine.typing ht change comp
    (fun i b e => (transfer (slots i b e) (v.p i b e)).2)
  rw [eq] at p
  have first : low (Q a) (add total π) (Cofinal.probe 0) := by
    intro i _ X f cf pf g cg pg l cl pl
    trivial
  have bad : Diagonal.answer.holds (ap (ap FixedPrefix.Separation.read (Cofinal.probe 0)) bot) :=
    p _ (Cofinal.pc _) first (Layered.Refine.passes _ _ _) bot Tags.cb (name t).base
  rw [FixedPrefix.Separation.read, Tags.eval FixedPrefix.Separation.fin (Cofinal.pc _),
      FixedPrefix.Separation.out, Cofinal.on,Cofinal.fire Joins.ci Joins.ci Tags.cb Tags.cb] at bad
  exact Cofinal.runs bad

end F17.PairedRange
