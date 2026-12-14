import FrontierResearch.AddressPrices.Repairs

/-! The extra slot from C120 fails even for untyped programs.
Two alternatives survive both the mapped cost and raw tests. -/
namespace F17.AddressPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w : Web}

open TraceRelabeling (agrees require)
open ExactResources (Trivial)

def zeroLabels (R : Type) [Cost R] : Value Nat R := fun _ => unitPrice R

noncomputable def blank : Reading forest Trivial :=
  view (zeroLabels Trivial) (noneV _ _)

theorem leafBlank (i) (r) : ¬ blank.obs (leaf i) r := by
  rw [blank,atLeaf]
  exact id

theorem oldBlank (i z r) : ¬ blank.obs (start forest (single i) (leaf z)) r := by
  rw [start,labelAt blank (k := i) rfl,skipAt]
  exact leafBlank _ _

theorem notSource (k u i x y z : Nat) :
    ¬ blank.obs (source forest k u (leaf x) (leaf y) (start forest (single i) (leaf z))) 0 := by
  rw [leftAt blank (k := k) (u := u) rfl rfl]
  intro h
  exact leafBlank y _ (h 0 (fun r t => False.elim (oldBlank _ _ _ t)))

theorem yesTarget (k u i x y z j : Nat) : blank.obs
    (output forest (single k) (single u) (leaf x) (leaf y) (single i) (leaf z)
      (ask forest (leaf z) (leaf z)) (leaf j)) 0 := by
  change blank.obs (endAt forest _ _) _
  rw [endAt,blank.typeEq,skipZero,blank.termEq,two]
  rintro _ ⟨_,r,_,t,_⟩
  rw [askAt] at t
  have h := t 0
  apply False.elim
  apply leafBlank j (r + 0)
  apply h
  change blank.obs (source forest k u _ _ _) _
  rw [leftAt blank (k := k) (u := u) rfl rfl,askAt]
  intro s l
  exact False.elim (leafBlank x _ (l 0 (self _)))

theorem excluded (k u i x y z j : Nat) (e d : Tm) : ¬ trace forest e d
    (input forest (single k) (single u) (leaf x) (leaf y) (single i) (leaf z))
    (output forest (single k) (single u) (leaf x) (leaf y) (single i) (leaf z)
      (ask forest (leaf z) (leaf z)) (leaf j)) := by
  intro o
  apply notSource k u i x y z
  exact Eq.mpr (congrArg (fun f => f 0) (bothWays blank o)) (yesTarget k u i x y z j)

def survives (p q : Node) :=
  ∀ v (m : Link forest v), agrees v (m.term p) (m.term q) ∧
    ∀ (R : Type) [Cost R] (b : Reading v R), b.obs (m.term p) = b.obs (m.term q)

theorem old (k u i x y z : Nat) :
    let p := start forest (single i) (leaf z)
    survives (source forest k u (leaf x) (leaf y) p)
      (target forest k u (leaf x) (leaf y) p (stored forest p)) := by
  intro p v m
  exact ⟨TraceRelabeling.after m _ _ _ _ _ _ (separated m p y),
    fun _ _ b => onOld (back m b) _ _ _ _ p⟩

theorem recent (k u i x y z : Nat) :
    let p := start forest (single i) (leaf z)
    let q := require forest (single u) (leaf x)
    survives (source forest k u (leaf x) (leaf y) p)
      (target forest k u (leaf x) (leaf y) p (stored forest q)) := by
  intro p q v m
  exact ⟨TraceRelabeling.after m _ _ _ _ _ _ (separated m q y),
    fun _ _ b => onNew (back m b) _ _ _ _ p⟩


theorem notSame (i u x z : Nat) (n : x ≠ z) :
    ¬ same (start forest (single i) (leaf z))
      (stored forest (require forest (single u) (leaf x))) := by
  intro h
  let v : Value Nat Trivial := fun j _ => j = x
  let b := view (zeroLabels Trivial) v
  have t : b.obs (start forest (single i) (leaf z)) =
      b.obs (stored forest (require forest (single u) (leaf x))) := h _ _ _
  rw [start,labelAt b (k := i) rfl,skipAt,stores,labelAt b (k := u) rfl] at t
  unfold b at t
  rw [atLeaf,atLeaf] at t
  have j : z = x := Eq.mpr (congrArg (fun f : Pred Trivial => f 0) t) (show v x 0 from rfl)
  exact n j.symm

open FiniteSpecialisation.Relative (T)

def carries (w : Web) (e d : Tm) :=
  ∃ f : w.D → w.D, Function.Injective f ∧ ∀ p, trace w e d p (f p) ∧
    ∀ v (m : Link w v) (R : Type) [Cost R] (b : Reading v R),
      b.obs (m.term p) = b.obs (m.term (f p))

theorem every (w : Web) {s t e d} (h : Embeds 0 s t e d) : carries w e d := by
  obtain ⟨f,k,v⟩ := ExactResources.embedding w h
  exact ⟨f,k,fun p => ⟨(v p).1,fun _ m _ _ b => bothWays (back m b) (v p).1⟩⟩

open FiniteSpecialisation.Relative in
theorem full (w : Web) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    carries w e (CarrierAmplification.Full.decode t r) :=
  every w (CarrierAmplification.Full.split o c h law)

open FiniteSpecialisation in
theorem packages (w : Web) :
    carries w Joint.make Joint.decode ∧ carries w Binary.make Binary.decode :=
  ⟨every w ErasedArguments.joint,every w Binary.reader⟩

end F17.AddressPrices
