import FrontierResearch.ErasedArguments.Decoder
import FrontierResearch.ErasedArguments.Intervene

/-! Genuine recovery and iteration. Give each decoder two argument
rows that differ only at zero. One nonlocal input can separate them
before insertion. No input can do so at this test afterwards. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)

open Tags (codes)
open FiniteSpecialisation

def remote (n : Nat) := bind (n+1) fun x => const n (const n (x 0))
def remoteIn (p : Bool) (n : Nat) :=
  fill zero n (if p then const n (remote n) else remote n)

theorem rc (n) : Closed (remote n) :=
  bindClosed (f := fun x => const n (const n (x 0)))
    (fun v => constFinR (constFinR (v 0) n) n)
    (fun _ c => constClosed _ (constClosed _ (c _))) _

theorem validIn (p n) : valid (remoteIn p n) := by
  apply fillValid vz
  split
  · exact constClosed _ (rc _)
  exact rc _

theorem far (n) {z} (c : valid z) :
    feed (n+1) (remote n) z = const n (const n (z 0)) := by
  rw [remote,evalBind (f := fun x => const n (const n (x 0)))
    (fun v => constFinR (constFinR (v 0) n) n) c]
  simp [clip]

def readD (d p n) (x z : Row) := access (val d empty (front (remoteIn p n) empty)) x z p n

theorem seen {p t e d} (s : Embeds 0 (R p t) t e d)
    (n) {z} (v : valid z) :
    readD d p n (mapTerm e (remoteIn p n)) z = z 0 := by
  rw [readD,access,inverse s (validIn _ _)]
  cases p <;> simp only [useReader,Bool.false_eq_true,if_false,act,remoteIn,fill,
    if_pos, constAt _ _ vz,far n v]

def lost (t : Ty) (p : Bool) (e d : Tm) (m n : Nat) :=
  let x := mapTerm e (remoteIn p n)
  let y := alter (full m n) t x
  readD d p n x (lit 0) = codes.get 1 ∧ readD d p n x zero = bot ∧
    readD d p n y (lit 0) = readD d p n y zero

theorem loss {p b q down e} (s : Embeds 0 (R p (N p b)) (N p b) e (sample p b q down))
    {m n} (l : m * 5 < n) : lost (N p b) p e (sample p b q down) m n := by
  refine ⟨(seen s n (litValid 0)).trans (by simp [lit,fill]),seen s n vz,?_⟩
  apply erased _ _ _ _ _ (mappedValid _ (validIn _ _)) (litValid 0) vz _
    (clean.ext (validIn _ _)) (by simp [full,on])
  intro i h
  simp only [on,full] at h
  simp [lit,fill,show i ≠ 0 by omega]

theorem joint : Embeds 0 (R true Joint.N) Joint.N Joint.make Joint.decode :=
  ⟨Check.ok rfl,Check.ok rfl,Joint.types.1,Joint.types.2.1,Joint.split⟩

theorem packages {m n} (l : m * 5 < n) :
    lost Joint.N true Joint.make Joint.decode m n ∧
    lost Binary.N false Binary.make Binary.decode m n :=
  ⟨loss (p := true) (b := .arr (Joint.K a) a) (q := Joint.Q (W a))
      (down := Joint.downQ) joint l,
    loss (p := false) (b := .arr (Binary.K a) a) (q := Binary.Q (W a))
      (down := Binary.downQ) Binary.reader l⟩

end F17.ErasedArguments
