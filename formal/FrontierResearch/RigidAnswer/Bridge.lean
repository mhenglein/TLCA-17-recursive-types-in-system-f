import FrontierResearch.RigidAnswer.Mendler
import FrontierResearch.RigidAnswer.Images
import FrontierResearch.FiniteSpecialisation.Check

/-! No single list indexed by graphs suffices at the two maps A → X
and X → A. The simultaneous use of their composition is still first-order. -/
namespace F17.RigidAnswer.Bridge
open Pure.Model Diagonal
open Instances (sign)
open Tags (Can Assignment extendAt bot cb ap cp absD closedAbs constFin closedAp eval finAp)
open Tags.Boundary (finId)
open Halving (pack packFin packClosed)

def field := Ty.arr (.arr (.var 1) (.var 0)) (.arr (.arr (.var 0) (.var 1)) (.var 1))
def carrier := Ty.all field

def push (x : D) := pack x (pack (code vv) bot)
def put := absD push
def get := absD fst
def out (f g : D) := pack bot (pack (code I) (pack f g))
def observer := absD fun f => absD (out f)

theorem pushFin : Tags.Fin push := packFin finId (constFin _)
theorem fstFin : Tags.Fin fst := finAp (finAp finId (constFin _)) (constFin _)
theorem outFin (f) : Tags.Fin (out f) := packFin (constFin _) (packFin (constFin _) (packFin (constFin _) finId))
theorem obsFin : Tags.Fin (fun f => absD (out f)) := fun x u =>
  packFin (constFin bot) (packFin (constFin (code I)) (packFin finId (constFin (hull (dom u))))) x (cod u)
theorem cput : Closed put := closedAbs pushFin fun _ h => packClosed h (packClosed (cp _) cb)
theorem cget : Closed get := closedAbs fstFin firstMaps
theorem cobs : Closed observer := closedAbs obsFin fun _ cf =>
  closedAbs (outFin _) fun _ cg => packClosed cb (packClosed (cp _) (packClosed cf cg))
theorem run {f g} (cf : Closed f) (cg : Closed g) :
    ap (ap observer f) g = out f g := by rw [observer,eval obsFin cf,eval (outFin _) cg]

/-- The first field can be read by projection. The observer's good
answers have bottom in that position. -/
def choose (q : Can) : Can where
  holds v := v = bot ∨ (∃ x, q.holds x ∧ v = push x) ∨
    (∃ f g, (f ≠ get ∨ g ≠ put) ∧ v = out f g)
  base := .inl rfl

theorem pop {q : Can} {z} (h : (choose q).holds z) (c : Closed z) :
    q.holds (ap get z) := by
  rw [get,eval fstFin c]
  rcases h with rfl|⟨x,p,rfl⟩|⟨f,g,_,rfl⟩
  · simpa only [fst,Square.obs,Tags.apBot] using q.base
  · simpa only [push,getFst] using p
  · simpa only [out,getFst] using q.base

theorem fail : ∀ q, ¬ (choose q).holds (out get put) := by
  intro q h
  have nb : out get put ≠ bot := by
    intro u
    have v := congrArg (fun x => fst (snd x)) u
    rw [out,getSnd,getFst] at v
    have w : code I = bot := by simpa only [fst,snd,Square.obs,Tags.apBot] using v
    exact (show bot (key I) from w ▸ (show code I (key I) from Ent.refl))
  rcases h with h|⟨x,_,h⟩|⟨f,g,u,h⟩
  · exact nb h
  · exact (show I ≠ vv by decide) (codeEq (ExactStep.unpack (ExactStep.unpack h).2).1)
  · obtain ⟨rfl,rfl⟩ := ExactStep.unpack (ExactStep.unpack (ExactStep.unpack h).2).2
    exact u.elim (fun v => v rfl) (fun v => v rfl)

def sameOnClosed (u v : Can) := ∀ x, Closed x → (u.holds x ↔ v.holds x)

theorem pushTest {q : Can} {x} (cx : Closed x) :
    (choose q).holds (ap put x) ↔ q.holds x := by
  constructor
  · intro h
    have k := pop h (closedAp cput _)
    rw [get,eval fstFin (closedAp cput _),put,eval pushFin cx,push,getFst] at k
    exact k
  · intro h
    exact .inr (.inl ⟨x,h,eval pushFin cx⟩)

theorem detects (q r : Can) :
    holds full field (extendAt 0 r (env (choose q))) observer ↔ ¬ sameOnClosed q r := by
  constructor
  · intro h eq
    have u := h get cget (fun x c a => (eq (ap get x) (closedAp cget x)).mp (pop a c))
      put cput (fun x c a => (pushTest c).mpr ((eq x c).mpr a))
    rw [run cget cput] at u
    exact fail q u
  · intro miss f cf hf g cg hg
    change (choose q).holds _
    rw [run cf cg]
    apply Or.inr; apply Or.inr
    refine ⟨f,g,?_,rfl⟩
    apply Classical.byContradiction
    intro bad
    have e : f = get := Classical.byContradiction (fun v => bad (.inl v))
    have d : g = put := Classical.byContradiction (fun v => bad (.inr v))
    subst f; subst g
    apply miss
    intro x cx
    constructor
    · intro u
      have b := hf _ (closedAp cput x) ((pushTest cx).mpr u)
      rw [get,eval fstFin (closedAp cput _),put,eval pushFin cx,push,getFst] at b
      exact b
    · exact fun v => (pushTest cx).mp (hg _ cx v)

theorem pushNotBottom (x) : push x ≠ bot := by
  intro u
  have v := congrArg (fun z => fst (snd z)) u
  rw [push,getSnd,getFst] at v
  have w : code vv = bot := by simpa only [fst,snd,Square.obs,Tags.apBot] using v
  exact (show bot (key vv) from w ▸ (show code vv (key vv) from Ent.refl))

/-- Even an arbitrary indexing function, with no continuity or definability
restriction, misses one assignment on which the same observer fails. -/
theorem noFamily : ¬ small field := by
  rintro ⟨choices,h⟩
  let q : Can := ⟨fun z => z = bot ∨ ∃ x, z = push x ∧ ¬ (choices x).holds z,.inl rfl⟩
  have apart (y) (cy : Closed y) : ¬ sameOnClosed q (choices y) := by
    intro e
    have v := e (push y) (packClosed cy (packClosed (cp _) cb))
    have n : ¬ (choices y).holds (push y) := by
      intro p
      rcases v.mpr p with b|⟨z,w,k⟩
      · exact pushNotBottom _ b
      · have eq := (ExactStep.unpack w).1
        subst z
        exact k p
    exact n (v.mp (.inr ⟨y,rfl,n⟩))
  have u := h (env (choose q)) observer cobs
    (fun y cy => (detects q _).mpr (apart y cy)) q
  exact (detects q q).mp u (fun _ _ => Iff.rfl)

theorem bridgeElementary : elementary carrier :=
  elementary.into (u := .var 0) (v := .arr (.arr (.var 0) (.var 1)) (.var 1))
    (.var _) (.arr (.arr (.var _) (.var _)) (.var _)) (by simp [sign])

theorem bridgeExclusion {k e d} : ¬ Embeds k (body carrier) carrier e d :=
  excludes bridgeElementary

open Tm in
/-- Both types of maps are inhabited. These two maps already recover
the value of an arbitrary constant continuation. -/
def encoder := lam (body carrier) (gen (lam (.arr (.var 1) (.var 0))
  (lam (.arr (.var 0) (.var 1))
    (app (var 2) (lam (carrier.liftAt 0)
      (app (app (inst (var 0) (.var 0)) (var 2)) (var 1)))))))

open Tm in
def decoder := lam carrier (lam (.arr carrier (.var 0))
  (app (app (inst (var 1) (.var 0)) (lam (.var 0) (var 0))) (lam (.var 0) (var 0))))

theorem types : Has 1 [] encoder (.arr (body carrier) carrier) ∧
    Has 1 [] decoder (.arr carrier (body carrier)) :=
  ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl⟩

open Tm in
theorem constantControl :
    let p := lam (.arr carrier (.var 0)) (var 1)
    Conv (app decoder (app encoder p)) p := by
  intro p
  exact (FiniteSpecialisation.Check.norm 12 (app decoder (app encoder p))).property

/-- The choice for X cannot be indexed once for every interpretation
of A. The first-order criterion excludes this carrier nevertheless. -/
theorem contrast :
    ¬ covered 0 carrier ∧ elementary carrier ∧
    (∀ e d, ¬ Embeds 1 (body carrier) carrier e d) := by
  refine ⟨?_,bridgeElementary,fun _ _ => bridgeExclusion⟩
  rintro (s|⟨s,_⟩)
  · simp [field,singleSign,sign] at s
  exact noFamily s

end F17.RigidAnswer.Bridge
