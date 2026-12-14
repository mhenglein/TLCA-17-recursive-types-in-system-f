import FrontierResearch.ContinuumRequests.Boundary

/-! Share the C105 product, designating two extra coordinates
for the guard and the common omitted color. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Tags (ap bot cb cp)
open Diagonal (code key hit)
open Positions (big bigAp bigClosed)
open Halving (packClosed readPack)

abbrev Colour := Fin 8
def first : Colour := 0
def tag (i : Colour) := Ty.var i.val
def guard := Slot.flag nil
def centre := Slot.bit nil
def addr (r : Index) := ContinuumRequests.pack I 1 r nil
def aux (r) := Slot.flag (addr r)
def bit (r) := Slot.bit (addr r)
theorem distinct {r s} (e : addr r = addr s) : r = s := (unpack e).2.2.1
theorem other (r) : addr r ≠ nil :=
  fun h => ExactStep.present _ _ _ _ (congrArg Subtype.val h)

def mark (t : Ty) (x : D) := Square.obs x 1 bot (key t)
def box (t : Ty) (x : D) := Halving.pack (code t) x
def base := box src bot
def done := box tgt bot
def wrap := box alarm
def pin (i : Colour) := box (tag i)
def result := box I

theorem boxClosed {x} (t) (h : Closed x) : Closed (box t x) := packClosed (cp _) h
@[simp] theorem marked (t u x) : mark t (box u x) ↔ u = t := by
  simp [mark,box,readPack _ _ _ cb]
@[simp] theorem noMark (t) : ¬ mark t bot := by simp [mark,Square.obs,Tags.apBot,bot]
theorem apartBox (t x) : box t x ≠ bot := by
  intro h
  exact noMark t (h ▸ ((marked t t x).mpr rfl))
theorem sameBox {a b x y} (h : box a x = box b y) : a = b ∧ x = y :=
  ⟨(marked b a x).mp (h.symm ▸ (marked b b y).mpr rfl),(ExactStep.unpack h).2⟩
theorem sameResult {r s : Index} (h : result r.val = result s.val) : r = s :=
  Subtype.ext (sameBox h).2

def below (x y : D) := ∀ t, x t → y t
def under (x y : Row) := ∀ j, below (x j) (y j)
theorem mono {x y f g} (hf : below f g) (hx : below x y) : below (ap f x) (ap g y) :=
  fun _ ⟨l,h,u⟩ => ⟨l,hf _ h,fun _ v => hx _ (u _ v)⟩
theorem above {x y} (h : under x y) (f) : under (act f x) (act f y) :=
  fun j => mono (fun _ e => e) (h j)
theorem least (x) : under (diag bot) x := fun _ _ e => False.elim e
theorem refl (x) : under x x := fun _ _ e => e
theorem upward {t x y} (h : below x y) (v : mark t x) : mark t y :=
  mono (mono h (fun _ a => a)) (fun _ a => a) _ v
theorem colourEq {i j x y} (h : below (pin i x) (pin j y)) : i = j :=
  Fin.ext (Ty.var.inj ((marked _ _ _).mp
    (upward h ((marked (tag i) _ _).mpr rfl)))).symm

def uniform (x : Row) := ∀ r, x (aux r) = x .main

open Classical
def edge (i : Colour) : Row
  | .main => code (tag i)
  | .flag r => if r = nil then bot else code (tag i)
  | .bit _ => bot

def extra : Row
  | .flag r => if r = nil then big else bot
  | _ => bot

@[simp] theorem edgeGuard (i) : edge i guard = bot := by simp [guard,edge]
@[simp] theorem extraGuard : extra guard = big := by simp [guard,extra]
@[simp] theorem edgeAux (i r) : edge i (aux r) = code (tag i) := by simp [edge,aux,other]
@[simp] theorem extraAux (r) : extra (aux r) = bot := by simp [extra,aux,other]

theorem edgeGood (i) : good (edge i) := by
  intro j; cases j <;> simp only [edge] <;> try split
  all_goals first | exact cb | exact cp _
theorem extraGood : good extra := by
  intro j; cases j <;> simp only [extra] <;> try split
  all_goals first | exact cb | exact bigClosed

theorem incompatible {i j} (h : under (edge i) (edge j)) : i = j :=
  Fin.ext (Ty.var.inj ((hit (tag j) (tag i)).mp (h .main _ Ent.refl))).symm

end F17.HiddenChoices
