import FrontierResearch.RigidAnswer.Arrow

/-! If the interpretation of a piece increases or decreases with the
answer candidate, put the increasing direction in the common table.
An arbitrary arrow tree may combine such pieces at either sign. -/
namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (bot cb ap cp closedAp constFin)
open Tags.Boundary (finId)
open Instances (sign)

def inc (P : Tags.Can → D → Prop) := ∀ {a b}, sub a b → ∀ x, P a x → P b x
def dec (P : Tags.Can → D → Prop) := ∀ {a b}, sub a b → ∀ x, P b x → P a x
def sectionOf (n : Ty) (a : Tags.Can) := test a n

def ledger (a : Tags.Can) (t : Ty) (x : D) :=
  (inc (sectionOf t) ∧ test a t x) ∨ (¬ inc (sectionOf t) ∧ dec (sectionOf t) ∧ ¬ test a t x)
theorem grows : increasing ledger := by
  intro a b s t x u
  rcases u with ⟨h,p⟩ | ⟨k,h,p⟩
  · exact .inl ⟨h,h s x p⟩
  · exact .inr ⟨k,h,fun v => p (h s x v)⟩

def A := answer rules ledger
def simple (t : Ty) := inc (sectionOf t) ∨ dec (sectionOf t)
inductive Pieces : Ty → Prop where
  | leaf {t} : simple t → Pieces t
  | arr {u v} : Pieces u → Pieces v → Pieces (.arr u v)

variable {E : D} {J : D → Prop} (h : Reflect A J E)
include h

theorem read (t : Ty) : two J (ledger A t) := by
  have u : Tags.Fin (cell t) :=
    ExactStep.finite (constFin _) (constFin _) finId (constFin _)
  have c (x) (hx : Closed x) : Closed (cell t x) := closedRec _ (cp _) hx cb
  constructor
  · apply build (yesFin E u) (fun _ _ => closedAp h.closed _)
    exact fun x hx => (positive h (c x hx)).trans (lookup rules grows t x)
  · apply build (noFin E u) (fun _ _ => closedAp h.closed _)
    exact fun x hx => (negative grows h (c x hx)).trans (not_congr (lookup rules grows t x))

theorem atLeaf {t : Ty} (s : simple t) : two J (test A t) := by
  have z := read h t
  by_cases b : inc (sectionOf t)
  · have eq : ledger A t = test A t := by funext x; simp [ledger,b]
    exact eq ▸ z
  · have w : dec (sectionOf t) := s.resolve_left b
    have eq : ledger A t = fun x => ¬test A t x := by funext x; simp [ledger,b,w]
    rw [eq] at z
    simp only [two, Classical.not_not] at z
    exact ⟨z.2,z.1⟩

theorem compile {t} (u : Pieces t) : two J (test A t) := by
  induction u with
  | leaf s => exact atLeaf h s
  | arr _ _ p q => exact arrows grows h p q

omit h in
theorem exclude {k n e d} (s : Pieces n) (a : Embeds k (body n) n e d) : False := by
  obtain ⟨_,c,u⟩ := (compile (reflects a A) s).2
  exact diagonal c u

/-- Every topmost universal (reached by traversing arrows only)
uses the answer at most at one sign. Its bound variables are unrestricted. -/
def separated : Ty → Prop
  | .var _ => True
  | .arr u v => separated u ∧ separated v
  | .all u => sign true 1 u ∨ sign false 1 u

omit h in
theorem ofSign {t} (s : sign true 0 t ∨ sign false 0 t) : simple t := by
  rcases s with p|q
  · exact Or.inl fun {_ _} b x => (vary (W := full) b t Tags.initial 0 x).1 p
  · exact Or.inr fun {_ _} b x => (vary (W := full) b t Tags.initial 0 x).2 q

omit h in
theorem piece {t} (s : separated t) : Pieces t := by
  induction t with
  | var i => exact .leaf (ofSign (.inl fun _ => rfl))
  | arr a b p q => exact .arr (p s.1) (q s.2)
  | all b => exact .leaf (ofSign s)

omit h in
theorem mixed_required {k n e d} (a : Embeds k (body n) n e d) : ¬ separated n :=
  fun s => exclude (piece s) a

end F17.RigidAnswer
