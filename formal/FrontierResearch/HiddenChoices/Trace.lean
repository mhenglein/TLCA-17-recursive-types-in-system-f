import FrontierResearch.HiddenChoices.First

/-! Keep main, guard and all auxiliary positions, but forget the
center and bit coordinates. A new center can name a missing color. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Tags (ap absD bot cb cp constFin closedAbs eval)
open Classical

structure Trace (u : Palette) (x : Row) : Prop where
  data : mark src (x guard) → uniform x ∧
    (x .main = bot ∨ ∃ i, ∃ y : Index, x .main = pin i y.val)
  output : x guard = done → answers u x

def chosen (i : Colour) (x : Row) := mark src (x guard) ∧ mark (tag i) (x .main)

variable {s u : Palette} {x y f : Row} {i j : Colour}

theorem traceOf (h : Accepts s u x) : Trace u x := by
  refine ⟨fun g => ⟨(h.data g).1,?_⟩,h.output⟩
  rcases (h.data g).2 with e|⟨i,r,v,_⟩
  · exact Or.inl e
  exact Or.inr ⟨i,r,v⟩

theorem chooseUp (g : under x y) (p : chosen i x) : chosen i y :=
  ⟨upward (g _) p.1,upward (g _) p.2⟩

theorem singleColour (h : Trace u x) (p : chosen i x) (q : chosen j x) : i = j := by
  rcases (h.data p.1).2 with b|⟨k,r,b⟩
  · exact False.elim (noMark _ (b ▸ p.2))
  have one (v : Colour) (m : mark (tag v) (x .main)) : k = v :=
    Fin.ext (Ty.var.inj ((marked _ _ _).mp (b ▸ m)))
  exact (one _ p.2).symm.trans (one _ q.2)

noncomputable def hue (x : Row) := if h : ∃ i, mark (tag i) (x .main) then h.choose else first

theorem readHue (h : Trace u x) (p : chosen i x) : hue x = i := by
  have v : ∃ j, mark (tag j) (x .main) := ⟨i,p.2⟩
  rw [hue,dif_pos v]
  exact singleColour h ⟨p.1,v.choose_spec⟩ p

theorem hueEq (g : x .main = y .main) : hue x = hue y := by simp only [hue,g]

def rewire (f : Row) (i : Colour) : Row
  | .bit r => if r = nil then absD (fun _ => skip i) else bot
  | .flag r => f (.flag r)
  | .main => f .main

theorem wired (c : good f) (i) : good (rewire f i) := by
  intro a
  cases a with
  | bit =>
    simp only [rewire]; split
    · exact closedAbs (constFin _) (fun _ _ => cp _)
    exact cb
  | _ => exact c _

theorem omitColour (g : good x) (h : Trace u (act f x))
    (p : ¬ chosen i (act f x)) (s : Palette) :
    Accepts s u (act (rewire f i) x) := by
  refine ⟨fun v => ⟨(h.data v).1,?_⟩,h.output,?_⟩
  · rcases (h.data v).2 with e|⟨j,y,e⟩
    · exact Or.inl e
    have d : i ≠ j := by
      rintro rfl
      exact p ⟨v,e.symm ▸ (show mark (tag i) (pin i y.val) from (marked _ _ _).mpr rfl)⟩
    refine Or.inr ⟨j,y,e,Or.inr ⟨i,?_,d⟩⟩
    simp only [centre,act,rewire,if_true]
    exact eval (constFin _) (g _)
  · intro m
    have k := m.2.1 nil
    simp only [act,bit,rewire,if_neg (other nil),Tags.apBot] at k
    exact nonemptyPaint _ _ k.symm

end F17.HiddenChoices
