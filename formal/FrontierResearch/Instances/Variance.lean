import FrontierResearch.Instances.Table

namespace F17.Instances
open Pure.Model Square Fibre
open Tags (codes bot cb ap apBot point cp closedAp)

/-- Every occurrence of j in t has sign p (true for positive).
If j is absent both choices work. -/
def sign (p : Bool) (j : Nat) : Ty → Prop
  | .var i => i = j → p = true
  | .arr a b => sign (!p) j a ∧ sign p j b
  | .all b => sign p (j+1) b

/-- Each binder independently chooses its sign. -/
def uniform : Ty → Prop
  | .var _ => True
  | .arr a b => uniform a ∧ uniform b
  | .all b => (sign true 0 b ∨ sign false 0 b) ∧ uniform b

theorem vary {W : Policy} {c d : Can} (sub : ∀ x, c.holds x → d.holds x)
    (t : Ty) (ρ j x) :
    (sign true j t → holds W t (extendAt j c ρ) x → holds W t (extendAt j d ρ) x) ∧
    (sign false j t → holds W t (extendAt j d ρ) x → holds W t (extendAt j c ρ) x) := by
  induction t generalizing ρ j x with
  | var i =>
    by_cases h : i = j
    · subst i
      simp only [sign,holds,extendAt,Nat.lt_irrefl,↓reduceIte]
      exact ⟨fun _ => sub _,fun s => False.elim (by have := s trivial; contradiction)⟩
    · simp [sign,holds,extendAt,h]
  | arr a b ha hb =>
    constructor
    · intro p f u g r
      exact (hb _ _ _).1 p.2 (f _ g ((ha _ _ _).2 p.1 r))
    · intro p f u g r
      exact (hb _ _ _).2 p.2 (f _ g ((ha _ _ _).1 p.1 r))
  | all b ih =>
    constructor
    · intro p f i a m
      rw [← next]
      exact (ih _ _ _).1 p (by rw [next]; exact f i a m)
    · intro p f i a m
      rw [← next]
      exact (ih _ _ _).2 p (by rw [next]; exact f i a m)

/-- Transfer between any two tables containing the two extremes. -/
theorem unchanged {l k} (u : TableOK l) (v : TableOK k) {t} (h : uniform t) (ρ x) :
    holds (table l) t ρ x ↔ holds (table k) t ρ x := by
  induction t generalizing ρ x with
  | var => rfl
  | arr a b ha hb => simp only [holds,ha h.1,hb h.2]
  | all b ih =>
    have sat {s} (w : TableOK s) {c} (m : c ∈ s) (y) :
        (∀ d ∈ [least,total], holds (table s) b (extendAt 0 d ρ) y) →
        holds (table s) b (extendAt 0 c ρ) y := by
      intro p
      rcases h.1 with pos|neg
      · exact (vary (W := table s) (fun _ r => contains (w.all _ m) r)
          b ρ 0 y).1 pos (p least (by simp))
      · exact (vary (W := table s) (c := c) (d := total) (fun _ _ => trivial)
          b ρ 0 y).2 neg (p total (by simp))
    have get {s} (w : TableOK s) {d : Can} (a : d ∈ [least,total]) : d ∈ s := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl
      · exact w.low
      · exact w.top
    constructor
    · intro p i c m
      apply sat v m.2
      intro d o
      exact (ih h.2 _ _).mp (p _ d ⟨m.1,get u o⟩)
    · intro p i c m
      apply sat u m.2
      intro d o
      exact (ih h.2 _ _).mpr (p _ d ⟨m.1,get v o⟩)

def first := [least,total]
theorem firstOK : TableOK first := by
  refine ⟨by simp [first],by simp [first],?_⟩
  intro c m
  simp [first] at m
  rcases m with rfl|rfl
  · exact readyLeast
  · exact readyTotal

def tests (types : List Ty) := first ++ types.map (fun t => interp (table first) t start)

theorem ok (types) : TableOK (tests types) := by
  refine ⟨List.mem_append_left _ firstOK.low,List.mem_append_left _ firstOK.top,?_⟩
  intro c a
  rcases List.mem_append.mp a with m|m
  · exact firstOK.all _ m
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact readyType firstOK u (fun _ => readyLeast)

theorem hasEntry {types t} (m : t ∈ types) (h : uniform t) :
    interp (table (tests types)) t start ∈ tests types := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨t,m,?_⟩
  unfold interp
  congr 1
  funext x
  exact propext (unchanged firstOK (ok _) h start x)

end F17.Instances
