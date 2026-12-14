import FrontierResearch.HiddenChoices.Count

/-! Additional choices at the trial label. The main coordinate
of every trial response is bottom. Erasing bits gives a member
of every V without changing any observed position. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Tags (bot cb)

def cloud (x : Row) := x .main = bot ∧ ∃ y, x guard = wrap y
def plus (q : Can) : Can := ⟨fun x => q.holds x ∨ cloud x,Or.inl q.base⟩
def smallCloud (q : Can) := ∃ v, bounded 5 v ∧ q = plus v
def atTrial (q : Can) := q = top ∨ smallCloud q ∨
  ∃ s u, contains u s ∧ q = V s u

def erase (x : Row) : Row
  | .bit _ => bot
  | .main => x .main
  | .flag i => x (.flag i)

variable {s u t k : Palette} {x f : Row} {q : Can}

theorem eraseGood (g : good x) : good (erase x) := by
  intro j; cases j with
  | bit => exact cb
  | _ => exact g _

theorem cleared (h : cloud x) : Accepts s u (erase x) := by
  obtain ⟨y,e⟩ := h.2
  have z : erase x guard = wrap y := e
  refine ⟨?_,?_,fun v => nonemptyPaint s nil (v.2.1 nil).symm⟩
  · rw [z]; exact fun v => False.elim (wrapSafe _ v)
  rw [z]; exact fun v => False.elim (different _ v)

theorem cloudTrace (a : related (V s u) f t k) (g : good x) (h : cloud x) :
    Trace k (act f x) := by
  have v := traceOf (a _ (eraseGood g) (cleared h))
  exact ⟨v.data,v.output⟩

theorem cloudFew (b : smallCloud q) (h : related q f s u) : few q f u 7 := by
  obtain ⟨v,e,rfl⟩ := b
  have w : related v f s u := fun x c l => h x c (Or.inl l)
  apply addNull (smallSet e w)
  intro x c m
  exact m.imp id (fun z => ⟨z.1,traceOf (h x c m)⟩)

theorem asCloud {W : Policy} {p} (a : finite W) (g : good p) (v : reads W (V t k) p)
    (h : related (V t k) f s u) :
    ∃ q, smallCloud q ∧ reads W q p ∧ few q f u 7 := by
  have w : related (replies W p) f s u := fun x c l => h x c (restrict v l)
  refine ⟨plus (replies W p),⟨_,capped a g,rfl⟩,?_,addNull (smallSet (capped a g) w) ?_⟩
  · exact fun i o b r x c m => Or.inl (gives W p _ o _ r _ c m)
  intro x c m
  exact m.imp id (fun z => ⟨z.1,cloudTrace h c z⟩)

end F17.HiddenChoices
