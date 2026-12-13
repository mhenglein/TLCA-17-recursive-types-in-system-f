import FrontierResearch.BooleanPairing.Orbit
namespace F17.BooleanPairing.Signal
open Pure.Model Square F17.Stream
open F17.Positions (big bigClosed bigAp)
open Tags (codes tag finVal change fixed closedVal bot cb ap apBot val absD closedAp closedAbs eval constFin finAp)
open F17.Stream.Church (N)

abbrev T := Ty.arr N zero
def signal := row big big bot bot
def red := row big bot bot bot
def blue := row bot big bot bot
def side := row big bot big bot
def extra := row bot bot big bot
def small : Can := ⟨fun x => x = diag bot ∨ x = signal,.inl rfl⟩
def mixed : Can := ⟨fun x => x = diag bot ∨ x = signal ∨ x = side ∨ x = extra,.inl rfl⟩
def splitC : Can := ⟨fun x => x = diag bot ∨ x = red ∨ x = blue,.inl rfl⟩
def dark : Can := ⟨fun x => x = diag bot,rfl⟩
def policy (b : Can) : Square.Policy := fun i c => i = 0 ∧ ∀ x, b.holds x → c.holds x
abbrev H (b : Can) (t : Ty) := Square.holds (policy b) t (fun _ => b)
def observe (x : Row) := act x (diag bot)
def run (n f z : Row) := act (act (observe n) f) z
def app3 (n f z : D) := ap (ap (ap n bot) f) z

theorem ext {x y : Row} (a : x .a = y .a) (b : x .b = y .b)
    (c : x .c = y .c) (d : x .d = y .d) : x = y := by
  funext j; cases j <;> assumption

theorem four {a b c d} (u : Closed a) (v : Closed b) (w : Closed c) (z : Closed d) :
    good (row a b c d) := by intro j; cases j <;> assumption

theorem ztest {b x} : H b zero x ↔ b.holds (observe x) :=
  ⟨fun h => h 0 b ⟨rfl,fun _ v => v⟩,by
    rintro h _ c ⟨rfl,u⟩; exact u _ h⟩

def preserves (c : Can) (f : Row) :=
  ∀ x, good x → c.holds x → c.holds (act f x)

theorem numeral {b n} : H b N n ↔
    ∀ c : Can, (∀ x, b.holds x → c.holds x) →
      ∀ f, good f → preserves c f → ∀ z, good z → c.holds z → c.holds (run n f z) :=
  ⟨fun h c u => h 0 c ⟨rfl,u⟩,by rintro h _ c ⟨rfl,u⟩; exact h c u⟩


def Fixed (b : Can) := ∀ x, b.holds x → ∀ y, act x y = x

theorem full {b} (k : Fixed b) (t : Ty) {σ : Assignment}
    (s : ∀ i x, b.holds x → (σ i).holds x) (x) (hx : b.holds x) :
    holds (policy b) t σ x := by
  induction t generalizing σ with
  | var i => exact s i x hx
  | arr a c _ ih => intro y _ _; rw [k x hx]; exact ih s
  | all a ih =>
    intro i c w
    rw [k x hx]
    apply ih
    intro j
    cases j with
    | zero => exact w.2
    | succ j => exact s j

theorem allowed {b} (k : Fixed b) {ξ σ} (l : compatible (policy b) ξ σ) (a) :
    ∃ i, (policy b) i (interp (policy b) a σ) ∧ tag a ξ = codes.get i := by
  cases a with
  | var j =>
    have e : interp (policy b) (.var j) σ = σ j := by
      unfold interp; cases h : σ j
      simp only [holds,h]
    rw [e]; exact l j
  | _ => exact ⟨0,⟨rfl, full k _ (fun j => by obtain ⟨_,h,_⟩ := l j; exact h.2)⟩,rfl⟩

theorem typing {b} (k : Fixed b) {n Γ m t} (h : Has n Γ m t)  {ξ ρ σ} (g : Valid ξ) (r : ∀ j, Valid (ρ j))
    (l : compatible (policy b) ξ σ) (p : matchesEnv (policy b) σ Γ ρ) :
    holds (policy b) t σ (fun j => val m ξ (ρ j)) := by
  induction h generalizing ξ ρ σ with
  | var h => exact p _ _ h
  | app _ hx hf ih => exact hf g r l p _ (fun j => closedVal _ g (r j)) (ih g r l p)
  | @lam n Γ t u b _ _ hb =>
    intro X hx q
    have e : act (fun j => val (.lam t b) ξ (ρ j)) X =
        fun j => val b ξ (push (X j) (ρ j)) := by
      funext j; exact eval (finVal _ (fixed ξ) (change (ρ j))) (hx j)
    rw [e]
    apply hb g (fun j => (r j).pushD (hx j)) l
    intro i a hi
    cases i with
    | zero => simp at hi; subst a; exact q
    | succ j => exact p j a hi
  | @inst n Γ f a b hf _ ih =>
    obtain ⟨i,hi,eq⟩ := allowed k l a
    simp only [val,eq,substitute]
    exact ih g r l p i _ hi
  | @gen n Γ b t _ hb =>
    intro i c hi
    have e : act (fun j => val (.gen b) ξ (ρ j)) (diag (codes.get i)) =
        fun j => val b (push (codes.get i) ξ) (ρ j) := by
      funext j; exact eval (finVal _ (change ξ) (fixed (ρ j))) (codes.valid i)
    rw [e]
    apply hb (g.pushD (codes.valid i)) r
    · intro j
      cases j with
      | zero => exact ⟨i,hi,rfl⟩
      | succ j => exact l j
    · intro j a hj
      rw [List.getElem?_map] at hj
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp hj
      rw [weaken]; exact p j b hb'


theorem term {m t} (h : Has 0 [] m t) {b} (k : Fixed b) : H b t (diag (Raw.value m)) :=
  typing k h Raw.valid (fun _ => Raw.valid)
    (fun _ => ⟨0,⟨rfl,fun _ e => e⟩,rfl⟩) (by intro i a e; simp at e)

theorem bases : Fixed small ∧ Fixed mixed ∧ Fixed dark ∧ Fixed splitC := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro x h y
    simp only [small,mixed,dark,splitC] at h
  · rcases h with rfl|rfl <;> funext j <;> cases j <;> first | exact apBot _ | exact bigAp _
  · rcases h with rfl|rfl|rfl|rfl <;> funext j <;> cases j <;> first | exact apBot _ | exact bigAp _
  · subst x; exact actBot _
  · rcases h with rfl|rfl|rfl <;> funext j <;> cases j <;> first | exact apBot _ | exact bigAp _

def detect (v : D) : D := fun _ => app3 v bot bot .ground
def probe := absD detect

theorem fin : Tags.Fin detect := fun x _ =>
  finAp (finAp (finAp Tags.Boundary.finId (constFin bot)) (constFin bot)) (constFin bot) x .ground
theorem probeGood : Closed probe := closedAbs fin (fun _ _ _ _ _ a => a)
theorem detectCases (x) : detect x = bot ∨ detect x = big := by
  by_cases h : app3 x bot bot .ground
  · exact .inr (funext fun _ => propext ⟨fun _ => trivial,fun _ => h⟩)
  · exact .inl (funext fun _ => propext ⟨h,False.elim⟩)
theorem probeAt {x} (h : Closed x) : ap (ap probe x) bot = detect x := by
  rw [probe,eval fin h]
  rcases detectCases x with a|a <;> rw [a] <;> first | exact apBot _ | exact bigAp _

end F17.BooleanPairing.Signal
