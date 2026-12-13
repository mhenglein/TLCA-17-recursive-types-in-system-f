import FrontierResearch.PositiveEncoding.Children

/-! A test for *any* possible C021 successor on this N. If two particular
handlers respond to s upper, either s bottom is empty or s upper and
s bottom agree everywhere. Both are impossible. Use five entries of Six.Row.
The sixth entry is unused. The default choice still allows every candidate. -/
namespace F17.PositiveEncoding.Signal
open Pure.Model F17.Stream Six
open Tags (ap bot cb apBot val closedAp closedVal)
open Positions (big bigClosed)

def answer : Can :=
  ⟨fun v => v .a = bot ∨ v .b = bot ∨ v .c = bot ∨ v .d = v .e, Or.inl rfl⟩

def tags (t : D) := row big big big t t bot
def allow (t : D) (u : Row) (c : Can) :=
  u = diag bot ∨ (u = tags t ∧ c = answer)

def check (t : D) : Ty → Assignment → Row → Prop
  | .var i, σ, v => (σ i).holds v
  | .arr a b, σ, v => ∀ x, good x → check t a σ x → check t b σ (act v x)
  | .all b, σ, v => ∀ u c, allow t u c → check t b (extendAt 0 c σ) (act v u)

theorem bottom (t a σ) : check t a σ (diag bot) := by
  induction a generalizing σ with
  | var i => exact (σ i).base
  | arr _ _ _ ih => intro x _ _; rw [actBot]; exact ih _
  | all _ ih => intro u c _; rw [actBot]; exact ih _

def meaning (t : D) (a : Ty) (σ : Assignment) : Can := ⟨check t a σ,bottom t a σ⟩

theorem weaken (t a k c σ) :
    check t (Ty.liftAt k a) (extendAt k c σ) = check t a σ := by
  induction a generalizing k σ with
  | var i =>
    funext f; simp only [Ty.liftAt,check,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr _ _ ha hb => funext f; simp only [Ty.liftAt,check,ha,hb]
  | all _ ih => funext f; simp only [Ty.liftAt,check,← Six.next,ih]

theorem subst (t a k u σ) :
    check t (Ty.put k u a) σ = check t a (extendAt k (meaning t u σ) σ) := by
  induction a generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,check,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,check,extendAt,meaning]
      · simp [Ty.put,check,extendAt,h,e]
  | arr _ _ ha hb => funext f; simp only [Ty.put,check,ha,hb]
  | all _ ih =>
    have w (q) : meaning t (u.liftAt 0) (extendAt 0 q σ) = meaning t u σ := by
      unfold meaning; congr 1; exact weaken _ _ _ _ _
    funext f; simp only [Ty.put,check,ih,w,Six.next]

/-- As in Six.typing, but type arguments may now differ by coordinate. -/
theorem typing {n Γ m a} (h : Has n Γ m a) {t} (ct : Closed t)
    {ξ ρ : Slot → Env} {σ : Assignment} (g : ∀ j, Valid (ξ j)) (r : ∀ j, Valid (ρ j))
    (l : ∀ i, allow t (fun j => ξ j i) (σ i))
    (p : ∀ i b, Γ[i]? = some b → check t b σ (fun j => ρ j i)) :
    check t a σ (fun j => val m (ξ j) (ρ j)) := by
  induction h generalizing ξ ρ σ with
  | var h => exact p _ _ h
  | app _ hx hf ih => exact hf g r l p _ (fun j => closedVal _ (g j) (r j)) (ih g r l p)
  | @lam n Γ a b m _ _ ih =>
    intro x hx q
    have e : act (fun j => val (.lam a m) (ξ j) (ρ j)) x =
        fun j => val m (ξ j) (push (x j) (ρ j)) := by
      funext j; exact Tags.eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) (hx j)
    rw [e]
    apply ih g (fun j => (r j).pushD (hx j)) l
    intro i b hi
    cases i with
    | zero => simp at hi; subst b; exact q
    | succ j => exact p _ _ hi
  | @inst n Γ f a b hf _ ih =>
    have ok : allow t (fun j => Tags.tag a (ξ j)) (meaning t a σ) := by
      cases a with
      | var i =>
        have e : meaning t (.var i) σ = σ i := by
          unfold meaning; cases h : σ i; simp only [check,h]
        rw [e]; exact l i
      | _ => exact Or.inl rfl
    rw [subst]; exact ih g r l p _ _ ok
  | @gen n Γ m b _ ih =>
    intro u c hu
    have goodU : good u := by
      rcases hu with rfl|⟨rfl,rfl⟩
      · exact fun _ => cb
      · intro j; cases j <;> first | exact cb | exact bigClosed | exact ct
    have e : act (fun j => val (.gen m) (ξ j) (ρ j)) u =
        fun j => val m (push (u j) (ξ j)) (ρ j) := by
      funext j; exact Tags.eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) (goodU j)
    rw [e]
    apply ih (fun j => (g j).pushD (goodU j)) r
    · intro i; cases i with
      | zero => exact hu
      | succ i => exact l i
    · intro i a hi
      rw [List.getElem?_map] at hi
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hi
      rw [weaken]; exact p _ _ hb

def codes : Can := ⟨fun v => v .a = v .b ∧ simple (v .a), ⟨rfl,Or.inl rfl⟩⟩

theorem readWords {t σ w} (h : check t W σ w) :
    inspect (w .a) = inspect (w .b) ∧ simple (inspect (w .a)) := by
  have f : check t endo (extendAt 0 codes σ) (diag reset) := by
    intro x cx _
    change ap reset (x .a) = ap reset (x .b) ∧ simple (ap reset (x .a))
    rw [reset,Tags.eval (Tags.constFin _) (cx .a),Tags.eval (Tags.constFin _) (cx .b)]
    exact ⟨rfl,Or.inr ⟨0,rfl⟩⟩
  have g : check t endo (extendAt 0 codes σ) (diag Numerals.step) := by
    intro x _ q
    rcases show codes.holds x from q with ⟨e,u⟩
    change ap Numerals.step (x .a) = ap Numerals.step (x .b) ∧ simple (ap Numerals.step (x .a))
    exact ⟨congrArg (ap Numerals.step) e,simpleStep u⟩
  exact h (diag bot) codes (Or.inl rfl) _ (fun _ => resetClosed) f
    _ (fun _ => Numerals.stepClosed) g (diag start) (fun _ => Tags.cp _)
    (show codes.holds (diag start) from ⟨rfl,Or.inr ⟨0,rfl⟩⟩)

def handlers (i j k) := row (handler i) (handler j) big k k bot

theorem handlersPass {t i j} (ct : Closed t) (different : i ≠ j) (k) : check t K (extendAt 0 answer equality) (handlers i j k) := by
  intro u c hu r cr _ d cd hd x cx hx
  have cu : good u := by
    rcases hu with rfl|⟨rfl,rfl⟩
    · exact fun _ => cb
    · intro l; cases l <;> first | exact cb | exact ct | exact bigClosed
  obtain ⟨e,s⟩ := readWords (hd x cx hx)
  change send (handler i) (u .a) (r .a) (d .a) (x .a) = bot ∨
    send (handler j) (u .b) (r .b) (d .b) (x .b) = bot ∨ _
  by_cases a : send (handler i) (u .a) (r .a) (d .a) (x .a) = bot
  · exact Or.inl a
  right; left
  apply Classical.byContradiction
  intro b
  have p := (accepted i (cu .a) (cr .a) (cd .a) (cx .a)).mp a
  have q := (accepted j (cu .b) (cr .b) (cd .b) (cx .b)).mp b
  change inspect (ap (d .a) (x .a)) = inspect (ap (d .b) (x .b)) at e
  unfold accepts at p q
  rw [← e] at q
  rcases s with h|⟨n,h⟩
  · change inspect (ap (d .a) (x .a)) = bot at h
    rw [h] at p; contradiction
  · change inspect (ap (d .a) (x .a)) = Tags.point (Tags.token n) at h
    rw [h] at p q
    exact different (Nat.succ.inj ((Tags.unique p).symm.trans (Tags.unique q)))

theorem sameValue {x y} (cx : Closed x) (cy : Closed y)
    (p : ∀ t, Closed t → ap x t = ap y t) : x = y := by
  rw [← Tags.eta cx, ← Tags.eta cy]
  exact Tags.absEq p

def signal (s) := ap (Positions.read (ap (Raw.value s) upper)) big

theorem atMostOne {s z h} (q : Case N N z s h) {i j}
    (p : ap (signal s) (handler i) ≠ bot) (r : ap (signal s) (handler j) ≠ bot) : i = j := by
  apply Classical.byContradiction
  intro different
  have cs : Closed (Raw.value s) := closedVal _ Raw.valid Raw.valid
  have neq : upper ≠ bot := by
    intro e
    have a : Positions.read upper = big := Positions.back _
    rw [e,Positions.read,apBot] at a
    exact show bot .ground from a.symm ▸ (show big .ground from trivial)
  apply neq
  apply Raw.inject q upperClosed cb
  apply sameValue (closedAp cs _) (closedAp cs _)
  intro t ct
  apply sameValue (closedAp (closedAp cs _) _) (closedAp (closedAp cs _) _)
  intro b cb₁
  apply sameValue (closedAp (closedAp (closedAp cs _) _) _) (closedAp (closedAp (closedAp cs _) _) _)
  intro k ck
  let xs := row upper upper bot upper bot bot
  have goodX : good xs := by intro l; cases l <;> first | exact upperClosed | exact cb
  have inputs : check t N equality xs := by
    intro u c allowU
    rcases allowU with rfl|⟨rfl,rfl⟩
    · have eq : act xs (diag bot) = diag bot := by
        funext l; cases l <;> simp only [act,xs,row,diag,upper,Positions.off,apBot]
      rw [eq]; exact bottom _ _ _
    · intro b _ _ k _ _
      right; right; left
      change ap (ap (ap bot big) _) _ = bot
      rw [apBot,apBot,apBot]
  have f : check t (.arr N N) equality (diag (Raw.value s)) :=
    typing q.step ct (ξ := fun _ => Raw.empty) (ρ := fun _ => Raw.empty)
      (fun _ => Raw.valid) (fun _ => Raw.valid) (fun _ => Or.inl rfl) (fun _ _ e => by simp at e)
  let bs := row big big big b b bot
  have goodB : good bs := by intro l; cases l <;> first | exact cb | exact cb₁ | exact bigClosed
  have goodK : good (handlers i j k) := by
    intro l; cases l <;> first | exact cb | exact ck | exact bigClosed | exact handlerClosed _
  have result := f _ goodX inputs (tags t) answer (Or.inr ⟨rfl,rfl⟩)
    bs goodB (show answer.holds bs from Or.inr (Or.inr (Or.inr rfl)))
    _ goodK (handlersPass ct different k)
  rcases result with e|e|e|e
  · exact False.elim (p e)
  · exact False.elim (r e)
  · exact False.elim (Raw.live q (Positions.detect (closedAp cs _)
      (Positions.detect (closedAp (closedAp cs _) _)
        (Positions.detect (closedAp (closedAp (closedAp cs _) _) _) e))))
  · exact e

end F17.PositiveEncoding.Signal
