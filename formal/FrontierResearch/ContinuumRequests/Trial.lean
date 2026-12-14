import FrontierResearch.ContinuumRequests.Handler

/-! One alarm per graph. The test only consumes the signalled
coordinate. No graph combines information from multiple slots. -/
namespace F17.ContinuumRequests
open Pure.Model FiniteSpecialisation.Relative
open Diagonal (code key hit vv validVV)
open Tags (bot cb cp ap absD closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Classical

def ask (r : Index) (x : D) :=
  ap (ap (ap (ap x (code vv)) bot) (constant (source r) (.flag r))) bot
def listen (x : Row) (r : Index) := ask r (x (.flag r)) (key tgt)

def response (s : Palette) (x : D) : Slot → D
  | .main => bot
  | .bit r => paint s r
  | .flag r => fun u => ask r x (key tgt) ∧ code alarm u

def test (c : Ty) (s : Palette) (j : Slot) (t x : D) : D :=
  fun u => t (key c) ∧ response s x j u
def trial (c : Ty) (s : Palette) : Row := fun j => absD (fun t => absD (test c s j t))

theorem support (s j) {x} (g : Tags.Fin x) :
    Tags.Fin (fun y => response s (x y) j) := by
  cases j with
  | main => exact constFin _
  | bit => exact constFin _
  | flag r =>
    have h : Tags.Fin (fun y => ask r (x y)) :=
      finAp (finAp (finAp (finAp g (constFin _)) (constFin _)) (constFin _)) (constFin _)
    rintro y u ⟨v,k⟩
    obtain ⟨l,e,f⟩ := h y _ v
    exact ⟨l,e,fun z a => ⟨f z a,k⟩⟩

theorem joint (c s j) {t x} (f : Tags.Fin t) (g : Tags.Fin x) :
    Tags.Fin (fun y => test c s j (t y) (x y)) :=
  fun y u => both (f y _) (support s j g y u)

theorem first (c s j) : Tags.Fin (fun t => absD (test c s j t)) :=
  fun t u => joint c s j finId (constFin (hull (dom u))) t (cod u)
theorem second (c s j t) : Tags.Fin (test c s j t) :=
  joint c s j (constFin t) finId

theorem responseClosed (s x j) : Closed (response s x j) := by
  cases j with
  | main => exact cb
  | bit =>
    simp only [response,paint]; split <;> exact cp _
  | flag => exact fun _ _ e h => ⟨h.1,cp _ e h.2⟩

theorem goodTrial (c s) : good (trial c s) :=
  fun j => closedAbs (first _ _ _) fun _ _ => closedAbs (second _ _ _ _)
    fun x _ _ _ e h => ⟨h.1,responseClosed _ x j e h.2⟩

theorem observe (c s i) {x} (g : good x) :
    act (act (trial c s) (diag (code i))) x =
      if i = c then signal s (listen x) else diag bot := by
  funext j
  simp only [act,trial,diag]
  rw [eval (first _ _ _) (show Closed (code i) from cp _),eval (second _ _ _ _) (g j)]
  funext u
  by_cases v : i = c
  · subst i
    simp only [test,hit,if_true,true_and]
    cases j with
    | main => rfl
    | bit => rfl
    | flag r =>
      by_cases h : listen x r
      · simp only [signal,if_pos h,response]; exact propext ⟨And.right,fun k => ⟨h,k⟩⟩
      · simp only [signal,if_neg h,response]; exact propext
          ⟨fun k => False.elim (h k.1),fun b => False.elim b⟩
  simp [test,v,bot,diag]

def options (q : Can) := q = top ∨
  ∃ s j, contains j s ∧ q = menu s j
def small (W : Policy) (c : Ty) (s : Palette) : Policy :=
  fun i q => W i q ∧ (i = c → q ≠ full s)

variable {W : Policy} {n c : Ty} {s : Palette}

theorem succeeds (p : ∀ q, W c q → options q) (a : free (small W c s)) :
    holds (small W c s) (T n) initial (trial c s) := by
  intro i _ q v x g h
  rw [observe _ _ _ g]
  split
  next eq =>
    subst i
    rcases p _ v.1 with rfl|⟨k,j,b,rfl⟩
    · trivial
    refine Or.inr (.inr (.inr ⟨s,listen x,?_,rfl⟩))
    by_cases e : s = k
    · subst k
      right
      intro all
      apply v.2 rfl
      have sub : contains s j := by
        intro r m
        have u := h vv validVV top (a.1 _) _ goodBot (basic _ _ _)
          _ (goodConst (goodFlag src r)) (by
            intro y cy _
            rw [value _ cy]
            exact Or.inr (.inl ⟨r,m,rfl⟩))
          _ goodBot (basic _ _ _)
        exact sees u (all r m)
      have e : j = s := funext fun r => propext ⟨b r,sub r⟩
      rw [e]; rfl
    exact .inl e
  exact q.base

theorem lights (r) : listen handler r := by
  have eq := invoke vv goodBot (goodConst (goodFlag src r)) goodBot
  rw [value _ goodBot,changes (by decide : src ≠ alarm)] at eq
  exact (show act (act (act (act handler (diag (code vv))) (diag bot))
    (constant (source r))) (diag bot) (.flag r) (key tgt) from
    eq.symm ▸ (show target r (.flag r) (key tgt) by simp [target,flag]))

theorem fails (o : c.ok 0) (v : W c (full s)) : ¬ holds W (T n) initial (trial c s) := by
  intro h
  have y := h c o _ v handler goodHandler (passes (n := n))
  rw [observe _ _ _ goodHandler,if_pos rfl] at y
  exact silent (fun i _ => lights i) y

end F17.ContinuumRequests
