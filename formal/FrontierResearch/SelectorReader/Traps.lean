import FrontierResearch.SelectorReader.Literals

/-! Two tests of the result type use distinct closed type arguments at
its first universal. A legal input cannot supply both arguments. -/
namespace F17.SelectorReader
open Pure.Model
open Tags (Can ap bot cb cp point extendAt)

structure Keys (n : Ty) where
  a : Ty
  b : Ty
  okA : a.ok 0
  okB : b.ok 0
  freeA : Free a
  freeB : Free b
  neA : a ≠ n
  neB : b ≠ n
  diff : a ≠ b

theorem keys (n) : Nonempty (Keys n) := by
  obtain ⟨a,o,e,f⟩ := spare n
  obtain ⟨b,p,h⟩ := ProperSubtree.spare [a,n,I,B]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact ⟨a,b,o,p,f,h.2.2,e,h.2.1,Ne.symm h.1⟩

def signal := Tok.arr [key I] .ground
theorem exposed : Visible signal :=
  .next (tagLegal I) (by intro a v; simp at v; subst a; exact Ent.refl) .stop

def trap (t : Ty) : Ty → Tok
  | .var _ => signal
  | .arr _ v => .arr [] (trap t v)
  | .all v => .arr [key t] (trap t v)

theorem noHighTrap (t n) : ¬ Ent (trap t n) .ground := by
  induction n with
  | var i =>
    intro h
    obtain ⟨_,v,_⟩ := (view h).1 (key I) (by simp [trap,signal,dom])
    simp [dom] at v
  | arr _ v _ p => exact fun h => p (view h).2
  | all v p => exact fun h => p (view h).2

theorem cleanTrap (t n) : Clean (point (trap t n)) := by
  intro s h
  cases n with
  | var i =>
    have j : Ent (challenge s) (key I) := (Diagonal.parts h).1
    obtain ⟨v,u,e⟩ := (view j).1 .ground (by simp [dom,challenge])
    simp [dom,key] at u
    exact fails I (u ▸ e)
  | arr _ v => exact noHighTrap t v (view h).2
  | all v => exact noHighTrap t v (view h).2

theorem noCommon {s t : Ty} (e : s ≠ t) {n : Ty} (o : n.ok 0)
    (a) (z : Visible a) (l : Ent (trap s n) a) (r : Ent (trap t n) a) : False := by
  induction n generalizing a with
  | var i => exact Nat.not_lt_zero i o
  | arr u v _ p =>
    cases z with
    | stop => exact noHighTrap _ _ l
    | next _ _ y => exact p o.2 _ y (view l).2 (view r).2
  | all b _ =>
    cases z with
    | stop => exact noHighTrap _ _ l
    | @next us v x d m _ =>
      have k (i) (h : Ent (trap i (.all b)) (.arr us v)) : x (key i) :=
        extend d.1 m ((view h).1 (key i) (by simp [trap,dom]))
      exact e (unique d (k s l) (k t r))

theorem separate {n} (k : Keys n) (o : n.ok 0) {x}
    (l : below x (point (trap k.a n))) (r : below x (point (trap k.b n))) :
    below x bot :=
  fun a z h => noCommon k.diff o a z (l a z h) (r a z h)

theorem rejectTrap {W t} (o : Ty.ok 0 t) (v : W t small) (n) {f}
    (p : holds W n initial f) : ¬ f (trap t n) := by
  intro u
  induction n generalizing f with
  | var i => exact p signal exposed u
  | arr a b _ h =>
    exact h (p bot cb (basic _ _ _)) ⟨[],u,by simp [Fits]⟩
  | all b h =>
    have a := p t o small v
    rw [show extendAt 0 small initial = initial by funext i; cases i <;> rfl] at a
    exact h a ⟨[key t],u,by intro x y; simp at y; subst x; exact Ent.refl⟩

def after {n} (k : Keys n) (w : D) : Policy :=
  fun t q => policy t q ∧ (t = n → q.holds w ∨
    q.holds (point (trap k.a n)) ∨ q.holds (point (trap k.b n)))

theorem admitted {n t q w} {k : Keys n} (d : Free t) (e : t ≠ n) (g : Good q.holds) :
    after k w t q := ⟨outside d g,fun h => False.elim (e h)⟩

theorem afterSound {n} (k : Keys n) (w) : Sound (after k w) :=
  ⟨fun _ _ h => h.1.1,⟨_,k.okA,small,admitted k.freeA k.neA smallGood⟩⟩

end F17.SelectorReader
