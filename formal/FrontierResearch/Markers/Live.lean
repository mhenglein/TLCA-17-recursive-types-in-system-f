import FrontierResearch.Markers.Transfer

/-! Reading at a private tag need not preserve nonemptiness for an
arbitrary raw value. For s bottom compare against greatest tags on the
other side. Both tests are instances of the same typing theorem. -/
namespace F17.Markers
open Pure.Model F17.Stream
open Positions (Policy check bit σ big bigClosed call run bottom detect)
open Tags (ap closedAp count bot cb codes)

def left : Nat → D
  | 0 => bot
  | _+1 => big

def cross : Policy Nat :=
  ⟨left,codes.get,includeTag (fun _ => True),
    fun i => by cases i; exact cb; exact bigClosed,
    codes.valid,fun _ => ⟨0,Or.inl rfl,rfl,rfl⟩⟩

def indices : Ty → List Nat
  | .var _ => []
  | .arr _ b => indices b
  | .all b => (count b+1)::indices b

def queries (f : Nat → D) : Ty → List D
  | .var _ => []
  | .arr _ b => big::queries f b
  | .all b => f (count b+1)::queries f b

theorem route (t) : Route t (indices t) (queries codes.get t) := by
  induction t with
  | var => exact .stop _
  | arr _ _ _ h => exact .term bigClosed h
  | all _ h => exact .type _ h

theorem complete (t) : Complete (count t) (indices t) := by
  induction t with
  | var => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | arr _ _ _ h => exact h
  | all b h =>
    intro j hj
    rw [indices,List.mem_cons]
    rw [count] at hj
    by_cases e : j = count b
    · exact Or.inl (by rw [e])
    · exact Or.inr (h j (by omega))

theorem compare {t x y} (p : Shape t) {e : Policy Nat}
    (h : check e t σ x y) (a : ∀ j, j < count t → e.allow (j+1) bit) :
    bit.rel (call x (queries e.left t)) (call y (queries e.right t)) := by
  induction p generalizing x y with
  | var => exact h
  | arr r _ _ ih =>
    exact ih (h big big bigClosed bigClosed (high r e)) a
  | @all t _ ih =>
    have q := h _ _ (a (count t) (Nat.lt_succ_self _))
    rw [fresh] at q
    exact ih q (fun j u => a j (Nat.lt_succ_of_lt u))

theorem sees {t x} (c : Closed x) (h : call x (queries left t) = bot) : x = bot := by
  induction t generalizing x with
  | var => exact h
  | arr a b _ ih | all b ih => exact detect c (ih (closedAp c _) h)

theorem mono {x y : D} (u : ∀ a, x a → y a) (us) (d : call y us = bot) :
    call x us = bot := by
  induction us generalizing x y with
  | nil =>
    change y = bot at d
    subst y
    exact funext fun a => propext ⟨u a,False.elim⟩
  | cons a us ih =>
    exact ih (x := ap x a) (y := ap y a) (fun _ ⟨l,v,w⟩ => ⟨l,u _ v,w⟩) d

theorem live {t z s h} (p : Shape t) (q : Case t t z s h) (v) :
    ¬ full (count t) t bot (cut t (ap (Raw.value s) v)) := by
  intro pair
  have r := compare p pair (fun _ m => Or.inr ⟨m,rfl⟩)
  change bit.rel (call bot (queries codes.get t))
    (call (cut t (ap (Raw.value s) v)) (queries codes.get t)) at r
  have cs : Closed (Raw.value s) := Tags.closedVal _ Raw.valid Raw.valid
  rw [callBot,result (route t) (closedAp cs v),if_pos (complete t)] at r
  have z' := mono (x := ap (Raw.value s) bot) (y := ap (Raw.value s) v)
    (fun _ ⟨us,b,k⟩ => ⟨us,b,fun i m => False.elim (k i m)⟩)
    _ (Iff.mp r rfl)
  have b := compare p (run q.step cross bot bot cb cb (bottom _ _ _))
    (fun _ _ => Or.inr ⟨trivial,rfl⟩)
  exact Raw.live q (sees (t := t) (closedAp cs bot) (Iff.mpr b z'))

end F17.Markers
