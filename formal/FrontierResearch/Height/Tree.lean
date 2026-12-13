import FrontierResearch.Halving.Pack

/-! The marker and the branch field use two fixed semantic projections.
They do not require those tags in the chosen typing world. -/
namespace F17.Height
open Pure.Model Tags
open Tags.Boundary (finId)
open Square (obs)

def sub (x y : D) := ∀ a, x a → y a

theorem sub.refl (v) : sub v v := fun _ h => h

theorem sub.trans {x y z} (h : sub x y) (k : sub y z) : sub x z :=
  fun _ a => k _ (h _ a)

theorem sub.app {x y u v} (h : sub x y) (k : sub u v) : sub (ap x u) (ap y v) := by
  rintro a ⟨us,g,f⟩
  exact ⟨us,h _ g,fun i m => k _ (f i m)⟩

theorem sub.look {x y} (h : sub x y) (i b) : sub (obs x i b) (obs y i b) :=
  (h.app (.refl _)).app (.refl _)

def see (z : Codes) (p : D) (i : Nat) (b : D) := ap (ap p (z.get i)) b

theorem sub.seeAt {x y} (h : sub x y) (z i b) : sub (see z x i b) (see z y i b) :=
  (h.app (.refl _)).app (.refl _)

def node (p : D) := Halving.pack Fibre.hi p
def marked (y : D) := obs y 1 bot .ground
def field (y : D) := obs y 2 bot

theorem mark (p) : marked (node p) := by
  unfold marked node
  rw [Halving.readPack _ _ _ cb,if_pos rfl]
  exact Ent.refl

theorem project (p) : field (node p) = p := by
  unfold field node
  rw [Halving.readPack _ _ _ cb,if_neg (by decide : 2 ≠ 1),if_pos rfl]

def edge (z : Codes) (W : World) (u v : D) : Prop :=
  marked v ∧ ∃ i, W i ∧ ∃ b, Closed b ∧ sub u (see z (field v) i b)

variable {z : Codes} {W : World} {x y : D}

theorem smaller (h : sub x y) (a : Acc (edge z W) y) : Acc (edge z W) x := by
  refine .intro _ ?_
  rintro u ⟨s,i,w,b,g,r⟩
  exact a.inv ⟨h.look _ _ _ s,i,w,b,g,r.trans ((h.look _ _).seeAt _ _ _)⟩

theorem bottom : Acc (edge z W) bot := by
  refine .intro _ ?_
  intro u e
  have m := e.1
  simp [marked,obs,apBot,bot] at m

def trees (z : Codes) (W : World) : Can := ⟨Acc (edge z W),bottom⟩

theorem build {p} (h : ∀ i, W i → ∀ b, Closed b → Acc (edge z W) (see z p i b)) :
    Acc (edge z W) (node p) := by
  refine .intro _ ?_
  rintro u ⟨_,i,w,b,g,r⟩
  rw [project] at r
  exact smaller r (h i w b g)

end F17.Height
