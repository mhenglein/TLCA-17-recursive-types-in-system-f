import FrontierResearch.Lattice.Relation

namespace F17.Square
open Pure.Model Tags
noncomputable section


open Classical in
def bit (p : D) : Nat := if p .ground then 1 else 0

theorem bitOne {p} : bit p = 1 ↔ p .ground := by simp [bit]
theorem bitZero {p} : bit p = 0 ↔ ¬ p .ground := by simp [bit]
@[simp] theorem bz : bit bot = 0 := bitZero.mpr id
@[simp] theorem bt : bit (point .ground) = 1 := bitOne.mpr Ent.refl
theorem bound (p) : bit p ≤ 1 := by unfold bit; split <;> omega

def balance (p : Row) := bit (p .a) + bit (p .b) = bit (p .c) + bit (p .d)
def answers : Assignment := fun _ => ⟨balance,rfl⟩
def full : World := fun i => i ≤ 2
def part (i : Nat) : World := fun j => j = 0 ∨ j = i
def obs (p : D) (i : Nat) (u : D) := ap (ap p (codes.get i)) u
def atTag (p : Row) (i : Nat) (x : Row) : Row := fun j => obs (p j) i (x j)
def related (W : World) (p : Row) :=
  ∀ i, W i → ∀ x : Row, good x → balance (atTag p i x)
def callback (W : World) (k : Row) :=
  ∀ p, good p → related W p → balance (act k p)

def total : Can := ⟨fun _ => True,trivial⟩

theorem poly {M : Policy} (W : World) (all : ∀ i, W i → M i total)
    (only : ∀ i c, M i c → W i) (t σ p) :
    holds M (P t) σ p ↔ ∀ i, W i → ∀ x, good x → holds M t σ (atTag p i x) := by
  constructor
  · intro h i hi x hx
    have r := h i total (all i hi) x hx trivial
    rw [weaken] at r
    exact r
  · intro h i c hi x hx _
    rw [weaken]
    exact h i (only i c hi) x hx

theorem polyAny (W t σ p) :
    holds (anyAt W) (P t) σ p ↔ ∀ i, W i → ∀ x, good x → holds (anyAt W) t σ (atTag p i x) :=
  poly W (fun _ h => h) (fun _ _ h => h) t σ p

theorem stable {p W} (h : related W p) {i} (hi : W i) (j) (u) (hu : Closed u) :
    bit (obs (p j) i u) = bit (obs (p j) i bot) := by
  have e := h i hi (diag bot) (fun _ => cb)
  have step (v w y z) (hv : Closed v) (hw : Closed w) (hy : Closed y) (hz : Closed z) :=
    h i hi (row v w y z) (by intro l; cases l <;> assumption)
  simp only [balance,atTag,diag] at e
  cases j
  · have g := step u bot bot bot hu cb cb cb
    simp only [balance,atTag,row] at g; omega
  · have g := step bot u bot bot cb hu cb cb
    simp only [balance,atTag,row] at g; omega
  · have g := step bot bot u bot cb cb hu cb
    simp only [balance,atTag,row] at g; omega
  · have g := step bot bot bot u cb cb cb hu
    simp only [balance,atTag,row] at g; omega

def subsetD (x y : D) := ∀ a, x a → y a
theorem monoArg {p q : D} (h : subsetD p q) (k : D) : bit (ap k p) ≤ bit (ap k q) := by
  by_cases e : ap k p .ground
  · obtain ⟨us,m,f⟩ := e
    rw [(bitOne (p := ap k q)).mpr ⟨us,m,fun u a => h _ (f u a)⟩]
    exact bound _
  · rw [bitZero.mpr e]; omega

def pulse (n : Nat) := point (.arr [token n] (.arr [] .ground))
def joinD (p q : D) : D := fun a => p a ∨ q a
theorem cj {p q} (h : Closed p) (g : Closed q) : Closed (joinD p q) :=
  fun _ _ e m => Or.imp (h e) (g e) m

def chart (W : World) (p : D) (f : Nat → Nat) :=
  Closed p ∧ ∀ i, W i → ∀ u, Closed u → bit (obs p i u) = f i
def delta (n i : Nat) : Nat := if i = n+1 then 1 else 0
variable {W : World}

theorem flat : chart W bot (fun _ => 0) :=
  ⟨cb,by intros; simp [obs]⟩
theorem high : chart W (point .ground) (fun _ => 1) := by
  have e : point .ground = point (.arr [] .ground) := by
    funext b; apply propext
    exact ⟨fun h => Ent.trans (Ent.arrow (a := .arr [] .ground) (b := .ground) (by simp [dom]) Ent.refl) h,
      fun h => Ent.trans (Ent.arrow (a := .ground) (b := .arr [] .ground) (by simp [dom]) Ent.refl) h⟩
  have g (x) (hx : Closed x) : ap (point .ground) x = point .ground :=
    (congrArg (fun y => ap y x) e).trans (supply _ _ hx (by simp [Fits]))
  refine ⟨cp _,?_⟩
  intro i _ u hu
  rw [obs,g _ (codes.valid i),g _ hu,bt]

theorem spike (n) : chart W (pulse n) (delta n) := by
  refine ⟨cp _,?_⟩
  intro i _ u hu
  by_cases e : i = n+1
  · subst i
    have m : Fits (codes.get (n+1)) [token n] := by
      simp only [Fits,List.mem_singleton]; intro a h; subst a; exact Ent.refl
    rw [obs,pulse,supply _ _ (codes.valid _) m,supply _ _ hu (by simp [Fits]),bt]
    simp [delta]
  · have m : ¬ Fits (codes.get i) [token n] :=
      fun h => e (privateToken (h _ (by simp)))
    rw [obs,pulse,miss _ _ (codes.valid _) m,apBot,bz]
    simp [delta,e]

theorem combine (p q x : D) : ap (joinD p q) x = joinD (ap p x) (ap q x) := by
  funext a; apply propext
  constructor
  · rintro ⟨us,h|h,m⟩
    · exact Or.inl ⟨us,h,m⟩
    · exact Or.inr ⟨us,h,m⟩
  · rintro (⟨us,h,m⟩|⟨us,h,m⟩)
    · exact ⟨us,Or.inl h,m⟩
    · exact ⟨us,Or.inr h,m⟩

theorem obsJoin (p q i u) :
    bit (obs (joinD p q) i u) = max (bit (obs p i u)) (bit (obs q i u)) := by
  unfold obs
  rw [combine,combine]
  by_cases h : ap (ap p (codes.get i)) u .ground <;>
    by_cases g : ap (ap q (codes.get i)) u .ground <;> simp [bit,joinD,h,g]

def bothTags := joinD (pulse 0) (pulse 1)
theorem paired : chart W bothTags (fun i => delta 0 i + delta 1 i) := by
  refine ⟨cj (cp _) (cp _),?_⟩
  intro i hi u hu
  rw [bothTags,obsJoin,(spike (W := W) 0).2 i hi u hu,(spike (W := W) 1).2 i hi u hu]
  simp only [delta]; split <;> split <;> omega

end
end F17.Square
