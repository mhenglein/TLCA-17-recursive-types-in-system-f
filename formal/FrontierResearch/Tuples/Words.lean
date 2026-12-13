import FrontierResearch.Binder.Bound

namespace F17.Words
open Pure.Model Square
open Tags (World codes bot cb ap apBot point cp token supply miss privateToken val closedVal closedAp sound)
noncomputable section


abbrev Word := List Nat
abbrev Profile := Word → Prop
abbrev Args := Nat → D
def empty : Args := fun _ => bot
def valid (x : Args) := ∀ i, Closed (x i)
theorem ve : valid empty := fun _ => cb

def below : Word → Word → Prop
  | [], [] => True
  | i::s, j::t => (i = 0 ∨ i = j) ∧ below s t
  | _, _ => False

theorem self (s) : below s s := by
  induction s with
  | nil => exact trivial
  | cons _ _ ih => exact ⟨Or.inr rfl,ih⟩

def up (F : Profile) := ∀ ⦃s t⦄, below s t → F s → F t
def usable (W : World) (s : Word) := ∀ i ∈ s, W i

def read : Word → D → Args → D
  | [], p, _ => p
  | i::s, p, x => read s (obs p i (x s.length)) x

theorem readBot (s x) : read s bot x = bot := by
  induction s <;> simp_all [read,obs]
theorem readJoin (s x p q) :
    read s (joinD p q) x = joinD (read s p x) (read s q x) := by
  induction s generalizing p q <;> simp_all [read,obs,combine]

def req : Nat → List Tok
  | 0 => []
  | i+1 => [token i]
def spike : Word → Tok
  | [] => .ground
  | i::s => .arr (req i) (.arr [] (spike s))

theorem fits (i j) : Fits (codes.get j) (req i) ↔ i = 0 ∨ i = j := by
  cases i with
  | zero => simp [req,Fits]
  | succ i =>
    constructor
    · intro h; exact Or.inr (privateToken (h _ (by simp [req]))).symm
    · rintro (h|rfl)
      · contradiction
      · simp only [req,Fits,List.mem_singleton]
        intro a h; subst a; exact Ent.refl

theorem observe {s t : Word} (h : s.length = t.length) {x} (hx : valid x) :
    read t (point (spike s)) x .ground ↔ below s t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [read,spike,point,Ent.refl,below]
  | cons i s ih =>
    cases t with
    | nil => simp at h
    | cons j t =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rw [read,spike,obs,below]
      by_cases e : Fits (codes.get j) (req i)
      · rw [supply _ _ (codes.valid _) e,supply _ _ (hx _) (by simp [Fits]),ih h]
        exact (and_iff_right ((fits i j).mp e)).symm
      · rw [miss _ _ (codes.valid _) e,apBot,readBot]
        exact ⟨False.elim,fun u => e ((fits i j).mpr u.1)⟩

theorem force (s) {p} (hp : Closed p) (h : read s p empty .ground) : p (spike s) := by
  induction s generalizing p with
  | nil => exact h
  | cons i s ih =>
    obtain ⟨vs,⟨us,m,t⟩,b⟩ := ih (p := obs p i bot) (closedAp (closedAp hp _) _) h
    refine hp (Ent.arrow (a := .arr us (.arr vs (spike s))) (b := spike (i::s)) ?_
      (Ent.arrow (a := .arr vs (spike s)) (b := .arr [] (spike s))
        (fun v hv => False.elim (b v hv)) Ent.refl)) m
    intro v hv
    cases i with
    | zero => exact False.elim (t v hv)
    | succ i => exact ⟨token i,by simp [dom,spike,req],t v hv⟩

def rep (n : Nat) (F : Profile) : D := fun a =>
  ∃ s : Word, s.length = n ∧ F s ∧ Ent (spike s) a

theorem cr (n F) : Closed (rep n F) := by
  rintro a b e ⟨s,l,p,m⟩; exact ⟨s,l,p,m.trans e⟩

theorem contained {n F p} (hp : Closed p)
    (h : ∀ s : Word, s.length = n → F s → read s p empty .ground) : subsetD (rep n F) p := by
  rintro a ⟨s,l,f,e⟩; exact hp e (force s hp (h s l f))

theorem unionRead (t : Word) (x : Args) (p : Word → D) (a) :
    read t (fun v => ∃ s, p s v) x a ↔ ∃ s, read t (p s) x a := by
  induction t generalizing p with
  | nil => rfl
  | cons i t ih =>
    have e : obs (fun v => ∃ s, p s v) i (x t.length) =
        fun v => ∃ s, obs (p s) i (x t.length) v := by
      funext v; apply propext
      constructor
      · rintro ⟨us,⟨vs,⟨s,h⟩,m⟩,g⟩; exact ⟨s,us,⟨vs,h,m⟩,g⟩
      · rintro ⟨s,us,⟨vs,h,m⟩,g⟩; exact ⟨us,⟨vs,⟨s,h⟩,m⟩,g⟩
    rw [read,e,ih]; rfl

theorem realize {n F} (hf : up F) (t : Word) (l : t.length = n) {x} (hx : valid x) :
    read t (rep n F) x .ground ↔ F t := by
  let p : Word → D := fun s v => s.length = n ∧ F s ∧ Ent (spike s) v
  have g (s) (e : s.length = n) (f : F s) : p s = point (spike s) := by
    funext a; exact propext ⟨fun h => h.2.2,fun h => ⟨e,f,h⟩⟩
  apply Iff.trans (unionRead t x p .ground)
  constructor
  · rintro ⟨s,h⟩
    by_cases k : s.length = n ∧ F s
    · rw [g s k.1 k.2] at h
      exact hf ((observe (k.1.trans l.symm) hx).mp h) k.2
    · have m : p s = bot := funext fun _ => propext
        ⟨fun z => k ⟨z.1,z.2.1⟩,False.elim⟩
      rw [m,readBot] at h
      exact False.elim h
  · intro f; refine ⟨t,?_⟩
    rw [g t l f]
    exact (observe rfl hx).mpr (self t)

end
end F17.Words
