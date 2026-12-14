import FrontierResearch.ExactResources.Typing
import FrontierResearch.Split

/-! With no free resources a program can only have cost zero.
Acting on a variable at singleton cost exposes the exact bag at
the program's arrow slot. -/
namespace F17.ExactResources
open Cost
open SwappedModels (add front next head tail)

variable {A B R S : Type} [Cost R] [Cost S]


def erase (R S : Type) [Cost R] [Cost S] : Change R S where
  rel _ s := s = 0
  empty _ := Iff.rfl
  sum _ _ s := by
    constructor
    · rintro rfl; exact ⟨0,0,rfl,rfl,addZero _⟩
    rintro ⟨_,_,rfl,rfl,h⟩
    exact h.symm.trans (addZero _)

theorem sendEmpty (f : Change R S) (A : Type) :
    onEnv (send f) (empty A R) = empty A S := funext fun _ => sendNone _

variable (w : Web)
def raw (w : Web) (e : Tm) := val w e (empty _ (Bag w.D)) (empty _ _)

theorem zeroCost {e b r} (v : raw w e b r) : r = 0 := by
  have h := natural w e (erase (Bag w.D) (Bag w.D)) (empty _ _) (empty _ _)
  rw [sendEmpty,sendEmpty] at h
  unfold raw at v
  rw [← h] at v
  obtain ⟨_,_,q⟩ := v
  exact q

theorem independent {e k} (h : Tm.bound k e) {ξ : Env w.L R} {ρ σ}
    (y : ∀ i, i < k → ρ i = σ i) : val w e ξ ρ = val w e ξ σ := by
  induction e generalizing R k with
  | var i => exact y i h
  | app _ _ f g => rw [val,val,f h.1 y,g h.2 y]
  | inst _ _ f => rw [val,val,f h y]
  | gen _ f =>
    rw [val,val]
    apply congrArg
    exact f h (fun i l => congrArg _ (y i l))
  | lam _ _ f =>
    rw [val,val]
    apply congrArg
    apply f h
    rintro (_|i) l
    · rfl
    exact congrArg (liftV _) (y i (by omega))

def step (w : Web) (e : Tm) (x : Value w.D (Bag w.D)) := ap w.tm (raw w e) x
def table (w : Web) (e : Tm) (q : w.D) (l : Bag w.D) : Prop :=
  raw w e (w.tm.code l q) 0

theorem query (e) : step w e (coin w.D) = table w e := by
  funext q l
  apply propext
  constructor
  · rintro ⟨k,i,j,p,h,u⟩
    rw [coinCost] at h
    subst j
    rw [zeroCost w p,zeroAdd] at u
    subst l
    rwa [zeroCost w p] at p
  intro h
  exact ⟨l,0,l,h,(coinCost _ _).mpr rfl,zeroAdd _⟩

theorem inverse {s t e d} (l : Embeds 0 s t e d) (x) :
    step w d (step w e x) = x := by
  let ξ := empty w.L (Bag w.D)
  let ρ := empty w.D (Bag w.D)
  have p := sound w ξ (front x ρ) l.left
  have u (m a) (h : Has 0 [] m a) : val w m ξ (front x ρ) = raw w m :=
    independent w h.bound (by simp)
  rw [val,val,val,u _ _ l.decode,u _ _ l.code] at p
  exact p

theorem law {s t e d} (l : Embeds 0 s t e d) :
    step w d (table w e) = coin w.D := by
  rw [← query,inverse w l]

def init (w : Web) : Assignment w := fun _ => nothing w.D

theorem program {e t} (h : Has 0 [] e t) (m : Policy w) :
    supports (raw w e) (interp m t (init w)) := by
  apply typed h
  · intro i
    have r : present (noneV w.L (Bag w.D)) = nothing w.L := by
      funext a; simp [present,noneV,nothing]
    rw [empty,r]
    exact m.all _
  intro i a v; simp at v

theorem transfer {e t s} (h : Has 0 [] e (.arr s t)) (m : Policy w) {q l}
    (a : table w e q l) (b : fits (interp m s (init w)) l) : interp m t (init w) q := by
  have v := program w h m _ _ a
  rw [interp,w.tm.left,w.tm.right] at v
  exact v b

end F17.ExactResources
