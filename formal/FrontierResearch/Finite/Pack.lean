import FrontierResearch.Finite.Transfer

/-! Build the answer code from a tuple of semantic arguments.
Only a finite amount of each argument is inspected. -/
namespace F17.Finite
open Pure.Model Diagonal
open Tags (ap absD eval cp constFin closedAbs)
open Tags.Boundary (finId)
open Joins (palette)

def cons (x y : D) : D :=
  fun u => ∃ a b, x (key a) ∧ y (key b) ∧ Ent (key (.arr a b)) u

theorem consFin {x y} (h : Tags.Fin x) (g : Tags.Fin y) :
    Tags.Fin (fun t => cons (x t) (y t)) := by
  rintro t u ⟨a,b,i,j,v⟩
  obtain ⟨l,p,f⟩ := both (h t _) (g t _) ⟨i,j⟩
  exact ⟨l,p,fun s w => ⟨a,b,(f s w).1,(f s w).2,v⟩⟩

theorem consClosed (x y) : Closed (cons x y) := by
  rintro a b e ⟨s,t,h,k,v⟩
  exact ⟨s,t,h,k,Ent.trans v e⟩

theorem joinCode (a b) : cons (code a) (code b) = code (.arr a b) := by
  funext x
  simp [cons,code,Tags.point,show ∀ a b, Ent (key a) (key b) ↔ a = b from hit]

/-- Accumulate the prefix in f, then add the fixed last marker. -/
def pack : Nat → (D → D) → D
  | 0, f => f (code vv)
  | d+1, f => absD (fun a => absD (fun _ => pack d (fun t => f (cons a t))))

theorem packFin (d) {y : D → D → D} (p : ∀ a, Tags.Fin (fun x => y x a)) :
    Tags.Fin (fun x => pack d (y x)) := by
  induction d generalizing y with
  | zero => exact p _
  | succ d ih =>
    intro x u
    exact ih (y := fun z t => y z (cons (hull (dom u)) t)) (fun _ => p _) x (cod (cod u))

def positive (f : D → D) :=
  (∀ {g}, Tags.Fin g → Tags.Fin (fun x => f (g x))) ∧ ∀ a, Closed (f a)

theorem leading (a) : positive (cons a) :=
  ⟨fun h => consFin (constFin a) h,consClosed a⟩

theorem next {f} (h : positive f) (a) : positive (fun x => f (cons a x)) :=
  ⟨fun p => h.1 (consFin (constFin a) p),fun _ => h.2 _⟩

theorem outer (d) {f} (p : positive f) :
    Tags.Fin (fun a => absD (fun _ => pack d (fun t => f (cons a t)))) :=
  fun x u => packFin d (y := fun a t => f (cons a t))
    (fun t => p.1 (consFin finId (constFin t))) x (cod u)

theorem packClosed (d) {f} (p : positive f) : Closed (pack d f) := by
  induction d generalizing f with
  | zero => exact p.2 _
  | succ d ih =>
    exact closedAbs (outer d p) (fun a _ => closedAbs (constFin _) (fun _ _ => ih (next p a)))

theorem packAt (d) {f} (p : positive f) (a) {x} (h : Closed x) :
    ap (ap (pack (d+1) f) (code a)) x = pack d (fun t => f (cons (code a) t)) := by
  rw [pack,eval (outer d p) (show Closed (code a) from cp _),eval (constFin _) h]

theorem supplies (d W) {f} (p : positive f) (v : ∀ s, palette.holds (f (code s))) :
    accepts W palette d (pack d f) := by
  induction d generalizing f with
  | zero => exact v _
  | succ d ih =>
    intro a _ _ _ _ h _
    rw [packAt d p a h]
    exact ih (next p _) (fun s => by rw [joinCode]; exact v _)

theorem packRead {k d s} (m : s ∈ words k d) {f} (p : positive f) :
    read Tags.bot s (pack d f) = f (code s) := by
  induction d generalizing s f with
  | zero => simp [words] at m; subst s; rfl
  | succ d ih =>
    obtain ⟨t,_,u,g,rfl⟩ := step.mp m
    rw [read,packAt d p t Tags.cb,ih g (next p _),joinCode]

end F17.Finite
