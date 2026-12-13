import FrontierResearch.Rows.Read

/-! Pack type tags in every coordinate. The main coordinate returns
the code. Auxiliary coordinate i signals exactly a match with i. -/
namespace F17.Rows
open Pure.Model
open Diagonal (vv code key hit)
open Finite (words step cons consFin joinCode positive)
open Tags (ap absD eval cp cb bot constFin closedAbs)
open Tags.Boundary (finId)

def component : Slot → D → D
  | none, x => x
  | some t, x => fun _ => x (key t)

theorem componentFin (j) {x} (h : Tags.Fin x) :
    Tags.Fin (fun y => component j (x y)) := by
  cases j with
  | none => exact h
  | some t => exact fun a _ => h a (key t)

theorem color (a) : (fun j => component j (code a)) = paint a := by
  funext j; cases j with
  | none => rfl
  | some t =>
    funext u; apply propext
    change code a (key t) ↔ (if t = a then Fibre.hi else bot) u
    rw [hit]; split
    · subst t; exact ⟨fun _ => Square.greatest _,fun _ => rfl⟩
    · exact ⟨fun e => by subst t; contradiction,fun h => False.elim h⟩

def prefixAt (j a) := fun x => component j (cons a x)

theorem prefixPos (j a) : positive (prefixAt j a) := by
  refine ⟨fun h => componentFin _ (consFin (constFin a) h),?_⟩
  intro x; cases j with
  | none => exact Finite.consClosed _ _
  | some => exact fun _ _ _ h => h

def pack : Path → (D → D) → D
  | .stop, f => f (code vv)
  | .arg p, f => absD (fun _ => pack p f)
  | .poly p, f => absD (fun a => absD (fun _ => pack p (fun t => f (cons a t))))

theorem packFin (p) {y : D → D → D} (h : ∀ a, Tags.Fin (fun x => y x a)) :
    Tags.Fin (fun x => pack p (y x)) := by
  induction p generalizing y with
  | stop => exact h _
  | arg p ih => exact fun x u => ih h x (cod u)
  | poly p ih =>
    intro x u
    exact ih (y := fun z t => y z (cons (hull (dom u)) t)) (fun _ => h _) x (cod (cod u))

theorem outer (p) {f} (h : positive f) :
    Tags.Fin (fun a => absD (fun _ => pack p (fun t => f (cons a t)))) :=
  fun x u => packFin p (y := fun a t => f (cons a t))
    (fun t => h.1 (consFin finId (constFin t))) x (cod u)

theorem packClosed (p) {f} (h : positive f) : Closed (pack p f) := by
  induction p generalizing f with
  | stop => exact h.2 _
  | arg p ih => exact closedAbs (constFin _) (fun _ _ => ih h)
  | poly p ih =>
    exact closedAbs (outer p h) (fun a _ => closedAbs (constFin _) (fun _ _ => ih (Finite.next h a)))

theorem packAt (p) {f} (h : positive f) (a) {x} (v : Closed x) :
    ap (ap (pack (.poly p) f) (code a)) x = pack p (fun t => f (cons (code a) t)) := by
  rw [pack,eval (outer p h) (show Closed (code a) from cp _),eval (constFin _) v]

theorem supplies (p W) {f : Slot → D → D} (h : ∀ j, positive (f j))
    (v : ∀ s, palette.holds (fun j => f j (code s))) :
    accepts W palette p (fun j => pack p (f j)) := by
  induction p generalizing f with
  | stop => exact v _
  | arg p ih =>
    intro x c _
    have e : act (fun j => pack (.arg p) (f j)) x = fun j => pack p (f j) :=
      funext fun j => eval (constFin _) (c j)
    rw [e]
    exact ih h v
  | poly p ih =>
    intro a _ _ _ x c _
    have e : act (act (fun j => pack (.poly p) (f j)) (diag (code a))) x =
        fun j => pack p (fun t => f j (cons (code a) t)) := funext fun j => packAt p (h j) _ (c j)
    rw [e]
    exact ih (fun j => Finite.next (h j) _) (fun s => by simp only [joinCode]; exact v _)

theorem packRead {k p s} (m : s ∈ words k (depth p)) {f} (h : positive f) :
    read p s (pack p f) = f (code s) := by
  induction p generalizing s f with
  | stop => simp [depth,words] at m; subst s; rfl
  | arg p ih => rw [read,pack,eval (constFin _) cb,ih m h]
  | poly p ih =>
    obtain ⟨t,_,u,g,rfl⟩ := step.mp m
    rw [read,packAt p h t cb,ih g (Finite.next h _),joinCode]

end F17.Rows
