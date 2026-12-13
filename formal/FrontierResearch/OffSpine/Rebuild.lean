import FrontierResearch.OffSpine.Input

/-! Reconstruct a polymorphic upper bound from its symbolic child.
The bound also dominates at raw arguments below several legal codes. -/
namespace F17.OffSpine.Transfer
open Pure.Model Arrays
open Diagonal (key code)
open Tags (ap absD closedAbs closedAp constFin cp eval)
open Rows (Below apBelow same)
open Fibre (hi)

def meet (k : List Ty) (x : Ty → D) (t : D) : D :=
  fun u => ∀ a ∈ k, Below t (code a) → x a u

theorem meetFin (k x) : Tags.Fin (meet k x) := by
  intro t u
  apply Joins.every k (fun a v => Below v (code a) → x a u)
  intro a h
  by_cases e : x a u
  · exact ⟨[],by simp [Fits],fun _ _ _ => e⟩
  have g : ∃ i, t i ∧ ¬code a i := by
    apply Classical.byContradiction
    intro d
    exact e (h (fun i r => Classical.byContradiction fun z => d ⟨i,r,z⟩))
  obtain ⟨i,v,w⟩ := g
  exact ⟨[i],by simpa [Fits] using v,fun _ r b => False.elim (w (b i (r _ (by simp))))⟩

theorem meetAt {k a} (v : a ∈ k) (x) : meet k x (code a) = x a := by
  funext u
  apply propext
  refine ⟨fun h => h a v (same _),fun h b _ d => ?_⟩
  have e : b = a := (Diagonal.hit b a).mp (d (key a) Ent.refl)
  exact e.symm ▸ h

def assemble (k : List Ty) (x : Ty → D) :=
  absD (fun t => absD (fun _ => meet k x t))
theorem assemblyFin (k x) : Tags.Fin (fun t => absD (fun _ => meet k x t)) :=
  fun t u => meetFin k x t (cod u)
theorem assemblyClosed (k) {x} (h : ∀ a, Closed (x a)) : Closed (assemble k x) :=
  closedAbs (assemblyFin k x) (fun _ _ => closedAbs (constFin _)
    (fun _ _ _ _ e v a w d => h a e (v a w d)))
theorem assemblyAt (k x) {t z} (c : Closed t) (d : Closed z) :
    ap (ap (assemble k x) t) z = meet k x t := by
  rw [assemble,eval (assemblyFin k x) c,eval (constFin _) d]

theorem assemblyBelow (k) {f x} (c : Closed f) (d : ∀ a, Closed (x a))
    (p : ∀ a ∈ k, Below (ap (ap f (code a)) hi) (x a)) :
    Below f (assemble k x) := by
  apply Growth.applications c (assemblyClosed _ d)
  intro t g
  apply Growth.applications (closedAp c _) (closedAp (assemblyClosed _ d) _)
  intro z h
  rw [assemblyAt _ _ g h]
  exact fun u v a e r => p a e u
    (apBelow (apBelow (same f) r) (fun i _ => Square.greatest i) u v)

def rebuild (k : Nat) (x : F) : F :=
  fun j e l => assemble (keys j.1) (fun a => x j e (put l k a))
theorem rebuildSmooth {x} (p : smooth x) (k) : smooth (rebuild k x) := by
  intro j l f h z u
  apply Joins.every (keys j.1) (fun a y =>
    Below (hull (dom u)) (code a) → x j (f y) (put l k a) (cod (cod u)))
  intro a r
  by_cases q : Below (hull (dom u)) (code a)
  · obtain ⟨s,b,d⟩ := p j (put l k a) h z _ (r q)
    exact ⟨s,b,fun y v _ => d y v⟩
  exact ⟨[],by simp [Fits],fun _ _ c => False.elim (q c)⟩

theorem rebuildOne {x} (p : single x) (k) : single (rebuild k x) := by
  obtain ⟨b,h⟩ := p
  exact ⟨b,fun j e l r d => congrArg (assemble (keys j.1))
    (funext fun a => h j e _ _ (by simp [put,d]))⟩

theorem rebuildAt (k x j e l) {a z} (v : a ∈ keys j.1) (c : Closed z) :
    ap (ap (rebuild k x j e l) (code a)) z = x j e (put l k a) := by
  rw [rebuild,assemblyAt _ _ (show Closed (code a) from cp _) c,meetAt v]

theorem rebuildBound {k f x} (p : closed f) (d : closed x) (r : Uses k f)
    (v : below (app (app f (tag (letter k))) (lift (diag hi))) x) :
    below f (rebuild k x) := by
  intro j e l g
  refine assemblyBelow _ (p j e l g) (fun a => d _ _ _ g) ?_
  intro a _
  have h := v j e (put l k a) g
  unfold app tag letter at h
  rw [r _ _ _ _ _ (fun _ _ => rfl) (before _)] at h
  simp only [put,if_true] at h
  exact h

end F17.OffSpine.Transfer
