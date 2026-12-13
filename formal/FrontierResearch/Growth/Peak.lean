import FrontierResearch.Growth.Simple

/-! Extract one answer by applying a function to a fixed input.
In each auxiliary coordinate the input dominates all closed
arguments with empty extracted answer in that coordinate. -/
namespace F17.Growth
open Pure.Model
open Tags (ap absD eval cb bot constFin finAp closedAp closedAbs)
open Tags.Boundary (finId)

mutual
  def peak : Form → Row
    | .atom => diag bot
    | .fn s t => fun j => absD (fun x =>
        union (constant t (extend j (look s j x))) (peak t j))

  def look : Form → Slot → D → D
    | .atom, _, x => x
    | .fn s t, j, x => look t j (ap x (peak s j))
end

def extract (p : Form) (x : Row) : Row := fun j => look p j (x j)

theorem lookFin (p j) {f} (v : Tags.Fin f) : Tags.Fin (fun x => look p j (f x)) := by
  induction p generalizing f with
  | atom => exact v
  | fn _ _ _ ih => exact ih (finAp v (constFin _))

theorem lookClosed (p j) {x} (v : Closed x) : Closed (look p j x) := by
  induction p generalizing x with
  | atom => exact v
  | fn _ _ _ ih => exact ih (closedAp v _)

theorem constantFin (p) {f} (v : Tags.Fin f) : Tags.Fin (fun x => constant p (f x)) := by
  induction p with
  | atom => exact v
  | fn _ _ _ ih => exact fun x u => ih x (cod u)

theorem extendFin (j) {f} (v : Tags.Fin f) : Tags.Fin (fun x => extend j (f x)) := by
  cases j with
  | none => exact v
  | some i =>
    rintro x t ⟨u,h⟩
    obtain ⟨l,b,r⟩ := v x u h
    exact ⟨l,b,fun _ e => ⟨u,r _ e⟩⟩

theorem unionFin {f g} (v : Tags.Fin f) (u : Tags.Fin g) :
    Tags.Fin (fun x => union (f x) (g x)) := by
  rintro x t (h|h)
  · obtain ⟨l,b,r⟩ := v x t h
    exact ⟨l,b,fun _ e => .inl (r _ e)⟩
  obtain ⟨l,b,r⟩ := u x t h
  exact ⟨l,b,fun _ e => .inr (r _ e)⟩

theorem peakFin (s t j) :
    Tags.Fin (fun x => union (constant t (extend j (look s j x))) (peak t j)) :=
  unionFin (constantFin _ (extendFin _ (lookFin _ _ finId))) (constFin _)

theorem peakGood (p) : good (peak p) := by
  induction p with
  | atom => exact goodBot
  | fn s t _ ih =>
    intro j
    apply closedAbs (peakFin s t j)
    intro x h a b e v
    exact v.imp (constClosed _ (extendClosed (lookClosed s j h) j) e) (ih j e)

theorem applied (s t) {x} (v : good x) :
    act (peak (.fn s t)) x =
      add (fun j => constant t (saturate (extract s x) j)) (peak t) :=
  funext fun j => eval (peakFin _ _ _) (v j)

theorem tests {q} (v : Stable q) (p) :
    (∀ n, accepts q p n (peak p)) ∧
    ∀ {n x}, accepts q p n x → q.holds n (extract p x) := by
  induction p with
  | atom => exact ⟨q.base,fun h => h⟩
  | fn s t a b =>
    constructor
    · intro n m _ x c h
      rw [applied s t c]
      exact sum v t (constPass _ (v.sat (a.2 h))) (b.1 m)
    intro n x h
    exact b.2 (h n (Nat.le_refl _) _ (peakGood s) (a.1 n))

end F17.Growth
