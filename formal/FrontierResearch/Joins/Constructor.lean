import FrontierResearch.Joins.Names

namespace F17.Joins
open Pure.Model Diagonal
open Probes (limit width top)
open Returning (endsAt)
open Tags (Can initial bot cb)

def big (u : Ty) (w : D) (is l : List Ty) : Policy := fun t q =>
  (t = carrier u → q.holds w ∨ ∃ i ∈ is, q.holds (probe u l i)) ∧
  (t ∈ is → options l q)

theorem unrestricted (u w is l t) : big u w is l t top :=
  ⟨fun _ => .inl trivial,fun _ => .inr (.inl rfl)⟩

theorem privateAt {u c r i} (v : i ∈ names u c r) (w l q) :
    big u w (names u c r) l i q ↔ options l q :=
  ⟨fun h => h.2 v,fun h => ⟨fun e => False.elim ((proper v).2.2.2.1 e),fun _ => h⟩⟩

theorem otherAt (u w c r l q) : big u w (names u c r) l (other (carrier u)) q :=
  ⟨fun h => False.elim ((differs _).2 h),fun v => False.elim ((proper v).2.2.2.2 rfl)⟩

theorem smallPermits {u c r i l} (v : i ∈ names u c r) (e : endsAt 1 u)
    (o : ∀ j ∈ l, Ty.ok 0 j) (w) :
    permits (small (big u w (names u c r) l) i l) (fun a _ => limit c < width a ∨ False) := by
  intro a _ τ σ _ h g no p
  apply p _ (filledClosed h _ _)
  by_cases z : ∃ k, a = Ty.var k
  · obtain ⟨k,rfl⟩ := z
    simpa [interp,fill,holds] using g k
  have m := miss (avoidBoth u c r).1 h z (Nat.le_of_not_lt (fun k => no (.inl k)))
  refine ⟨⟨fun f => .inr ⟨i,v,?_⟩,fun t => False.elim (m t)⟩,
    fun f => False.elim (m (f.symm ▸ v))⟩
  exact acceptsPattern (fun t => ⟨unrestricted _ _ _ _ t,fun _ => .inl rfl⟩)
    o e (fun _ k => k.2 rfl) ⟨z,τ,h,f⟩

theorem one {u c r i l a} (v : i ∈ names u c r) (e : endsAt 1 u)
    (o : ∀ j ∈ l, Ty.ok 0 j) (p : Has 0 [] c (.arr a (carrier u))) (w) :
    holds (small (big u w (names u c r) l) i l) (carrier u) initial (start (carrier u) c) := by
  have g : agrees (small (big u w (names u c r) l) i l) (base (carrier u)) initial :=
    fun _ => ⟨otherAt _ _ _ _ _ _,fun y => False.elim ((proper v).2.2.2.2 y.symm)⟩
  have h := typing (smallPermits v e o w) p (bounded _ _ _) (legalBase _) g
    Stream.Raw.valid (by intro j t h; simp at h)
  exact h bot cb (basic _ _ _)

theorem constructorPasses {u c a} {l : List Ty} (e : endsAt 1 u) (d : l.Nodup)
    (o : ∀ j ∈ l, Ty.ok 0 j) (s : check l.length true (.all u))
    (p : Has 0 [] c (.arr a (carrier u))) (r w) :
    holds (big u w (names u c r) l) (carrier u) initial (start (carrier u) c) :=
  transfer (fun _ v => privateAt v w l) d (two _ _ _) s (fun _ v => one v e o p w)

end F17.Joins
