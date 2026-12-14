import FrontierResearch.RigidAnswer.Transfer

/-! Type the constructor with one restricted label, and transfer
the resulting value to the policy testing all the spikes. -/
namespace F17.RigidAnswer.Spikes
open Pure.Model Diagonal Polarity
open Tags (Can ap bot cb cp closedAp)
open Probes (spike width limit)
open Returning (endsAt)

def site (b i : Ty) : Sites := fun a _ => sizeOf b ≤ sizeOf a ∨ a = i

variable {b t i : Ty} {w : D}

theorem absent (c : Tm) (s : sizeOf c < sizeOf b) (d : limit c < width i) (k Γ) :
    ¬ contains (site b i) k Γ c := by
  induction c generalizing k Γ with
  | var => exact fun h => h
  | lam _ _ ih => rw [Tm.lam.sizeOf_spec] at s; exact ih (by omega) d _ _
  | gen _ ih => rw [Tm.gen.sizeOf_spec] at s; exact ih (by omega) d _ _
  | app _ _ u v =>
    rw [Tm.app.sizeOf_spec] at s
    rw [limit,Nat.max_lt] at d
    exact fun h => h.elim (u (by omega) d.1 _ _) (v (by omega) d.2 _ _)
  | inst c a ih =>
    rw [Tm.inst.sizeOf_spec] at s
    rw [limit,Nat.max_lt] at d
    rintro (h|⟨_,_,g|g⟩)
    · exact ih (by omega) d.1 _ _ h
    · omega
    exact Nat.ne_of_lt d.2 (congrArg width g)

theorem restrictAt (p : Atom b) (e : endsAt 0 t) (v : available b (Polarity.label b (.all t)) i) :
    permits (narrow (big b (Polarity.label b (.all t)) w) i) (site b i) := by
  intro a _ τ σ _ l d no g
  apply g _ (filledClosed l _ _)
  by_cases z : ∃ j, a = Ty.var j
  · obtain ⟨j,rfl⟩ := z
    exact d j
  have y : pinned b (narrow (big b (Polarity.label b (.all t)) w) i) := fun _ _ h => h.1.1
  refine ⟨⟨fun u x => actual p l y a 0 σ x (Nat.lt_of_not_ge (fun h => no (.inl h))) d u,
    fun k => .inr ⟨i,v,?_⟩⟩,fun h => False.elim (no (.inr (v.2.1 _ ⟨z,τ,l,h⟩)))⟩
  exact admits (keepEnd (same b) t 1 (Nat.zero_lt_succ _) e) ⟨z,τ,l,k⟩ (fun _ h => h.2 rfl)

theorem constructorPasses {c a k} (p : Atom b) (e : endsAt 0 t) (z : onPath 1 t)
    (m : sizeOf (Ty.all t) < sizeOf b) (s : sizeOf c < sizeOf b)
    (hc : Has k [] c (.arr a (.all t))) :
    holds (big b (Polarity.label b (.all t)) w) (.all t) total (startAt b c) := by
  let n := Polarity.label b (.all t)
  let V := big b n w
  have l : limited b n := atLabel (d := 1) (t := t) p z e (Nat.zero_lt_succ _)
  apply (sameReadWith V p _ 0 total _ m (fun _ => rfl)).mp
  apply Classical.byContradiction
  intro miss
  obtain ⟨u,h⟩ := support (top b n w) l miss
  obtain ⟨i,f,d,y⟩ := supply b n c u
  apply h i d
  apply (sameReadWith (narrow V i) p _ 0 total _ m (fun _ => rfl)).mpr
  have agree : agrees (narrow V i) (same b) total := fun _ => ⟨top _ _ _ _,fun _ => rfl⟩
  exact typing (restrictAt p e f) hc (absent c s y k []) (fun _ => p.ok) agree
    Stream.Raw.valid (by intro j a e; simp at e) bot cb (basic _ _ _)

theorem after (p : Atom b) (m : sizeOf (Ty.all t) < sizeOf b)
    (k : holes b (Polarity.label b (.all t))) (u : holds (big b (Polarity.label b (.all t)) w) (.all t) total w) :
    permits (big b (Polarity.label b (.all t)) w) (fun a _ => sizeOf b ≤ sizeOf a) := by
  let n := Polarity.label b (.all t)
  let W := big b n w
  intro a _ τ σ _ l h r g
  apply g _ (filledClosed l _ _)
  by_cases z : ∃ j, a = Ty.var j
  · obtain ⟨j,rfl⟩ := z
    exact h j
  have s := Nat.lt_of_not_ge r
  refine ⟨fun y x => actual p l (pins b n w) a 0 σ x s h y,fun y => .inl ?_⟩
  apply (compare p l (pins b n w) a 0 σ w s h (fun j => False.elim (z j)) (y.symm ▸ k)).mp
  rw [Polarity.fixed (filledClosed l a 0) b W σ total (by intro j d; omega),y]
  exact (sameReadWith W p _ 0 total _ m (fun _ => rfl)).mpr u

end F17.RigidAnswer.Spikes
