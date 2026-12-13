import FrontierResearch.OffSpine.Endpoints

/-! The H₀ input in the mixed counterexample. Both endpoint tests
are required for each word. Even the queried words can move by copy. -/
namespace F17.OffSpine.Branching
open Pure.Model Arrays
open Tags (ap cb cp bot apBot absD constFin closedAbs closedAp eval)
open Tags.Boundary (finId)
open Probes (spike offTag)
open Ty (var arr)
open Pairs (word)
open Diagonal (key code hit)

def signal (a i : Ty) := Tags.point (.arr [key a] (.arr [] (key i)))
theorem signalAt (a i) {x} (c : Closed x) :
    ap (ap (signal a i) (code a)) x = code i := by
  rw [signal,Tags.supply _ _ (show Closed (code a) from cp _)
    (by simp [Fits,code,Tags.point,Ent.refl]),Tags.supply _ _ c (by simp [Fits])]
  rfl
theorem noSignal {a b} (e : b ≠ a) (i) :
    ap (signal a i) (code b) = bot :=
  Tags.miss _ _ (cp _) (fun h => e ((hit b a).mp (h _ (by simp))))

def send (a i : Letters) : Row
  | (m,none) => signal (a m) (i m)
  | (m,some j) => if j = i m then spike (a m) else bot
theorem sendGood (a i) : good (send a i) := by
  rintro ⟨m,_|j⟩
  · exact cp _
  simp only [send]; split
  · exact cp _
  exact cb

theorem sendPass (a i W σ n) :
    holds W (S (var 0)) (extendAt 0 full σ) n (send a i) := by
  intro _ _ t _ _ _ _ _ x c _
  let b : Stage := ⟨fun m => [i m],1,fun _ => by simp⟩
  change full.holds _ _
  refine ⟨always (fun m => ?_),b,always ?_⟩
  · by_cases e : t m = a m
    · simp only [act,send,markTag,e,signalAt _ _ (c _)]
      refine ⟨Rows.low (x := Rows.paint (i m)) (.inr ⟨_,rfl⟩),?_⟩
      intro j v
      have p := (hit (i m) j).mp v
      subst j
      rw [if_pos rfl,Probes.onTag]
      exact ⟨[],Square.greatest _,by simp [Fits]⟩
    simp only [act,send,markTag,noSignal e,apBot]
    exact ⟨fun h => h,fun _ h => False.elim h⟩
  intro m j d u
  have ne : j ≠ i m := by simpa [b] using d
  simp only [act,send,if_neg ne,apBot]
  exact fun h => h

def trigger (g : D) (a i : Ty) := ap g (signal a i) (key i)
theorem linkOne {W σ n g}
    (h : holds W (arr (S (var 0)) (var 0)) (extendAt 0 full σ) n g) :
    Soon fun m => ∀ a i, trigger (g (m,none)) a i → win g m i a := by
  classical
  let bad := fun m a i => trigger (g (m,none)) a i ∧ ¬win g m i a
  have pick (m) : ∃ a i, (∃ b j, bad m b j) → bad m a i := by
    by_cases v : ∃ b j, bad m b j
    · obtain ⟨a,i,r⟩ := v; exact ⟨a,i,fun _ => r⟩
    exact ⟨N,N,fun p => False.elim (v p)⟩
  let a := fun m => Classical.choose (pick m)
  let i := fun m => Classical.choose (Classical.choose_spec (pick m))
  have z := (h n (stay _) _ (sendGood a i) (sendPass _ _ _ _ _)).1
  apply z.imp
  intro m r b j v
  apply Classical.byContradiction
  intro w
  have d : bad m (a m) (i m) :=
    Classical.choose_spec (Classical.choose_spec (pick m)) ⟨b,j,v,w⟩
  have q := r.2 (i m) d.1
  simp only [act,send,if_true] at q
  exact d.2 q

def resultAt : Rows.Slot → D → D
  | none, g => fun u => ∃ a c, trigger g a (word a c) ∧ trigger g c (word a c) ∧ code (word a c) u
  | some i, g => fun _ => ∃ a c, i = word a c ∧ ap g (spike a) .ground ∧ ap g (spike c) .ground
def twoEnds : Row := fun j => absD (resultAt j.2)

theorem resultFin (j) : Tags.Fin (resultAt j) := by
  cases j with
  | none =>
    rintro x u ⟨a,c,p,q,v⟩
    obtain ⟨s,d,r⟩ := Pure.Model.both (Tags.finAp finId (constFin (signal a (word a c))) x (key (word a c)))
      (Tags.finAp finId (constFin (signal c (word a c))) x (key (word a c))) ⟨p,q⟩
    exact ⟨s,d,fun y h => ⟨a,c,(r y h).1,(r y h).2,v⟩⟩
  | some i =>
    rintro x u ⟨a,c,v,p,q⟩
    obtain ⟨s,d,r⟩ := Pure.Model.both (Tags.finAp finId (constFin (spike a)) x .ground)
      (Tags.finAp finId (constFin (spike c)) x .ground) ⟨p,q⟩
    exact ⟨s,d,fun y h => ⟨a,c,v,r y h⟩⟩

theorem twoGood : good twoEnds := by
  rintro ⟨m,_|j⟩
  · apply closedAbs (resultFin none)
    rintro x _ u v e ⟨a,c,p,q,r⟩
    exact ⟨a,c,p,q,Ent.trans r e⟩
  exact closedAbs (resultFin (some j)) (fun _ _ _ _ _ h => h)

theorem twoPass (W σ n) : holds W (H (var 0)) (extendAt 0 full σ) n twoEnds := by
  intro m _ g c h
  have d : act twoEnds g = fun j => resultAt j.2 (g j) :=
    funext fun j => eval (resultFin j.2) (c j)
  rw [d]
  obtain ⟨s,p⟩ := pairBudget h
  refine ⟨(linkOne h).imp ?_,s,p.imp ?_⟩
  · intro r f
    constructor
    · rintro ⟨a,b,_,_,u⟩
      exact Rows.low (x := Rows.paint (word a b)) (.inr ⟨_,rfl⟩) u
    rintro i ⟨a,b,u,v,w⟩
    have q := (hit _ _).mp w
    subst i
    exact ⟨a,b,rfl,f _ _ u,f _ _ v⟩
  rintro r f i e _ ⟨a,b,rfl,u,v⟩
  exact e (f _ _ u v)

theorem answersBoth {g} (d : Closed g) (a c)
    (v : ∀ s, Closed s → ap g s =
      Growth.union (ap (ap s (code a)) bot) (ap (ap s (code c)) bot)) :
    ap (twoEnds (0,none)) g (key (word a c)) := by
  change ap (absD (resultAt none)) g _
  rw [eval (resultFin _) d]
  refine ⟨a,c,?_,?_,Ent.refl⟩
  · unfold trigger; rw [v (signal a (word a c)) (cp _),signalAt _ _ cb]; exact Or.inl Ent.refl
  unfold trigger; rw [v (signal c (word a c)) (cp _),signalAt _ _ cb]; exact Or.inr Ent.refl

end F17.OffSpine.Branching
