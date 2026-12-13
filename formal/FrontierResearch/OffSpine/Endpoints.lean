import FrontierResearch.OffSpine.Branching

/-! One representative per endpoint controls all successes at once.
The proof needs no matching algorithm or fixed choice of letters. -/
namespace F17.OffSpine.Branching
open Pure.Model Arrays
open Tags (ap cb cp bot apBot)
open Probes (spike offTag)
open Ty (var arr)
open Pairs (word)

def win (g : Row) (m : Nat) (i a : Ty) :=
  ap (g (m,some i)) (spike a) .ground

def sample (f : Ty → Ty) (pickSlot : Nat → Ty → Ty) : Row
  | (_,none) => bot
  | (m,some i) => if pickSlot m (f i) = i then spike (f i) else bot

theorem sampleGood (f p) : good (sample f p) := by
  rintro ⟨m,_|i⟩
  · exact cb
  simp only [sample]; split
  · exact cp _
  exact cb

theorem samplePass (f p W σ n) :
    holds W (S (var 0)) (extendAt 0 full σ) n (sample f p) := by
  intro _ _ t _ _ _ _ _ x _ _
  let b : Stage := ⟨fun m => [p m (t m)],1,fun _ => by simp⟩
  change full.holds _ _
  refine ⟨always (fun m => ?_),b,always ?_⟩
  · change (¬ ap (ap bot _) _ _) ∧ ∀ i, ap (ap bot _) _ _ → _
    rw [apBot,apBot]; exact ⟨fun h => h,fun _ h => False.elim h⟩
  intro m i e u
  change ¬ap (ap (sample f p (m,some i)) (Diagonal.code (t m))) _ _
  simp only [sample]
  split
  · rename_i h
    have d : t m ≠ f i := fun v => e (by simp [b,v,h])
    rw [offTag d,apBot]; exact fun h => h
  rw [apBot,apBot]; exact fun h => h

theorem endpoints {W σ n g}
    (h : holds W (arr (S (var 0)) (var 0)) (extendAt 0 full σ) n g)
    (f : Ty → Ty) :
    ∃ b : Stage, Soon fun m => ∀ i, win g m i (f i) → f i ∈ b.sets m := by
  classical
  have pick (m a) : ∃ i, (∃ j, f j = a ∧ win g m j a) → f i = a ∧ win g m i a := by
    by_cases e : ∃ j, f j = a ∧ win g m j a
    · obtain ⟨j,d⟩ := e; exact ⟨j,fun _ => d⟩
    exact ⟨N,fun u => False.elim (e u)⟩
  let p := fun m a => Classical.choose (pick m a)
  obtain ⟨b,v⟩ := (h n (stay _) _ (sampleGood f p) (samplePass _ _ _ _ _)).2
  refine ⟨⟨fun m => (b.sets m).map f,?_⟩,?_⟩
  · obtain ⟨c,k⟩ := b.cost; exact ⟨c,fun m => by simpa using k m⟩
  apply v.imp
  intro m t i w
  have d : f (p m (f i)) = f i ∧ win g m (p m (f i)) (f i) :=
    Classical.choose_spec (pick m (f i)) ⟨i,rfl,w⟩
  refine List.mem_map.mpr ⟨p m (f i),?_,d.1⟩
  apply Classical.byContradiction
  intro e
  apply t _ e .ground
  change ap _ (sample f p (m,some (p m (f i)))) _
  simp only [sample,d.1,if_true]
  exact d.2

def left : Ty → Ty
  | .arr a _ => a
  | _ => N
def right : Ty → Ty
  | .arr _ (.arr c _) => c
  | _ => N

theorem pairBudget {W σ n g}
    (h : holds W (arr (S (var 0)) (var 0)) (extendAt 0 full σ) n g) :
    ∃ b : Stage, Soon fun m => ∀ a c,
      win g m (word a c) a → win g m (word a c) c → word a c ∈ b.sets m := by
  obtain ⟨l,u⟩ := endpoints h left
  obtain ⟨r,v⟩ := endpoints h right
  let s := join l r
  refine ⟨⟨fun m => Finite.words (s.sets m) 2,?_⟩,?_⟩
  · obtain ⟨k,d⟩ := s.cost
    refine ⟨k^2,fun m => ?_⟩
    simp only [Finite.size,Nat.pow_zero,Nat.mul_one]
    exact Nat.pow_le_pow_left (by simpa using d m) _
  apply (u.and v).imp
  intro m f a c w z
  have x : a ∈ s.sets m := List.mem_append_left _ (f.1 (word a c) w)
  have y : c ∈ s.sets m := List.mem_append_right _ (f.2 (word a c) z)
  exact Finite.step.mpr ⟨_,x,_,Finite.step.mpr ⟨_,y,_,by simp [Finite.words],rfl⟩,rfl⟩

end F17.OffSpine.Branching
