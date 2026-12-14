import FrontierResearch.MarkedObservations.Universal

/-! Evaluate the unrestricted choices at their extreme assignment.
The remaining test uses the active set only at individual heads. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

variable {H : Heads}


abbrev Values (H : Heads) := Nat → Bool → Pred H.w.D

def assignment (H : Heads) (θ : Values H) (s : SetN) (b : Bool) : Assignment H.w :=
  fun i x => ¬ s (H.name x) ∨ θ i b x

def read (H : Heads) (t p θ s b) :=
  interp (bit H s b) t (assignment H θ s b) p

def role (H : Heads) (t : Ty) (p : H.w.D) (v : Bool) : Pred H.w.D :=
  fun x => (fits (nothing _) (H.w.ty.arg p) ∧ Visit H t (H.w.ty.result p) false (H.name x)) ∨
    (¬ fits (nothing _) (H.w.ty.arg p) ∧ H.name x = 0 ∧ v = true)

theorem assignFront (H : Heads) (θ g s b) :
    assignment H (front g θ) s b = front (fun x => ¬ s (H.name x) ∨ g b x) (assignment H θ s b) := by
  funext i; cases i <;> rfl

theorem readAll {s t p} (h : apart H s (.all t) p) (θ b) :
    read H (.all t) p θ s b ↔ read H t (H.w.ty.result p) (front (role H t p) θ) s b := by
  unfold read
  rw [assignFront]
  by_cases k : fits (nothing _) (H.w.ty.arg p)
  · rw [freeAll _ _ _ _ k (oneSign h)]
    simp only [role,k,true_and,not_true_eq_false,false_and,or_false]
    rfl
  rw [fixedAll _ _ _ _ k]
  simp only [role,k,false_and,not_false_eq_true,true_and,false_or]
  rfl

theorem readArr (H : Heads) (a b p θ s v) :
    read H (.arr a b) p θ s v ↔
    ((∀ q, wants H p q → read H a q θ s v) → read H b (H.w.tm.result p) θ s v) :=
  arrTest _ _ _ _ _

theorem readVar (H : Heads) (i p θ s b) :
    read H (.var i) p θ s b ↔ ¬ s (H.name p) ∨ θ i b p := Iff.rfl

theorem off {s t p θ b} (a : ¬ s (H.name p)) : read H t p θ s b :=
  inactive (fun _ _ u => Or.inl u) _ _ a

theorem shrink {s t p} (a : apart H s t p) {r : SetN} (k : ∀ i, r i → s i) :
    apart H r t p := by
  induction t generalizing p with
  | var => trivial
  | all _ h => exact h a
  | arr _ _ f g =>
    exact ⟨g a.1,fun _ d => f (a.2.1 _ d),
      fun _ e => a.2.2.1 _ (k _ e),fun _ e => a.2.2.2 _ (k _ e)⟩

theorem sameRead {s t p} (a : apart H s t p) {r : SetN} (k : ∀ i, r i → s i)
    (c : ∀ i, s i → seen H t p i → r i) (θ b) :
    read H t p θ r b ↔ read H t p θ s b := by
  induction t generalizing p θ with
  | var i =>
    rw [readVar,readVar,show r (H.name p) ↔ s (H.name p) from
      ⟨k _,fun h => c _ h ⟨_,.root⟩⟩]
  | all u h =>
    rw [readAll (shrink a k),readAll a]
    exact h a (fun n g ⟨_,v⟩ => c n g ⟨_,.all v⟩) _
  | arr x y f g =>
    rw [readArr,readArr]
    apply imp_congr
    · apply forall_congr'
      intro q
      apply forall_congr'
      intro d
      exact f (a.2.1 q d) (fun n h ⟨_,v⟩ => c n h ⟨_,.left d v⟩) _
    exact g a.1 (fun n h ⟨_,v⟩ => c n h ⟨_,.right v⟩) _


theorem missing {s t p θ b} (a : apart H s t p) {r : SetN} (k : ∀ i, r i → s i)
    (u : r (H.name p)) (c : ∀ i, r i → seen H t p i → i = H.name p)
    (z : ¬ read H t p θ s b) : ¬ read H t p θ r b := by
  induction t generalizing p θ with
  | var i =>
    rw [readVar] at z ⊢
    exact fun d => z (Or.inr (d.resolve_left (fun g => g u)))
  | all x h =>
    rw [readAll (shrink a k)]
    rw [readAll a] at z
    rw [← H.gen p] at u
    exact h a u (fun i y ⟨_,v⟩ => (c i y ⟨_,.all v⟩).trans (H.gen _).symm) z
  | arr x y f g =>
    rw [readArr] at z
    rw [readArr]
    intro d
    have l : ∀ q, wants H p q → read H x q θ r b := by
      intro q w
      apply off
      intro h
      have e := c _ h ⟨_,.left w .root⟩
      exact a.2.2.1 _ (k _ h) q w ⟨_,.root⟩
        (by rw [e,← H.arr p];exact ⟨_,.root⟩)
    rw [← H.arr p] at u
    exact g a.1 u (fun i h ⟨_,v⟩ => (c i h ⟨_,.right v⟩).trans (H.arr _).symm)
      (fun h => z (fun _ => h)) (d l)

def changing (H : Heads) (t p θ s) :=
  differs (read H t p θ s false) (read H t p θ s true)

theorem liveHere {s t p θ} (v : changing H t p θ s) : s (H.name p) := by
  apply Classical.byContradiction
  intro k
  exact v ⟨fun _ => off k,fun _ => off k⟩

theorem split {a b p θ s} (v : changing H (.arr a b) p θ s) :
    changing H b (H.w.tm.result p) θ s ∨
      ((∀ c, ¬ read H b (H.w.tm.result p) θ s c) ∧
        ∃ q, wants H p q ∧ changing H a q θ s) := by
  by_cases h : changing H b (H.w.tm.result p) θ s
  · exact Or.inl h
  right
  have eq := Classical.byContradiction h
  unfold changing differs at v
  rw [readArr,readArr] at v
  by_cases z : read H b (H.w.tm.result p) θ s true
  · exact False.elim (v ⟨fun _ _ => z,fun _ _ => eq.mpr z⟩)
  refine ⟨by rintro (_|_); exact fun h => z (eq.mp h);exact z,?_⟩
  apply Classical.byContradiction
  intro y
  apply v
  apply imp_congr _ eq
  exact forall_congr' (fun q => forall_congr' (fun d =>
    Classical.byContradiction (fun k => y ⟨q,d,k⟩)))

end F17.MarkedObservations
