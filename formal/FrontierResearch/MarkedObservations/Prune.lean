import FrontierResearch.MarkedObservations.Read

/-! If the live labels of the branches are disjoint, keeping a
single branch suffices for dependence on the bit. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

variable {H : Heads}


open SwappedModels (depth)
def onList (l : List Nat) : SetN := fun i => i ∈ l

theorem rightAlone {s a b p θ} (h : apart H s (.arr a b) p) {r : SetN}
    (k : ∀ i, r i → s i) (c : ∀ i, r i → seen H b (H.w.tm.result p) i)
    (u : changing H b (H.w.tm.result p) θ r) :
    changing H (.arr a b) p θ r := by
  have e (v) : read H (.arr a b) p θ r v ↔ read H b (H.w.tm.result p) θ r v := by
    rw [readArr]
    exact ⟨fun f => f (fun q d => off (fun l =>
      h.2.2.1 _ (k _ l) q d ⟨_,.root⟩ (c _ l))),fun g _ => g⟩
  unfold changing differs
  rw [e,e]
  exact u

theorem leftAlone {s a b p θ} (h : apart H s (.arr a b) p) {r : SetN}
    (k : ∀ i, r i → s i) {q} (d : wants H p q) (c : ∀ i, r i → seen H a q i)
    (u : changing H a q θ r) (f : ∀ v, ¬ read H b (H.w.tm.result p) θ s v)
    (active : s (H.name p)) :
    changing H (.arr a b) p θ (fun i => i = H.name p ∨ r i) := by
  let w : SetN := fun i => i = H.name p ∨ r i
  have sub : ∀ i, w i → s i := by
    rintro i (rfl|v)
    · exact active
    exact k _ v
  have away (x i) (m : wants H p x) (l : seen H a x i) (v : s i) : i ≠ H.name p := by
    intro e
    exact h.2.2.1 i v _ m l (by rw [e,← H.arr p];exact ⟨_,.root⟩)
  have min : ∀ i, w i → seen H b (H.w.tm.result p) i → i = H.name (H.w.tm.result p) := by
    rintro i (e|l) a
    · rw [H.arr,e]
    exact False.elim (h.2.2.1 i (k _ l) q d (c _ l) a)
  have eq (v) : read H a q θ r v ↔ read H a q θ w v := by
    apply sameRead (shrink (h.2.1 q d) sub) (fun _ y => Or.inr y)
    intro i l g
    exact Or.resolve_left l (away q i d g (sub i l))
  have e (v) : read H (.arr a b) p θ w v ↔ ¬ read H a q θ r v := by
    have no := missing h.1 sub (by rw [H.arr];exact Or.inl rfl) min (f v)
    rw [readArr,eq]
    constructor
    · intro t y
      apply no
      apply t
      intro k m
      by_cases j : k = q
      · subst k;exact y
      apply off
      intro l
      have o := Or.resolve_left l (away k _ m ⟨_,.root⟩ (sub _ l))
      exact j (h.2.2.2 _ (sub _ l) _ _ m d ⟨_,.root⟩ (c _ o))
    exact fun y t => False.elim (y (t _ d))
  change differs (read H _ _ _ w false) (read H _ _ _ w true)
  unfold differs
  rw [e,e]
  intro z
  apply u
  exact ⟨fun a => Classical.byContradiction fun m => z.mpr m a,
    fun a => Classical.byContradiction fun m => z.mp m a⟩


theorem short {s t p θ} (h : apart H s t p) (u : changing H t p θ s) :
    ∃ l : List Nat, l.length ≤ depth t + 1 ∧
      (∀ i, onList l i → s i ∧ seen H t p i) ∧ changing H t p θ (onList l) := by
  induction t generalizing p θ with
  | var j =>
    have a := liveHere u
    refine ⟨[H.name p],by simp,?_,?_⟩
    · intro i e
      have z : i = H.name p := by simpa [onList] using e
      subst i; exact ⟨a,_,.root⟩
    simpa [changing,differs,readVar,onList,a] using u
  | all t ih =>
    have k : changing H t (H.w.ty.result p) (front (role H t p) θ) s := by
      unfold changing differs at u
      rw [readAll h,readAll h] at u
      exact u
    obtain ⟨l,z,w,r⟩ := ih h k
    refine ⟨l,z,?_,?_⟩
    · intro i a
      obtain ⟨g,_,v⟩ := w _ a
      exact ⟨g,_,.all v⟩
    have q := shrink h (r := onList l) (fun _ v => (w _ v).1)
    unfold changing differs
    rw [readAll q,readAll q]
    exact r
  | arr a b f g =>
    rw [depth]
    rcases split u with e|⟨z,q,d,e⟩
    · obtain ⟨l,m,w,r⟩ := g h.1 e
      refine ⟨l,by omega,?_,rightAlone h (fun _ v => (w _ v).1) (fun _ v => (w _ v).2) r⟩
      intro i a
      obtain ⟨k,_,v⟩ := w _ a
      exact ⟨k,_,.right v⟩
    obtain ⟨l,m,w,r⟩ := f (h.2.1 q d) e
    refine ⟨H.name p :: l,by simp only [List.length_cons];omega,?_,?_⟩
    · intro i v
      rcases List.mem_cons.mp v with rfl|k
      · exact ⟨liveHere u,_,.root⟩
      obtain ⟨a,_,b⟩ := w _ k
      exact ⟨a,_,.left d b⟩
    rw [show onList (H.name p :: l) = (fun i => i = H.name p ∨ onList l i) from
      funext fun _ => propext List.mem_cons]
    exact leftAlone h (fun _ v => (w _ v).1) d (fun _ v => (w _ v).2) r z (liveHere u)

theorem notEnough {n : Nat} {l : List Nat} (k : l.length ≤ n) :
    ¬ ∀ i, i ≤ n → i ∈ l := by
  intro g
  have d : List.range (n+1) ⊆ l := fun i e => g i (Nat.le_of_lt_succ (List.mem_range.mp e))
  have h := List.Nodup.length_le_of_subset List.nodup_range d
  rw [List.length_range] at h
  omega


def always (H : Heads) : Values H := fun _ _ _ => True

theorem start (H : Heads) (s b) : assignment H (always H) s b = origin H := by
  funext i x; simp [assignment,always,origin]

theorem tooMany (H : Heads) {t p n}
    (v : ∀ s, critical H t p s ↔ ∀ i, i ≤ 2*n → s i) (d : depth t < 2*n) :
    ¬ apart H (fun i => i ≤ 2*n) t p := by
  intro h
  have c : changing H t p (always H) (fun i => i ≤ 2*n) := by
    unfold changing read
    rw [start,start]
    exact (v _).mpr (fun _ k => k)
  obtain ⟨l,k,_,f⟩ := short h c
  unfold changing read at f
  rw [start,start] at f
  exact notEnough (n := 2*n) (by omega : l.length ≤ 2*n) ((v _).mp f)

open FiniteSpecialisation.Relative (T) in
theorem shared {t e d} (l : Embeds 0 (T t) t e d)
    {f : H.w.D → H.w.D} (k : ∀ p, trace H.w e d p (f p)) {n}
    (g : depth t < 2*n) :
    ¬ apart H (fun i => i ≤ 2*n) t (iterate H t f n) :=
  tooMany H (fun _ => detects l k _ n) g

end F17.MarkedObservations
