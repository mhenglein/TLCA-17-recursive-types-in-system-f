import FrontierResearch.Tuples.Inputs

namespace F17.Words
open Pure.Model Square
open Tags (World codes bot cb ap apBot point cp token supply miss privateToken val closedVal closedAp sound)
noncomputable section


open Classical in
def flag (P : Prop) : Nat := if P then 1 else 0

def chart (n : Nat) (p : D) (f : Profile) := Closed p ∧
  ∀ s : Word, s.length = n → ∀ x, valid x → bit (read s p x) = flag (f s)

variable {n : Nat} {k : Row} {f g : Profile}

theorem flat : chart n bot (fun _ => False) :=
  ⟨cb,by intros; simp [readBot,flag]⟩

theorem canonical (h : up f) : chart n (rep n f) f := by
  refine ⟨cr _ _,?_⟩
  intro s l x hx
  exact congrArg flag (propext (realize h s l hx))

theorem table {k} (h : callbacks Tags.allTags n answer k) {w x y z f g l m}
    (hw : chart n w f) (hx : chart n x g) (hy : chart n y l) (hz : chart n z m)
    (e : ∀ i : Word, i.length = n → flag (f i) + flag (g i) = flag (l i) + flag (m i)) :
    score k .a w + score k .b x = score k .c y + score k .d z := by
  apply h (row w x y z)
  · intro j; cases j
    exact hw.1
    exact hx.1
    exact hy.1
    exact hz.1
  · intro i hi _ u hu
    change balance (run (row w x y z) i u)
    simp only [balance,run,row,hw.2 i hi _ (hu .a),hx.2 i hi _ (hu .b),
      hy.2 i hi _ (hu .c),hz.2 i hi _ (hu .d)]
    exact e i hi

/-- Equal profiles give equal changes from the bottom response. -/
theorem transfer {k} (h : callbacks Tags.allTags n answer k) {p q f}
    (hp : chart n p f) (hq : chart n q f) (j) :
    score k j p + score k .a bot = score k j bot + score k .a q := by
  have b := table h flat flat flat flat (fun _ _ => rfl)
  have w := table h hq flat hq flat (fun _ _ => rfl)
  cases j with
  | a => have t := table h hp flat hq flat (fun _ _ => rfl); omega
  | b => have t := table h flat hp hq flat (fun _ _ => Nat.add_comm _ _); omega
  | c => have t := table h hq flat hp flat (fun _ _ => rfl); omega
  | d => have t := table h hq flat flat hp (fun _ _ => Nat.add_comm _ _); omega


def meet (f g : Profile) : Profile := fun s => f s ∧ g s
def union (f g : Profile) : Profile := fun s => f s ∨ g s

theorem meetUp (hf : up f) (hg : up g) : up (meet f g) :=
  fun _ _ e h => ⟨hf e h.1,hg e h.2⟩
theorem unionUp (hf : up f) (hg : up g) : up (union f g) :=
  fun _ _ e h => Or.imp (hf e) (hg e) h

theorem modular (h : callbacks Tags.allTags n answer k) {p q r t}
    (hp : chart n p f) (hq : chart n q g) (hr : chart n r (meet f g))
    (ht : chart n t (union f g)) :
    score k .a p + score k .a q = score k .a r + score k .a t := by
  have e : ∀ s : Word, s.length = n →
      flag (f s) + flag (g s) = flag (meet f g s) + flag (union f g s) := by
    intro s _
    by_cases a : f s <;> by_cases b : g s <;> simp [flag,meet,union,a,b]
  have v := table h hp hq hr ht e
  have b := table h flat flat flat flat (fun _ _ => rfl)
  have x := transfer h hq hq .b
  have y := transfer h hr hr .c
  have z := transfer h ht ht .d
  omega

theorem occurs {i s t} (ne : i ≠ 0) (l : below s t) (m : i ∈ s) : i ∈ t := by
  induction s generalizing t with
  | nil => contradiction
  | cons j s ih =>
    cases t with
    | nil => contradiction
    | cons k t =>
      rcases List.mem_cons.mp m with rfl | a
      · exact List.mem_cons.mpr (Or.inl (l.1.resolve_left ne))
      · exact List.mem_cons_of_mem _ (ih l.2 a)

def event (i : Nat) : Profile := fun s => i ∈ s
def allOf (us : Word) : Profile := fun s => us ⊆ s
theorem eventUp {i} (ne : i ≠ 0) : up (event i) :=
  fun _ _ e => occurs ne e
theorem allUp {us} (z : 0 ∉ us) : up (allOf us) :=
  fun _ _ e h _ m => occurs (fun eq => z (eq ▸ m)) e (h m)

def active (k : Row) (n : Nat) (f : Profile) :=
  score k .a (rep n f) ≠ score k .a bot

theorem intersect (h : callbacks Tags.allTags n answer k) (hf : up f) (hg : up g)
    (a : active k n f) (b : active k n g) : active k n (meet f g) := by
  have m := modular h (canonical hf) (canonical hg) (canonical (meetUp hf hg))
    (canonical (unionUp hf hg))
  have u : score k .a (rep n (union f g)) ≤ 1 := bound _
  have v : score k .a bot ≤ 1 := bound _
  have w : score k .a bot ≤ score k .a (rep n f) :=
    monoArg (p := bot) (q := rep n f) (fun _ e => False.elim e) _
  have x : score k .a bot ≤ score k .a (rep n g) :=
    monoArg (p := bot) (q := rep n g) (fun _ e => False.elim e) _
  unfold active at *
  omega

theorem common (h : callbacks Tags.allTags n answer k) (us : Word)
    (z : 0 ∉ us) (ne : us ≠ []) (a : ∀ i ∈ us, active k n (event i)) :
    active k n (allOf us) := by
  induction us with
  | nil => contradiction
  | cons i us ih =>
    have b := a i (by simp)
    by_cases e : us = []
    · subst us
      have t : allOf [i] = event i := by funext s; simp [allOf,event]
      rw [t]; exact b
    · have t : allOf (i :: us) = meet (event i) (allOf us) := by
        funext s; simp [allOf,event,meet,List.cons_subset]
      rw [t]
      have y : 0 ∉ us := fun m => z (List.mem_cons_of_mem _ m)
      exact intersect h (eventUp (by rintro rfl; simp at z)) (allUp y) b
        (ih y e (fun j m => a j (List.mem_cons_of_mem _ m)))

theorem unused (h : callbacks Tags.allTags n answer k) {us : Word}
    (z : 0 ∉ us) (nd : us.Nodup) (l : n < us.length) :
    ∃ i ∈ us, score k .a (rep n (event i)) = score k .a bot := by
  apply Classical.byContradiction
  intro no
  have a := common h us z (by intro e; simp [e] at l) (fun i m e => no ⟨i,m,e⟩)
  have t : rep n (allOf us) = bot := by
    funext v; apply propext
    constructor
    · rintro ⟨s,e,f,_⟩
      have r := nd.length_le_of_subset (show us ⊆ s from f)
      omega
    · exact False.elim
  exact a (by rw [t])

end
end F17.Words
