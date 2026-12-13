import FrontierResearch.Fibre.Bound

/-! A finite collection of binary tests. Use the first two coordinates
of Square so the existing weakening and substitution laws apply. -/
namespace F17.Instances
open Pure.Model Square Fibre
open Tags (codes bot cb ap apBot point cp closedAp)

def small (c : Can) := ∃ R, Few R ∧ ∀ x, c.holds x ↔ R (x .a) (x .b)
def ready (c : Can) := small c ∧ c.holds (diag hi)

def basePair (x y : D) := (x = bot ∧ y = bot) ∨ (x = hi ∧ y = hi)
def least : Can := ⟨fun x => basePair (x .a) (x .b),Or.inl ⟨rfl,rfl⟩⟩
def start : Assignment := fun _ => least
def table (l : List Can) : Policy := fun i c => three i ∧ c ∈ l
structure TableOK (l : List Can) : Prop where
  low : least ∈ l
  top : total ∈ l
  all : ∀ c ∈ l, ready c

theorem different : hi ≠ bot := by
  intro e
  have : bit hi = bit bot := congrArg bit e
  simp [hi] at this

theorem readyLeast : ready least := by
  refine ⟨⟨basePair,?_,fun _ => Iff.rfl⟩,Or.inr ⟨rfl,rfl⟩⟩
  refine ⟨[basePair bot,basePair hi,fun _ => False],fun x => ?_⟩
  by_cases b : x = bot
  · simp [b]
  by_cases h : x = hi
  · simp [h]
  have e : basePair x = fun _ => False := by funext y; simp [basePair,b,h]
  simp [e]

theorem readyTotal : ready total :=
  ⟨⟨fun _ _ => True,⟨[fun _ => True],fun _ => List.mem_singleton.mpr rfl⟩,
     fun _ => Iff.rfl⟩,trivial⟩

theorem contains {c} (q : ready c) {x} (h : least.holds x) : c.holds x := by
  obtain ⟨⟨R,_,r⟩,hc⟩ := q
  apply (r _).mpr
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v]; exact (r _).mp c.base
  · rw [u,v]; exact (r _).mp hc

def atCode (i : Nat) (p : Pred) : Pred := fun g => p (ap g (codes.get i))

theorem smallAll {l b ρ} (h : ∀ c ∈ l, small (interp (table l) b (extendAt 0 c ρ))) :
    small (interp (table l) (.all b) ρ) := by
  let J := {c // c ∈ l}
  let R (j : J) := (h j.val j.property).choose
  have a (j : J) : Few (R j) := (h j.val j.property).choose_spec.1
  let rel : Rel := fun f g => ∀ (i : {i // three i}) (j : J),
    R j (ap f (codes.get i.val)) (ap g (codes.get i.val))
  refine ⟨rel,?_,?_⟩
  · let ps := (List.range 4).flatMap (fun i =>
      l.attach.flatMap (fun j => (a j).choose.map (atCode i)))
    refine ⟨meets ps,fun f => ?_⟩
    let check (u : {i // three i} × J) :=
      atCode u.1.val (R u.2 (ap f (codes.get u.1.val)))
    have e : rel f = fun g => ∀ u, check u g := by
      funext g; exact propext ⟨fun q u => q u.1 u.2,fun q i j => q (i,j)⟩
    rw [e]
    exact inter check (fun u => List.mem_flatMap.mpr
      ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le u.1.property),List.mem_flatMap.mpr
        ⟨_,List.mem_attach _ u.2,List.mem_map.mpr ⟨_,(a u.2).choose_spec _,rfl⟩⟩⟩)
  · intro x
    constructor
    · intro p i j
      exact ((h _ j.property).choose_spec.2 _).mp (p _ _ ⟨i.property,j.property⟩)
    · intro p i c w
      exact ((h _ w.2).choose_spec.2 _).mpr (p ⟨i,w.1⟩ ⟨c,w.2⟩)

theorem readyType {l} (w : TableOK l) (t : Ty) {ρ} (r : ∀ i, ready (ρ i)) :
    ready (interp (table l) t ρ) := by
  induction t generalizing ρ with
  | var i => exact r i
  | arr a b ha hb =>
    obtain ⟨A,fa,ea⟩ := (ha r).1
    obtain ⟨⟨B,fb,eb⟩,top⟩ := hb r
    refine ⟨⟨arrow A B,fewArrow fa fb,fun x => ?_⟩,?_⟩
    · constructor
      · intro q u v hu hv h
        exact (eb _).mp (q _ (goodTwo hu hv) ((ea _).mpr h))
      · intro q y hy h
        exact (eb _).mpr (q _ _ (hy .a) (hy .b) ((ea _).mp h))
    · intro u hu _
      rw [show act (diag hi) u = diag hi from funext fun j => hiAp (hu j)]
      exact top
  | all b ih =>
    have sub (c) (m : c ∈ l) := ih (ρ := extendAt 0 c ρ) (by
      intro i; cases i with
      | zero => exact w.all _ m
      | succ i => exact r i)
    refine ⟨smallAll (fun c m => (sub c m).1),?_⟩
    intro i c p
    rw [show act (diag hi) (diag (codes.get i)) = diag hi from
      funext fun _ => hiAp (codes.valid _)]
    exact (sub _ p.2).2

theorem separates {l} (w : TableOK l) (t : Ty) :
    ¬ holds (table l) t start (two hi bot) := by
  induction t with
  | var => exact fun h => h.elim (fun z => different z.1) (fun z => different z.2.symm)
  | arr _ _ _ ih =>
    intro h
    have e : act (two hi bot) (diag bot) = two hi bot := by
      funext j; cases j <;> first | exact hiAp cb | exact apBot _
    exact ih (e ▸ h _ (fun _ => cb) (basic _ _ _))
  | all _ ih =>
    intro h
    have m := h 0 least ⟨by unfold three; decide,w.low⟩
    have e : act (two hi bot) (diag (codes.get 0)) = two hi bot := by
      funext j; cases j <;> first | exact hiAp (codes.valid 0) | exact apBot _
    have a : extendAt 0 least start = start := by funext i; cases i <;> rfl
    rw [e,a] at m
    exact ih m

end F17.Instances
