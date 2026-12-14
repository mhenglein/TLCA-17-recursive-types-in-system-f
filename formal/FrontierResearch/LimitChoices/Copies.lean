import FrontierResearch.LimitChoices.Cost

/-! Countably many disjoint copies of the menu at every label,
coexisting with the table labels and the alternatives. -/
namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (Can)
open Probes (line width)
open ArbitraryCarrier (label injective legalLabel)
open PredicateChoices (Matrix allow exactLabels)

def tree : Ty → Ty
  | .var i => .arr (line 0) (line i)
  | .arr s t => .arr (line 1) (.arr (tree s) (tree t))
  | .all t => .arr (line 2) (tree t)

theorem treeOk (t) : (tree t).ok 1 ∧ ¬ (tree t).ok 0 ∧ bare (tree t) := by
  induction t with
  | var i =>
    have h := Probes.shape i
    simp [tree,Ty.ok,bare,h.1,h.2.1,h.2.2.1,line]
  | arr s t u v => simp [tree,Ty.ok,bare,line,u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2]
  | all t u => simp [tree,Ty.ok,bare,line,u.1,u.2.1,u.2.2]

theorem treeInj {s t} (e : tree s = tree t) : s = t := by
  induction s generalizing t with
  | var i =>
    cases t with
    | var j => exact congrArg Ty.var (injective (congrArg Ty.all (Ty.arr.inj e).2))
    | _ => simp [tree,line] at e
  | arr a b u v =>
    cases t with
    | arr _ _ =>
      obtain ⟨a,b⟩ := Ty.arr.inj (Ty.arr.inj e).2
      exact congr (congrArg Ty.arr (u a)) (v b)
    | _ => simp [tree,line] at e
  | all a u =>
    cases t with
    | all _ => exact congrArg Ty.all (u (Ty.arr.inj e).2)
    | _ => simp [tree,line] at e

def copy (d j : Nat) (t : Ty) :=
  Ty.all (.arr (.arr (line j) (tree t)) (line d))

theorem copyInj {d i j s t} (e : copy d i s = copy d j t) : i = j ∧ s = t := by
  obtain ⟨a,b⟩ := Ty.arr.inj (Ty.arr.inj (Ty.all.inj e)).1
  exact ⟨injective (congrArg Ty.all a),treeInj b⟩

theorem separate (d i t j) : copy d i t ≠ label j := by
  cases j <;> simp [copy,label,line]

theorem copyData (d j t) :
    (copy d j t).ok 0 ∧ rigid (copy d j t) ∧ width (copy d j t) = d+1 := by
  have a := Probes.shape j
  have b := Probes.shape d
  have c := treeOk t
  refine ⟨?_,Diagonal.unique ?_,?_⟩
  · simp [copy,Ty.ok,a.1,b.1,c.1]
  · simp [copy,bare,Ty.ok,a.2.1,b.2.1,c.2.1,a.2.2.1,b.2.2.1,c.2.2]
  simp [copy,width,b.2.2.2]

inductive Origin (d r : Nat) : Ty → Prop where
  | root : Origin d r (label (d+1+r))
  | step {t} (j) : Origin d r t → Origin d r (copy d j t)

def menuAt (d : Nat) (M : Matrix) : Nat → Can → Prop
  | 0, q => ∃ i, q = PositiveRequests.one (label i)
  | r+1, q => allow d M r q

def menu (d : Nat) (M : Matrix) : Policy :=
  fun i q => ∀ r, Origin d r i → menuAt d M r q

theorem atRoot (d M r q) :
    menu d M (label (d+1+r)) q ↔ menuAt d M r q := by
  refine ⟨fun p => p r .root,?_⟩
  intro h l p
  generalize e : label (d+1+r) = t at p
  cases p with
  | root => exact (show r = l by have := injective e; omega) ▸ h
  | step j _ => exact False.elim (separate _ _ _ _ e.symm)

theorem atCopy (d M j t q) :
    menu d M (copy d j t) q ↔ menu d M t q := by
  refine ⟨fun p r h => p r (.step j h),?_⟩
  intro h r p
  generalize e : copy d j t = a at p
  cases p with
  | root => exact False.elim (separate _ _ _ _ e)
  | step l u =>
    obtain ⟨_,rfl⟩ := copyInj e
    exact h r u

theorem slots (d M) : options (menu d M) (label (d+1)) := atRoot d M 0

theorem exact (d M) : exactLabels (menu d M) d M := by
  intro r q
  have t := atRoot d M (r+1) q
  rw [show d+1+(r+1) = d+r+2 by omega] at t
  exact t

theorem broad {d t r} (v : Origin d r t) :
    t.ok 0 ∧ rigid t ∧ d < width t := by
  cases v with
  | root =>
    have y := Probes.shape (d+1+r)
    refine ⟨y.1,Diagonal.unique ⟨y.2.1,y.2.2.1⟩,?_⟩
    simp only [label,width,y.2.2.2]
    omega
  | @step u j h =>
    have y := copyData d j u
    exact ⟨y.1,y.2.1,y.2.2 ▸ Nat.lt_succ_self _⟩

theorem unrestricted (d M t) (h : width t ≤ d) : ∀ q, menu d M t q :=
  fun _ _ p => False.elim (Nat.not_lt_of_ge h (broad p).2.2)

theorem baseOpen (d M n) (v : 1 ≤ d) : ∀ q, menu d M (other n) q := by
  apply unrestricted
  unfold other
  split <;> simp [I,vv,width,v]

theorem narrow {c r} (d M) (a : Probes.limit c ≤ d) (b : Probes.limit r ≤ d) :
    CarrierAmplification.menu (menu d M) c r := by
  intro i miss q l p
  obtain ⟨o,h,w⟩ := broad p
  exact False.elim (miss ⟨o,h,Nat.lt_of_le_of_lt a w,Nat.lt_of_le_of_lt b w⟩)

theorem setup {n c r m} (o : n.ok 0)
    (h : Has 0 [] c (.arr (PredicateChoices.F m n) n)) (d M)
    (a : Probes.limit c ≤ d) (b : Probes.limit r ≤ d) (v : 1 ≤ d) :
    Setting (menu d M) n (label (d+1)) c r m :=
  ⟨o,legalLabel _,slots _ _,narrow _ _ a b,baseOpen _ _ _ v,h⟩

noncomputable def route (d j : Nat) : Route := by
  classical
  exact fun i => if h : ∃ u : Ty, u.ok 0 ∧ copy d j u = i then some (Classical.choose h)
    else none

theorem routeAt {d j i t} : route d j i = some t ↔ t.ok 0 ∧ copy d j t = i := by
  classical
  unfold route
  split
  next h =>
    have p := Classical.choose_spec h
    constructor
    · intro e; exact Option.some.inj e ▸ p
    rintro ⟨_,rfl⟩
    exact congrArg some (copyInj p.2).2
  next h => exact ⟨by simp,fun l => False.elim (h ⟨t,l⟩)⟩

theorem avoid {S : Ty → Prop} {d j} (M)
    (outside : ∀ t : Ty, t.ok 0 → ¬ S (copy d j t)) :
    Moves (menu d M) S (route d j) := by
  constructor
  · intro i _ h
    cases e : route d j i with
    | none => rfl
    | some t =>
      obtain ⟨o,rfl⟩ := routeAt.mp e
      exact False.elim (outside _ o h)
  · intro i _ q g t e
    obtain ⟨o,rfl⟩ := routeAt.mp e
    exact ⟨o,(atCopy _ _ _ _ _).mp g⟩
  intro t o q g
  exact ⟨_,(copyData d j t).1,(atCopy _ _ _ _ _).mpr g,routeAt.mpr ⟨o,rfl⟩⟩

end F17.LimitChoices
