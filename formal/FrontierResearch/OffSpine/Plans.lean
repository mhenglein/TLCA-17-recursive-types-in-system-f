import FrontierResearch.OffSpine.Routing

/-! The two counting steps of the attack. All three coordinates of a
word may agree. The only distinctness assumption concerns whole words. -/
namespace F17.OffSpine.Routing
open Arity (Small)
open Diagonal (vv)
open Ty (arr)

structure Word where
  a : Ty
  c : Ty
  d : Ty
  deriving DecidableEq
inductive Port where
  | first | second | third
  deriving DecidableEq
open Port

def index (w : Word) : Ty := arr w.a (arr w.c (arr w.d vv))
def coord (w : Word) : Port → Ty
  | first => w.a
  | second => w.c
  | third => w.d

theorem inj {u v} (h : index u = index v) : u = v := by
  cases u; cases v; simp_all [index]

abbrev Plan := List (Word × Port)

/-- Three equality gates and two endpoint gates per command. -/
def run (w : Word) : Plan → Port
  | [] => first
  | (u,j) :: p =>
      let r := run w p
      if u.a = w.a then
        if u.c = w.c then
          if u.d = w.d then
            if j = first then first else if j = second then second else third
          else r
        else r
      else r

theorem step (w u j p) : run w ((u,j) :: p) = if u = w then j else run w p := by
  by_cases e : u = w
  · subst u; cases j <;> simp [run]
  rw [if_neg e,run]
  by_cases h : u.a = w.a
  · rw [if_pos h]
    by_cases g : u.c = w.c
    · rw [if_pos g,if_neg]
      intro f
      apply e
      cases u; cases w; simp_all
    rw [if_neg g]
  rw [if_neg h]

def commands (xs : List Word) (j : Word → Port) : Plan := xs.map fun w => (w,j w)

theorem lookup {w xs} (j : Word → Port) (h : w ∈ xs) :
    run w (commands xs j) = j w := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    change run w ((a,j a) :: commands xs j) = _
    rw [step]
    split
    · subst a; rfl
    next e => exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

/-- U checks a conjunction for one endpoint chosen separately at each slot.
A common plan turns all of them into one column of the S input. -/
theorem common {k : Nat} {xs : List Word} (len : xs.length = k) (nd : xs.Nodup)
    (act : Plan → Ty → Prop)
    (budget : ∀ p, p.length = k → (∀ e ∈ p, e.1 ∈ xs) → Small k (act p)) :
    ¬∀ w ∈ xs, ∃ b, ∀ p : Plan, p.length = k → (∀ e ∈ p, e.1 ∈ xs) →
      run w p = b → act p (index w) := by
  classical
  intro h
  let j := fun w => if a : w ∈ xs then Classical.choose (h w a) else first
  let p := commands xs j
  have l : p.length = k := by simp [p,commands,len]
  have t : ∀ e ∈ p, e.1 ∈ xs := by
    intro e u
    obtain ⟨w,b,rfl⟩ := List.mem_map.mp u
    exact b
  obtain ⟨s,a,b⟩ := budget p l t
  have sub : xs.map index ⊆ s := by
    intro i v
    obtain ⟨w,g,rfl⟩ := List.mem_map.mp v
    apply b
    apply Classical.choose_spec (h w g) p l t
    exact (lookup j g).trans (dif_pos g)
  have d : (xs.map index).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun {x y} ne eq => ne (inj eq)) nd
  have r := d.length_le_of_subset sub
  rw [List.length_map,len] at r
  omega

theorem distinctPorts {x y : Word} (e : x ≠ y) :
    ∃ b c, coord x b ≠ coord y c := by
  apply Classical.byContradiction
  intro v
  have u (b c) : coord x b = coord y c :=
    Classical.byContradiction fun w => v ⟨b,c,w⟩
  have a := u first first
  have b := u second second
  have d := u third third
  cases x; cases y; simp_all [coord]

/-- H₀ can sample every successful slot at once, using spikes whose
per-letter support is strictly smaller than the batch. -/
theorem sample {xs : List Word} (len : 2 ≤ xs.length) (nd : xs.Nodup) :
    ∃ j : Word → Port, ∀ t, Small xs.length
      (fun i => ∃ w ∈ xs, i = index w ∧ coord w (j w) = t) := by
  have two : ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y := by
    match xs with
    | [] | [_] => simp at len
    | x::y::l =>
      have h := (List.nodup_cons.mp nd).1
      exact ⟨x,by simp,y,by simp,fun e => h (by simp [e])⟩
  obtain ⟨x,a,y,b,e⟩ := two
  obtain ⟨r,s,v⟩ := distinctPorts e
  let j : Word → Port := fun z => if z = x then r else s
  have u : coord x (j x) ≠ coord y (j y) := by simpa [j,Ne.symm e] using v
  refine ⟨j,fun t => ?_⟩
  have miss : ∃ z ∈ xs, coord z (j z) ≠ t := by
    by_cases w : coord x (j x) = t
    · exact ⟨y,b,fun q => u (w.trans q.symm)⟩
    exact ⟨x,a,w⟩
  obtain ⟨z,w,q⟩ := miss
  refine ⟨(xs.erase z).map index,?_,?_⟩
  · rw [List.length_map,List.length_erase_of_mem w]; omega
  rintro _ ⟨i,d,rfl,g⟩
  exact List.mem_map.mpr ⟨i,(List.mem_erase_of_ne (show i ≠ z from
    fun l => q (l ▸ g))).mpr d,rfl⟩

end F17.OffSpine.Routing
