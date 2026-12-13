import FrontierResearch.FiniteSelectors.Law

/-! The active tags are exactly the generated strict subtrees of the
carrier. If the carrier itself is generated its tag must remain free. -/
namespace F17.SelectorArrows
open Pure.Model Diagonal ProperSubtree
open FiniteSelectors (sel)

inductive Tree where
  | atom (s : Nat)
  | arr (a b : Tree)

def ty : Tree → Ty
  | .atom s => sel s
  | .arr a b => .arr (ty a) (ty b)

theorem injective {a b} (e : ty a = ty b) : a = b := by
  induction a generalizing b with
  | atom s =>
    cases b with
    | atom t => exact congrArg Tree.atom (FiniteSelectors.injective e)
    | arr => cases e
  | arr x y l r =>
    cases b with
    | atom => cases e
    | arr => exact congr (congrArg Tree.arr (l (Ty.arr.inj e).1)) (r (Ty.arr.inj e).2)

theorem shape (i) : (ty i).ok 0 ∧ ∀ p, check p (ty i) := by
  induction i with
  | atom s => exact ⟨(FiniteSelectors.shape s).1,(FiniteSelectors.shape s).2.2⟩
  | arr a b l r => exact ⟨⟨l.1,r.1⟩,fun p => ⟨l.2 _,r.2 p⟩⟩

def members : Scope := fun _ t => ∃ i, t = ty i
def scope (J : List Tree) : Scope := fun _ t => ∃ i ∈ J, t = ty i
def free (J : List Tree) (t : Ty) := ∀ i ∈ J, t ≠ ty i
def Nested (J : List Tree) := ∀ i ∈ J, ∀ p, covers (scope J) p (ty i)

theorem fresh (J : List Tree) (n : Ty) : ∃ t, Ty.ok 0 t ∧ t ≠ n ∧ free J t := by
  obtain ⟨t,u,v⟩ := spare (n :: J.map ty)
  exact ⟨t,u,fun e => v (List.mem_cons.mpr (.inl e)),
    fun j h e => v (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨j,h,e.symm⟩)))⟩

theorem strict {t n} (h : t ∈ below n) :
    sizeOf t < sizeOf n ∧ ∀ u ∈ below t, u ∈ below n := by
  induction n with
  | var => simp [below] at h
  | arr a b l r =>
    simp only [below,List.mem_cons,List.mem_append,Ty.arr.sizeOf_spec] at h ⊢
    rcases h with rfl|rfl|m|m
    · exact ⟨by omega,fun _ y => .inr (.inr (.inl y))⟩
    · exact ⟨by omega,fun _ y => .inr (.inr (.inr y))⟩
    · obtain ⟨p,q⟩ := l m
      exact ⟨by omega,fun _ y => .inr (.inr (.inl (q _ y)))⟩
    · obtain ⟨p,q⟩ := r m
      exact ⟨by omega,fun _ y => .inr (.inr (.inr (q _ y)))⟩
  | all b ih =>
    simp only [below,List.mem_cons,Ty.all.sizeOf_spec] at h ⊢
    rcases h with rfl|m
    · exact ⟨by omega,fun _ y => .inr y⟩
    obtain ⟨p,q⟩ := ih m
    exact ⟨by omega,fun _ y => .inr (q _ y)⟩

theorem coverTest (P : Ty → Prop) (p n) :
    covers (fun _ => P) p n ↔ ∀ t ∈ below n, t.ok 0 → P t := by
  induction n generalizing p with
  | var => simp [covers,below]
  | arr a b l r =>
    simp only [covers,l,r,below,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨fun v => ⟨v.1.1,v.2.1,v.1.2,v.2.2⟩,fun v => ⟨⟨v.1,v.2.2.1⟩,v.2.1,v.2.2.2⟩⟩
  | all b ih => simp only [covers,ih,below,List.forall_mem_cons]

def arity : Ty → Nat
  | .arr _ t => arity t + 1
  | _ => 0

theorem arity_spine (s) : arity (FiniteSelectors.spine s) = s := by
  induction s <;> simp_all [FiniteSelectors.spine,arity]

/-- Count potential selector inputs and check the entire binder.
When an arrow is encountered at the root, parse its two children. -/
def parse : Ty → Option Tree
  | .var _ => none
  | .all t => if Ty.all t = sel (arity t) then some (.atom (arity t)) else none
  | .arr a b => match parse a, parse b with
    | some i, some j => some (.arr i j)
    | _,_ => none

theorem parse_ty (i) : parse (ty i) = some i := by
  induction i with
  | atom s => simp [ty,sel,parse,arity_spine]
  | arr a b l r => simp only [ty,parse,l,r]

theorem parse_eq (t i) : parse t = some i ↔ t = ty i := by
  refine ⟨?_,fun h => h.symm ▸ parse_ty i⟩
  induction t generalizing i with
  | var => simp [parse]
  | all t =>
    rw [parse]
    split
    · next h => intro v; cases v; exact h
    · simp
  | arr a b l r =>
    rw [parse]
    split
    · next x y u v =>
        intro h
        cases h
        exact congr (congrArg Ty.arr (l _ u)) (r _ v)
    · simp

def tags (n) := (below n).filterMap parse

theorem memTags {i n} : i ∈ tags n ↔ ty i ∈ below n := by
  simp [tags,List.mem_filterMap,parse_eq]

theorem rootFree (n) : free (tags n) n := by
  intro i h e
  have q := (strict (memTags.mp h)).1
  rw [e] at q
  exact Nat.lt_irrefl _ q

theorem listed {n} (z : covers members true n) :
    covers (scope (tags n)) true n ∧ Nested (tags n) := by
  have a := (coverTest (members true) true n).mp z
  have b (u) (m : u ∈ below n) (o : u.ok 0) : scope (tags n) true u := by
    obtain ⟨i,rfl⟩ := a u m o
    exact ⟨i,memTags.mpr m,rfl⟩
  exact ⟨(coverTest (scope (tags n) true) true n).mpr b,
    fun i h p => (coverTest (scope (tags n) true) p _).mpr
      (fun u m => b u ((strict (memTags.mp h)).2 u m))⟩

end F17.SelectorArrows
