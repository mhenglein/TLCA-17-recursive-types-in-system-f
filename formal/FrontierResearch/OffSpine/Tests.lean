import FrontierResearch.OffSpine.Pairs

/-! A base row can be tested in any query world. Query worlds also
have fresh inputs for S and fresh letters. Only a finite prefix of either
environment may affect any given argument. -/
namespace F17.OffSpine.Transfer
open Pure.Model Arrays
open Diagonal (code other)
open Tags (bot cb cp ap absD closedAp closedAbs constFin eval finAp)
open Pairs (P big)

abbrev World := Option Can
def reach (r s : World) := r = none ∨ r = s
theorem here (r) : reach r r := .inr rfl
theorem via {r s t} (a : reach r s) (b : reach s t) : reach r t := by
  rcases a with e|rfl
  · exact .inl e
  exact b
theorem leaf {q s} (h : reach (some q) s) : s = some q :=
  (h.resolve_left (by simp)).symm

abbrev Labels := Nat → Ty
abbrev Tag := Labels → Ty
abbrev F := Slot → Env → Labels → D
def const (a : Ty) : Tag := fun _ => a
def letter (i : Nat) : Tag := fun l => l i
def lift (x : Row) : F := fun j _ _ => x j
def app (x y : F) : F := fun j e l => ap (x j e l) (y j e l)
def tag (t : Tag) : F := fun _ _ l => code (t l)
def zero := lift (diag bot)
def sameTo {α : Type} (n : Nat) (x y : Nat → α) := ∀ i, i < n → x i = y i
def Uses {α : Type} (n : Nat) (x : Slot → Env → Labels → α) :=
  ∀ j e e' l l', sameTo n e e' → sameTo n l l' → x j e l = x j e' l'
def bounded {α : Type} (w : World) (x : Slot → Env → Labels → α) :=
  ∃ n, (w = none → n = 0) ∧ Uses n x
def closed (x : F) := ∀ j e l, Valid e → Closed (x j e l)
def sound (w : World) (x : F) := (∀ j e l, Closed (x j e l)) ∧ bounded w x

theorem upScope {α w v} {x : Slot → Env → Labels → α} (a : reach w v) (b : bounded w x) :
    bounded v x := by
  obtain ⟨n,f,u⟩ := b
  exact ⟨n,fun e => f (a.elim id (fun h => h.trans e)),u⟩
theorem raised {x} (h : good x) (w) : sound w (lift x) :=
  ⟨fun j _ _ => h j,0,fun _ => rfl,fun _ _ _ _ _ _ _ => rfl⟩
theorem lower {f} (g : sound none f) : ∃ x, good x ∧ f = lift x := by
  obtain ⟨h,n,b,u⟩ := g
  subst_vars
  have z := b rfl
  subst n
  exact ⟨fun j => f j Stream.Raw.empty (Diagonal.base N),
    fun j => h _ _ _,
    funext fun j => funext fun e => funext fun l =>
      u _ _ _ _ _ (fun _ p => False.elim (Nat.not_lt_zero _ p))
        (fun _ p => False.elim (Nat.not_lt_zero _ p))⟩

structure Pred where
  mem : World → Stage → F → Prop
  botMem : ∀ w n, mem w n zero
  mono : ∀ {w v n m x}, reach w v → n ≤ m → mem w n x → mem v m x

def allP : Pred := ⟨fun _ _ _ => True,fun _ _ => trivial,fun _ _ _ => trivial⟩
def down (p : Pred) : Can :=
  ⟨fun n x => p.mem none n (lift x),p.botMem none,fun h => p.mono (here _) h⟩
def root (q : Can) : Pred where
  mem w n f := w = none → ∀ x, f = lift x → q.holds n x
  botMem _ n _ x e := by
    have h : diag bot = x := funext fun j => congrFun (congrFun (congrFun e j)
      Stream.Raw.empty) (Diagonal.base N)
    subst x; exact q.base _
  mono h e p z x r := q.later e (p (h.elim id (fun y => y.trans z)) x r)

theorem downRoot (q) : down (root q) = q := by
  suffices h : (down (root q)).holds = q.holds by
    have extCan : ∀ a b : Can, a.holds = b.holds → a = b := by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e; cases e; rfl
    exact extCan _ _ h
  funext n x; apply propext
  refine ⟨fun v => v rfl x rfl,fun p _ y e => ?_⟩
  have u : x = y := funext fun j => congrFun (congrFun (congrFun e j)
    Stream.Raw.empty) (Diagonal.base N)
  exact u ▸ p

/- The universal test is parametrized by the admissible tags. -/
abbrev Rule := World → Tag → Pred → Prop
abbrev Assign := Nat → Pred
def ext (k : Nat) (c : Pred) (σ : Assign) : Assign := fun i =>
  if i < k then σ i else if i = k then c else σ (i-1)
theorem flip (k c q σ) : ext (k+1) c (ext 0 q σ) = ext 0 q (ext k c σ) := by
  funext i; cases i with
  | zero => simp [ext]
  | succ i =>
    simp [ext]
    split
    · rfl
    · split
      · rfl
      · cases i with
        | zero => omega
        | succ => rfl

def rel (R : Rule) : Ty → Assign → World → Stage → F → Prop
  | .var i, σ, w, n, f => (σ i).mem w n f
  | .arr a b, σ, w, n, f => ∀ v, reach w v → ∀ m, n ≤ m → ∀ x,
      sound v x → rel R a σ v m x → rel R b σ v m (app f x)
  | .all b, σ, w, n, f => ∀ v, reach w v → ∀ m, n ≤ m → ∀ t q,
      R v t q → rel R b (ext 0 q σ) v m (app f (tag t))

theorem nilApp (x) : app zero x = zero :=
  funext fun _ => funext fun _ => funext fun _ => Tags.apBot _
theorem bottom (R a σ w n) : rel R a σ w n zero := by
  induction a generalizing σ w n with
  | var i => exact (σ i).botMem _ _
  | arr a b _ ih => intro v _ m _ x _ _; rw [nilApp]; exact ih _ _ _
  | all b ih => intro v _ m _ t _ _; rw [nilApp]; exact ih _ _ _
theorem persist {R a σ w n x v m} (e : reach w v) (d : n ≤ m)
    (p : rel R a σ w n x) : rel R a σ v m x := by
  cases a with
  | var i => exact (σ i).mono e d p
  | _ => exact fun r h l u => p r (via e h) l (move d u)
def interpret (R : Rule) (a : Ty) (σ : Assign) : Pred := ⟨rel R a σ,bottom R a σ,persist⟩

theorem weaken (W t k c σ) :
    rel W (Ty.liftAt k t) (ext k c σ) = rel W t σ := by
  induction t generalizing k σ with
  | var i =>
    funext world n f; simp only [Ty.liftAt,rel,ext]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => funext world n f; simp only [Ty.liftAt,rel,ha,hb]
  | all b hb => funext world n f; simp only [Ty.liftAt,rel,← flip,hb]

theorem substitute (W t k u σ) :
    rel W (Ty.put k u t) σ = rel W t (ext k (interpret W u σ) σ) := by
  induction t generalizing k σ u with
  | var i =>
    funext world n f
    by_cases h : i < k
    · simp [Ty.put,rel,ext,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,rel,ext,interpret]
      · simp [Ty.put,rel,ext,h,e]
  | arr a b ha hb => funext world n f; simp only [Ty.put,rel,ha,hb]
  | all b hb =>
    have w (q) : interpret W (u.liftAt 0) (ext 0 q σ) = interpret W u σ := by
      unfold interpret; congr 1; exact weaken _ _ _ _ _
    funext world n f; simp only [Ty.put,rel,hb,w,flip]


def legal (a : Letters) := ∀ m, a m ∈ keys m
def lookup (q : Can) (n : Stage) (x : Row) :=
  ∀ a, legal a → ∀ y, good y → q.holds n (act (act x (markTag a)) y)
abbrev Inputs := Slot → Env
abbrev Table := Nat → Labels
def envOK (q : Can) (n : Stage) (e : Inputs) :=
  (∀ j, Valid (e j)) ∧ ∀ i, lookup q n (fun j => e j i)
def tagsOK (l : Table) := ∀ m k, l m k ∈ keys m
def run (x : F) (e : Inputs) (l : Table) : Row := fun j => x j (e j) (l j.1)
def live (q : Can) (n : Stage) (x : F) :=
  ∀ m, n ≤ m → ∀ e l, envOK q m e → tagsOK l → q.holds m (run x e l)
def smooth (x : F) := ∀ j l {f}, Tags.Family f → Tags.Fin (fun a => x j (f a) l)
def single (x : F) :=
  ∃ k : Nat, ∀ j e l r, l k = r k → x j e l = x j e r
def below (x y : F) := ∀ j e l, Valid e → Rows.Below (x j e l) (y j e l)

structure Bound (q : Can) (n : Stage) (x y : F) : Prop where
  cl : closed y
  fin : smooth y
  one : single y
  le : below x y
  ok : live q n y

def safe (q : Can) (n : Stage) (x : F) :=
  live q n x ∧ ∃ y, Bound q n x y

theorem safeZero (q n) : safe q n zero := by
  have h : live q n zero := fun m _ _ _ _ _ => q.base m
  exact ⟨h,zero,fun _ _ _ _ => cb,fun _ _ _ _ => constFin bot,
    ⟨0,fun _ _ _ _ _ => rfl⟩,fun _ _ _ _ => Rows.same _,h⟩

def B (q : Can) : Pred where
  mem _ n x := safe q n x
  botMem _ := safeZero q
  mono := by
    rintro _ _ _ _ _ _ b ⟨v,y,g⟩
    exact ⟨fun l e => v l (move b e),y,{ g with ok := fun l e => g.ok l (move b e) }⟩

/-- At the base use only ordinary constant tags other than the chosen
private tag. At a query, expose the chosen tag only at its answer predicate.
Fresh letter projections use the unrestricted candidate. -/
def policy (y : Row) (i : Ty) : Rule
  | none, t, p => ∃ a, t = const a ∧ a ≠ i ∧ big y (fixed a) (down p)
  | some q, t, p =>
      (∃ a, t = const a ∧ a ≠ i ∧ legal (fixed a)) ∨
      (t = const i ∧ p = B q ∧ big y (fixed i) q ∧ q ≠ top) ∨
      (∃ k, t = letter k ∧ p = allP)

theorem project (y i q k) : policy y i (some q) (letter k) allP :=
  .inr (.inr ⟨k,rfl,rfl⟩)

theorem carry {y i w v t p} (r : reach w v) (h : policy y i w t p) :
    policy y i v t p := by
  rcases r with e|rfl
  · subst w
    cases v with
    | none => exact h
    | some q =>
      obtain ⟨a,b,c,d⟩ := h
      exact .inl ⟨a,b,c,d.1⟩
  exact h

theorem symb {y i q t p} (h : policy y i (some q) t p) :
    (∀ l : Table, tagsOK l → legal (fun m => t (l m))) ∧
    (∃ k : Nat, ∀ l r, l k = r k → t l = t r) := by
  rcases h with ⟨a,rfl,_,b⟩|⟨rfl,_,g,_⟩|⟨k,rfl,_⟩
  · exact ⟨fun _ _ => b,0,fun _ _ _ => rfl⟩
  · exact ⟨fun _ _ => g.1,0,fun _ _ _ => rfl⟩
  exact ⟨fun _ b m => b m k,k,fun _ _ e => e⟩

end F17.OffSpine.Transfer
