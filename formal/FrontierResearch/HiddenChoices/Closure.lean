import FrontierResearch.HiddenChoices.Project

/-! Finite lists can name the closures even when the operations
are not finitary on the lattice of subsets. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests

def item (b : Ty) (d k : Nat) (x : Row) (g : good x) : Entry :=
  (b,d,pack (.var k) 0 ⟨x .main,g _⟩ ⟨x guard,g _⟩)

def emits (W : Policy) (σ : Assignment) (z : Entry) (u : Palette) (r : Index) :=
  ∃ (k : Nat) (x : Row) (g : good x), item z.1 z.2.1 k x g = z ∧
  ∃ (τ : Assignment) (s v : Palette), follows z.2.1 σ τ ∧ τ k = V s v ∧
    contains v u ∧ reaches W z.1 τ x r

def stable (W : Policy) (σ : Assignment) (l : List Entry) (u : Palette) :=
  ∀ z ∈ l, contains (emits W σ z u) u

def closure (W : Policy) (σ : Assignment) (l : List Entry) : Palette := fun r => ∀ u, stable W σ l u → u r
def exceptional (W : Policy) (σ : Assignment) : Family := fun s => ∃ l, closure W σ l = s

theorem rare (W σ) : sparse (exceptional W σ) := enumerate _

theorem closedUnder (W σ l) : stable W σ l (closure W σ l) := by
  rintro z h r ⟨k,x,g,e,τ,s,v,b,w,c,u⟩ t a
  exact a z h r ⟨k,x,g,e,τ,s,v,b,w,fun i j => c i j t a,u⟩

theorem splitList {W σ l m u} :
    stable W σ (l++m) u ↔ stable W σ l u ∧ stable W σ m u := by
  simp only [stable,List.mem_append,or_imp,forall_and]

variable {W : Policy} {s u : Palette} {σ τ : Assignment} {k d : Nat}
  {b : Ty} {x : Row}

theorem sameAbove {ρ} (a : follows d σ τ) (h : follows d σ ρ) : equalAway 0 d τ ρ :=
  fun i e => ((agreesAbove a) i e).symm.trans (agreesAbove h i e)

theorem captures (w : prepared W) (l' : k < d) (a : operation k 0 d b) (g : follows d σ τ)
    (z : τ k = V s s) (c : good x) (h : holds W b τ x) :
    stable W σ [item b d k x c] s := by
  intro p e
  rw [List.mem_singleton.mp e]
  rintro r ⟨k',y,v,j,ρ,t,m,b',x',f,u⟩
  have l := unpack (congrArg (fun p : Entry => p.2.2) j)
  have ke : k' = k := Ty.var.inj l.1
  subst k'
  have o : agrees y x := ⟨congrArg Subtype.val l.2.2.1,congrArg Subtype.val l.2.2.2⟩
  let θ := fun i => if i = k then V s m else τ i
  have ze : θ k = V s m := by simp [θ]
  have v' : equalAway 0 d τ θ := by
    intro i p; simp [θ,show i ≠ k by omega]
  have h' := sameAbove b' g
  have p : equalAway 0 d ρ θ := fun i e => (h' i e).trans (v' i e)
  have j' := duplicate w a p x' ze o u
  exact holdsAt a z h (promote a (fun i e => (v' i e).symm) ze z f j')

theorem keepItem (a : operation k 0 d b) (g : follows d σ τ)
    (z : τ k = V s s) (c : good x) (h : holds W b τ x)
    (m : contains u s) (p : stable W σ [item b d k x c] u)
    {ρ} (e : follows d σ ρ) (v : ρ k = V s u) : holds W b ρ x :=
  retain a (sameAbove g e) z v m h
    (fun _ y => p (item b d k x c) (by simp) _ ⟨k,x,c,rfl,ρ,s,u,e,v,fun _ j => j,y⟩)

end F17.HiddenChoices
