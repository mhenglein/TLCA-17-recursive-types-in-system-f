import FrontierResearch.FiniteExceptions.Controls

/-! Application on arbitrary token sets. We retain the
multiset semantics for abstraction and open conversion. -/
namespace F17.SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

abbrev SetD := Pred Node
abbrev SetL := Pred Nat
abbrev E (A : Type) := Nat → Pred A
def void (A : Type) : E A := fun _ => nothing _
def sub {A} (p q : Pred A) := ∀ x, p x → q x
variable {A B : Type} {s t : Ty}

def run (w : Slot A B) (f : Pred B) (x : Pred A) : Pred B :=
  fun z => ∃ k, f (w.code k z) ∧ fits x k

noncomputable abbrev call := run forest.tm
noncomputable abbrev atType := run forest.ty

def liftEnv (ρ : E A) : ExactResources.Env A Trivial := fun i => offer _ (ρ i)

noncomputable def read (ξ : E Nat) (ρ : E Node) (m : Tm) : SetD :=
  fun z => val forest m (liftEnv ξ) (liftEnv ρ) z 0
noncomputable def closed (m : Tm) := read (void _) (void _) m

theorem zero (x : Trivial) : x = 0 := by cases x; rfl

theorem wrapped (f : Value A Trivial) : offer Trivial (fun z => f z 0) = f := by
  funext z i;rw [zero i];simp [offer]

theorem liftFront (x : Pred A) (ρ : E A) :
    liftEnv (front x ρ) = front (offer _ x) (liftEnv ρ) := by
  funext i;cases i <;> rfl

theorem applyAt (w : Slot A B) (f : Value B Trivial) (x : Value A Trivial) :
    (fun z => ap w f x z 0) = run w (fun z => f z 0) (fun z => x z 0) := by
  funext z
  apply propext
  simp only [ap,run,fits,wrapped]
  constructor
  · rintro ⟨k,i,j,p,q,_⟩
    rw [zero i] at p
    rw [zero j] at q
    exact ⟨k,p,q⟩
  rintro ⟨k,p,q⟩;exact ⟨k,0,0,p,q,rfl⟩

theorem applyOffer (w : Slot A B) (f : Value B Trivial) (x : Pred A) :
    run w (fun z => f z 0) x = fun z => ap w f (offer _ x) z 0 := by
  rw [applyAt];simp [offer]

def tag : Ty → E Nat → SetL
  | .var i, ξ => ξ i
  | _, _ => nothing _

variable (ξ : E Nat) (ρ : E Node)

theorem readVar (i) : read ξ ρ (.var i) = ρ i := by
  funext z;simp [read,val,liftEnv,offer]

theorem readApp (m x) : read ξ ρ (.app m x) = call (read ξ ρ m) (read ξ ρ x) := by
  unfold read call
  rw [← applyAt]
  rfl

theorem readInst (m t) : read ξ ρ (.inst m t) = atType (read ξ ρ m) (tag t ξ) := by
  unfold read atType
  rw [applyOffer]
  have e : ExactResources.noneV Nat Trivial = offer Trivial (nothing Nat) := by
    funext x i;simp [ExactResources.noneV,offer,nothing]
  cases t <;> simp only [val,ExactResources.tag,tag,e,liftEnv]

theorem readLam (t m x) : call (read ξ ρ (.lam t m)) x = read ξ (front x ρ) m := by
  unfold read call
  rw [applyOffer,liftFront]
  exact congrArg (fun f : Value Node Trivial => fun z => f z 0)
    (ExactResources.lam forest (liftEnv ξ) (liftEnv ρ) t m (offer _ x))

theorem readGen (m x) : atType (read ξ ρ (.gen m)) x = read (front x ξ) ρ m := by
  unfold read atType
  rw [applyOffer,liftFront]
  exact congrArg (fun f : Value Node Trivial => fun z => f z 0)
    (ExactResources.gen forest (liftEnv ξ) (liftEnv ρ) m (offer _ x))

theorem sound {m l} (h : Conv m l) : read ξ ρ m = read ξ ρ l := by
  unfold read
  rw [ExactResources.sound forest _ _ h]

theorem inverse {e r} (h : Embeds 0 s t e r) (x) :
    call (closed r) (call (closed e) x) = x := by
  have a := sound (void _) (front x (void _)) h.left
  have b (m t) (g : Has 0 [] m t) : read (void _) (front x (void _)) m = closed m := by
    unfold closed read
    rw [ExactResources.independent forest g.bound (ρ := liftEnv (front x (void _)))
      (σ := liftEnv (void _)) (by simp)]
  rwa [readApp,readApp,readVar,b _ _ h.code,b _ _ h.decode] at a

end F17.SuccessorStep
