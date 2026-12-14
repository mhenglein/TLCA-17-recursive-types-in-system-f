import FrontierResearch.ProperArguments.Results

/-! A requested change has to continue at the other end or
be met by one change of opposite sign at the requesting end. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

abbrev Edit (A : Type) := Bool → A → A → Prop
structure Drops (D : Edit A) (m : A → Nat) : Prop where
  less : ∀ {p x y}, D p x y → m y < m x

def rev (f : A → B → Prop) := fun b a => f a b

def first (D : Edit A) (E : Edit B) (f : A → B → Prop) :=
  ∀ {p x y x'}, f x y → D p x x' →
    (∃ y', E p y y' ∧ f x' y') ∨ ∃ x'', D (!p) x' x'' ∧ f x'' y

structure Live (D : Edit A) (E : Edit B) (f : A → B → Prop) : Prop where
  left : first D E f
  right : first E D (rev f)

def seq (f : A → B → Prop) (g : B → C → Prop) := fun x z => ∃ y, f x y ∧ g y z

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop} {m : B → Nat}

theorem Live.flip (u : Live D E f) : Live E D (rev f) := ⟨u.right,u.left⟩

-- f has already been repaired at the intermediate value.
-- If g sends the request back, the roles swap.
theorem cross (w : Drops E m) (i : Live D E f) (j : Live E F g)
    {x y y' z} (a : f x y') (b : g y z) (s : E p y y') :
    (∃ z', F p z z' ∧ seq f g x z') ∨ ∃ x', D (!p) x x' ∧ seq f g x' z := by
  have h := w.less s
  rcases j.left b s with ⟨z',k,v⟩|⟨u,k,v⟩
  · exact .inl ⟨_,k,_,a,v⟩
  rcases i.right a k with ⟨x',l,q⟩|⟨t,l,q⟩
  · exact .inr ⟨_,l,_,q,v⟩
  rw [Bool.not_not] at l
  exact cross w i j q v l
termination_by m y
decreasing_by exact Nat.lt_trans (w.less k) h

theorem glue (w : Drops E m) (i : Live D E f) (j : Live E F g) :
    first D F (seq f g) := by
  rintro p x z x' ⟨y,a,b⟩ s
  rcases i.left a s with ⟨y',k,v⟩|⟨x'',k,v⟩
  · exact cross w i j v b k
  exact .inr ⟨_,k,_,v,b⟩

theorem through (w : Drops E m) (i : Live D E f) (j : Live E F g) :
    Live D F (seq f g) := by
  have eq : rev (seq f g) = seq (rev g) (rev f) := by
    funext z x;apply propext;exact exists_congr fun _ => and_comm
  exact ⟨glue w i j,by rw [eq];exact glue w j.flip i.flip⟩

end F17.MarkerChanges
