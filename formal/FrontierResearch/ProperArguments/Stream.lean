import FrontierResearch.ProperArguments.Rows

/-! Preserve a countable family of free rows while following
one failure down the result side of a type. -/
namespace F17.ProperArguments
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project after)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
open ChildChoices (up low plain plainLow noMark typeCopy applyCopy pull
  markers mark full every lower diag gates column point gateOut entry missing outside)
variable {m : Policy} {K L : Test → Prop} {X U V : Test} {e d : Tm} {f : Node → Node}
variable {σ : Assign} {x y z : SetD}
variable {r : Frame t}
open ChildChoices (test below)

variable {p : Bool}
open ChildChoices (stamp inject Matrix targets source gate entry markAt)

variable {b u : Ty} {k : Nat} {ρ : Nat → Nat} {D : Rows → Rows}

def weave (Y Z : Rows) : Rows := fun i => if i % 2 = 0 then Y (i / 2) else Z (i / 2)
theorem evenRow (Y Z i) : weave Y Z (2*i) = Y i := by
  simp only [weave,if_pos (show 2*i % 2 = 0 by omega),show 2*i/2 = i by omega]
theorem oddRow (Y Z i) : weave Y Z (2*i+1) = Z i := by
  simp only [weave,if_neg (show ¬ (2*i+1) % 2 = 0 by omega),show (2*i+1)/2 = i by omega]

def allBad (U : Test) (Y : Rows) := ∀ i, ¬ U.holds (Y i)
theorem trials (m t n) : allBad (J m t) (fun _ => trial n) :=
  fun _ h => noLeaf _ _ h _ rfl

theorem mixed {Y Z} (c : allBad U Y) (h : allBad U Z) : allBad U (weave Y Z) := by
  intro i
  unfold weave
  split
  · exact c _
  exact h _

def free (D : Rows → Rows) (ρ : Nat → Nat) := ∀ Y i, D Y (ρ i) = Y i

def outer (m : Policy) (t : Ty) := menu (several m) (outside (J (several m) t))
noncomputable def widen (m : Policy) (t : Ty) (e f Y) :=
  enlarge (J (several m) t) (pack t e f Y)

theorem fixed (h : U.holds x) : enlarge U x = U := by
  have a : (enlarge U x).holds = U.holds := by
    funext y;apply propext
    exact ⟨fun p => p.elim id (fun w => U.smaller w h),Or.inl⟩
  cases U;unfold enlarge at *;simp only at a;congr

theorem addSame (k : Nat) (X : Test) (σ) : add k X σ k = X := by simp [add]

theorem larger (k : Nat) (U : Test) (x σ) :
    extendsAt (add k (enlarge U x) σ) (add k U σ) k := by
  refine ⟨fun i h => by simp [add,h],?_⟩
  rw [addSame,addSame]
  exact fun _ => Or.inl

def recordAt (ambient : Policy) (m : Policy) (t : Ty) (e : Tm) (f : Node → Node)
    (b : Ty) (k : Nat) (σ : Assign) (x : SetD) (ρ : Nat → Nat) :=
  (interp ambient b (add k (J (several m) t) σ)).holds x ∧
  ∀ Y, allBad (J m t) Y → ∃ Z, (∀ i, Z (ρ i) = Y i) ∧
    ¬ (interp ambient b (add k (widen m t e f Z) σ)).holds x

noncomputable abbrev recorded (m t) := recordAt (outer m t) m t

inductive AtArgument (l : Policy) (U : Test) (b : Ty) (k : Nat) (σ : Assign) (x : SetD) :
    Ty → Nat → Assign → SetD → Prop where
  | now {t y : _} : sub x (needs y) → ¬ (interp l t (add k U σ)).holds (call y x) →
      AtArgument l U b k σ x (.arr b t) k σ y
  | later {t u j τ y z : _} : sub z (needs y) → (interp l u (add j U τ)).holds z →
      AtArgument l U b k σ x t j τ (call y z) →
      AtArgument l U b k σ x (.arr u t) j τ y
  | poly {t j τ y L V : _} : l.permits L V →
      AtArgument l U b k σ x t (j+1) (front V τ) (atType y L) →
      AtArgument l U b k σ x (.all t) j τ y


theorem noLast (a : Embeds 0 (T t) t e d) (g : Select e d f) (c : free D ρ)
    (n : ¬ (J (several m) t).holds x)
    (h : ∀ Y, allBad (J m t) Y → (widen m t e f (D Y)).holds x) : False := by
  have p (i : Nat) : sub x (pack t e f (D (fun _ => trial i))) :=
    Or.resolve_left (h _ (trials m t i)) n
  obtain ⟨v,b⟩ := badProjection a g (p 0) n (ρ 0)
  have w := projectRow a g (p 1) (ρ 0)
  rw [c] at v w
  apply b
  apply (J m t).smaller _ (J m t).empty
  intro z r
  have eq := (show z = leaf 0 from v z r).symm.trans (w z r)
  have : (0:Nat) = 1 := congrArg Prod.fst eq
  contradiction

theorem descendAt {ambient : Policy} (a : Embeds 0 (T t) t e d) (g : Select e d f) (c : free D ρ)
    (n : ¬ (interp ambient b (add k (J (several m) t) σ)).holds x)
    (h : ∀ Y, allBad (J m t) Y →
      (interp ambient b (add k (widen m t e f (D Y)) σ)).holds x) :
    ∃ u j τ y φ, AtArgument ambient (J (several m) t) u j τ y b k σ x ∧
      recordAt ambient m t e f u j τ y φ := by
  induction b generalizing D ρ k σ x with
  | var i =>
    rw [interp] at n
    simp only [interp] at h
    by_cases v : i = k
    · subst i
      rw [addSame] at n
      simp only [addSame] at h
      exact False.elim (noLast a g c n h)
    have l := h _ (trials m t 0)
    unfold widen at l
    rw [(larger k _ _ σ).1 i v] at l
    exact False.elim (n l)
  | all b ih =>
    rw [interp] at n
    obtain ⟨A,p⟩ := Classical.not_forall.mp n
    obtain ⟨X,q⟩ := Classical.not_forall.mp p
    obtain ⟨w,v⟩ := Classical.not_imp.mp q
    simp only [← next] at v
    obtain ⟨u,j,τ,y,φ,l,s⟩ := ih c v (fun Y r => by rw [next];exact h Y r _ _ w)
    exact ⟨u,j,τ,y,φ,.poly w l,s⟩
  | arr u b _ ih =>
    rw [interp] at n
    obtain ⟨y,p⟩ := Classical.not_forall.mp n
    obtain ⟨q,v⟩ := Classical.not_imp.mp p
    let z := trim x y
    have o := (interp _ _ _).smaller (x:=z) (fun _ e => e.1) q
    have l : ¬ (interp ambient b (add k (J (several m) t) σ)).holds (call x z) :=
      by unfold z;rwa [trimmed]
    by_cases r : ∀ Y, allBad (J m t) Y → ∃ Z, allBad (J m t) Z ∧
        ¬ (interp ambient u (add k (widen m t e f (D (weave Y Z))) σ)).holds z
    · refine ⟨u,k,σ,z,fun i => ρ (2*i),.now (fun _ k => k.2) l,o,?_⟩
      intro Y good
      obtain ⟨Z,_,p⟩ := r Y good
      exact ⟨_,fun i => (c _ _).trans (evenRow Y Z i),p⟩
    obtain ⟨Y,w⟩ := Classical.not_forall.mp r
    obtain ⟨v',p'⟩ := Classical.not_imp.mp w
    have c' : free (fun Z => D (weave Y Z)) (fun i => ρ (2*i+1)) :=
      fun Z i => (c _ _).trans (oddRow Y Z i)
    obtain ⟨d,j,τ,w,φ,l',s⟩ := ih c' l (fun Z b =>
      h _ (mixed v' b) _ (Classical.byContradiction (fun bad => p' ⟨Z,b,bad⟩)))
    exact ⟨d,j,τ,w,φ,.later (fun _ e => e.2) o l',s⟩

theorem descend (a : Embeds 0 (T t) t e d) (g : Select e d f) (c : free D ρ)
    (n : ¬ (interp (outer m t) b (add k (J (several m) t) σ)).holds x)
    (h : ∀ Y, allBad (J m t) Y →
      (interp (outer m t) b (add k (widen m t e f (D Y)) σ)).holds x) :
    ∃ u j τ y φ, AtArgument (outer m t) (J (several m) t) u j τ y b k σ x ∧
      recorded m t e f u j τ y φ :=
  descendAt a g c n h

end F17.ProperArguments
