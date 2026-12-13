import FrontierResearch.SelectorArrows.Programs
import FrontierResearch.SelectorArrows.Boundary

/-! The arrow (I → K) → (S₃ → S₃) occurs at both signs. Test the
same component as a whole variable and with holes in both branches. -/
namespace F17.SelectorArrows.Control
open Pure.Model Diagonal ProperSubtree Carrier
open FiniteSelectors.Carrier (body handler payload)
open Tags (ap)

def left := Tree.arr (.atom 1) (.atom 2)
def right := Boundary.endo (.atom 3)
def sample := Tree.arr left right
def J := tags (M sample)

theorem exactTags :
    J = [sample,left,right,.atom 1,.atom 2,.atom 3,.atom 3,
         sample,left,right,.atom 1,.atom 2,.atom 3,.atom 3] := rfl

def index : Nat → Tree
  | 0 => .atom 1
  | 1 => .atom 2
  | 2 => .atom 3
  | _ => sample

def τ : Assign := fun j => ty (index j)
def σ : Tags.Assignment := fun j => Q J (index j)
def splitTree := Ty.arr (.arr (.var 0) (.var 1)) (.arr (.var 2) (.var 2))
def hole := Ty.all (body (.arr (splitTree.liftAt 0) (.var 0)))

theorem legalTags : legal τ := fun i => (shape (index i)).1

theorem site :
    Has 4 [.all Pattern.B] (.inst (.var 0) splitTree) (Ty.put 0 splitTree Pattern.B) ∧
    Has 4 [.all Pattern.B] (.inst (.var 0) hole) (Ty.put 0 hole Pattern.B) ∧
    critical (M sample) true hole Pattern.B ∧ fill τ hole 0 = M sample ∧
    fill τ splitTree 0 = ty sample ∧ fill τ (.var 3) 0 = ty sample :=
  ⟨.inst (.var rfl) (by simp [splitTree,Ty.ok]),
    .inst (.var rfl) (by simp [hole,splitTree,body,handler,payload,P,Ty.ok,Ty.liftAt]),
    ⟨⟨by simp [hole],τ,legalTags,rfl⟩,fun _ => by decide,
      by simp [safe,Pattern.B,Instances.sign]⟩,rfl,rfl,rfl⟩

def SiteAt (W : Policy) :=
  agrees W τ σ ∧ W (ty sample) (interp W (.var 3) σ) ∧
    W (ty sample) (interp W splitTree σ) ∧ W (M sample) (interp W hole σ) ∧
    ∀ ρ, agrees W τ ρ → ∀ v, holds W (.all Pattern.B) ρ v → ∀ t,
      holds W (Ty.put 0 t Pattern.B) ρ (ap v (tag t (coded τ)))

theorem siteAt {W} (p : accepts W W) (u : agrees W τ σ) : SiteAt W :=
  ⟨u,p legalTags u (.var 3),p legalTags u splitTree,p legalTags u hole,
    fun _ h _ v => SelectorUnions.instantiate p legalTags h v⟩

theorem checkedSite {c a} (p : Has 0 [] c (.arr a (M sample))) :
    SiteAt (policy J) ∧ SiteAt (add (policy J) (M sample) (start (M sample) c)) := by
  have s := policies (Carrier.valid sample) (safeM sample) (covered sample) p
  have m : agrees (policy J) τ σ := fun j => own J (index j)
  exact ⟨siteAt s.1 m,siteAt s.2.2 (fun j =>
    ⟨m j,fun e => False.elim (Carrier.distinct sample (index j) e.symm)⟩)⟩

theorem activated :
    SiteAt (policy J) ∧ SiteAt (add (policy J) (M sample)
      (start (M sample) (Programs.codeM sample))) :=
  checkedSite (Programs.codeHas sample)

theorem branches : left ∈ J ∧ right ∈ J :=
  children (ready (covered sample)).before (active sample)

theorem changed (K) :
    Closed (Boundary.pulse (.atom 3)) ∧
    (Q J (.atom 1)).holds (Boundary.pulse (.atom 3)) ∧
    ¬ (FiniteSelectors.Q K 1).holds (Boundary.pulse (.atom 3)) ∧
    ¬ accepts (Boundary.stale J K) (Boundary.stale J K) :=
  ⟨Boundary.closedPulse _,(Boundary.cross _ J K).1.mpr branches.2,
    (Boundary.cross _ J K).2,Boundary.staleFailure branches.2 K⟩

/-- Isolate the change at S₃ → S₃ while retaining all the leaf tags. -/
theorem compareTags :
    (Q [left,right,.atom 1,.atom 2,.atom 3] (.atom 1)).holds (Boundary.pulse (.atom 3)) ∧
    ¬ (Q [left,.atom 1,.atom 2,.atom 3] (.atom 1)).holds (Boundary.pulse (.atom 3)) := by
  constructor
  · apply (Boundary.cross _ _ []).1.mpr
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  intro p
  have y := (Boundary.cross _ _ []).1.mp p
  simp only [List.mem_cons,List.not_mem_nil,or_false] at y
  rcases y with e|e|e|e
  · exact (by decide : ty right ≠ ty left) (congrArg ty e)
  · cases e
  · cases e
  · cases e

theorem missing : ∀ V, ¬ accepts (policy [sample]) V := by
  intro V h
  have e := (children (a := left) (b := right) h (List.mem_singleton.mpr rfl)).1
  have k : ty left = ty sample := congrArg ty (List.mem_singleton.mp e)
  exact (by decide : ty left ≠ ty sample) k

theorem outside :
    (∀ l, ¬ covers (upward l) true (M sample)) ∧
    (∀ t, ¬ covers (Exact.scope t) true (M sample)) ∧
    ¬ covers FiniteSelectors.selectors true (M sample) ∧ ¬ bare (M sample) ∧
    ¬ Returning.eligible (M sample) ∧ ¬ MIterator.Shape true (body (arg sample)) ∧
    ¬ Fibre.Body (body (arg sample)) := by
  obtain ⟨a,b,c,d⟩ := Carrier.outside left right
  have h : ¬ MIterator.Shape true (body (arg sample)) := by
    intro p
    have k := Example.required p
    simp [sample,body,handler,payload,P,Ty.liftAt,arg,ty,left,right,Boundary.endo,
      FiniteSelectors.sel,FiniteSelectors.spine,Example.nonreturn,Returning.endsAt] at k
  refine ⟨a,b,c,d,?_,h,fun t => h (MIterator.simple t _)⟩
  simp [sample,M,body,handler,payload,P,Ty.liftAt,arg,ty,left,right,Boundary.endo,
    FiniteSelectors.sel,FiniteSelectors.spine,Returning.eligible,Returning.vary,Returning.endsAt]

theorem extendsPrevious {n p} (z : covers FiniteSelectors.selectors p n) : covers members p n := by
  apply (coverTest (members p) p n).mpr
  intro t m o
  obtain ⟨s,e⟩ := (coverTest (FiniteSelectors.selectors p) p n).mp z t m o
  exact ⟨.atom s,e⟩

/-- A closed safe binder can still be outside the grammar. -/
def beyond := Ty.all (.arr (.arr I (.var 0)) (.var 0))

theorem limitCase :
    Ty.ok 0 beyond ∧ check true (.arr beyond I) ∧
    ¬ covers members true (.arr beyond I) ∧ parse beyond = none := by
  have u : Ty.ok 0 beyond := ⟨⟨Stream.larger (shape (.atom 1)).1,Nat.zero_lt_succ _⟩,
    Nat.zero_lt_succ _⟩
  have k : parse beyond = none := rfl
  refine ⟨u,?_,?_,k⟩
  · simp [beyond,I,check,safe,Instances.sign]
  intro v
  obtain ⟨i,e⟩ := v.1.1 u
  have h := (parse_eq _ _).mpr e
  rw [k] at h
  cases h

theorem newCase :
    Has 0 [] (Programs.seed sample) (M sample) ∧
    Has 0 [] (Programs.codeM sample) (.arr (Scott.G (M sample)) (M sample)) ∧
    Has 0 [] (Programs.readM sample) (Interaction.recursion (M sample) (Scott.G (.var 0))) ∧
    ∀ c r, Has 0 [] c (.arr (Scott.G (M sample)) (M sample)) →
      Has 0 [] r (Interaction.recursion (M sample) (Scott.G (.var 0))) →
        ¬ Algebra.Law (M sample) c r :=
  ⟨Programs.seedHas _,Programs.codeHas _,Programs.readHas _,
    fun _ _ p q => Programs.excluded _ p q⟩

end F17.SelectorArrows.Control
