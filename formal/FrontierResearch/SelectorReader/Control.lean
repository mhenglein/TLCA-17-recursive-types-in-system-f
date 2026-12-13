import FrontierResearch.SelectorReader.Programs
import FrontierResearch.SelectorReader.Pairing

namespace F17.SelectorReader.Control
open Pure.Model
open Diagonal (Assign fill legal critical safe)
open Carrier
open FiniteSelectors.Carrier (body handler payload)
open Tags (ap cp absD constFin eval)

def index : Nat → Slot
  | 0 => .one
  | _ => .read

def τ : Assign := fun i => ty (index i)
def σ : Tags.Assignment := fun i => Q (index i)
def splitB := Ty.all (.arr (.arr (.var 1) (.var 0)) (.var 0))
def hole := Ty.all (body (.arr (splitB.liftAt 0) (.var 0)))

theorem legalTags : legal τ := fun i => (shape (index i)).1

theorem site :
    Has 2 [.all Diagonal.Pattern.B] (.inst (.var 0) splitB) (Ty.put 0 splitB Diagonal.Pattern.B) ∧
    Has 2 [.all Diagonal.Pattern.B] (.inst (.var 0) hole) (Ty.put 0 hole Diagonal.Pattern.B) ∧
    critical M true hole Diagonal.Pattern.B ∧ fill τ hole 0 = M ∧
    fill τ splitB 0 = B ∧ fill τ (.var 1) 0 = B :=
  ⟨.inst (.var rfl) (by simp [splitB,Ty.ok]),
    .inst (.var rfl) (by simp [hole,splitB,body,handler,payload,P,Ty.ok,Ty.liftAt]),
    ⟨⟨by simp [hole],τ,legalTags,rfl⟩,fun _ => by decide,
      by simp [safe,Diagonal.Pattern.B,Instances.sign]⟩,rfl,rfl,rfl⟩

def SiteAt (W : Policy) :=
  agrees W τ σ ∧ W B (interp W (.var 1) σ) ∧
    W B (interp W splitB σ) ∧ W M (interp W hole σ) ∧
    ∀ ρ, agrees W τ ρ → ∀ v, holds W (.all Diagonal.Pattern.B) ρ v → ∀ t,
      holds W (Ty.put 0 t Diagonal.Pattern.B) ρ (ap v (tag t (coded τ)))

theorem siteAt {W} (p : accepts W W) (u : agrees W τ σ) : SiteAt W :=
  ⟨u,p legalTags u (.var 1),p legalTags u splitB,p legalTags u hole,
    fun _ h _ v => instantiate p legalTags h v⟩

theorem activated (k : Keys M) :
    SiteAt policy ∧ SiteAt (after k (start k.a Programs.codeM)) := by
  have s := policies k freeM okM safeM covered Programs.codeHas
  have m : agrees policy τ σ := fun j => own (index j)
  have ne (i) : ty i ≠ M := by cases i; exact Ne.symm freeM.1; exact Ne.symm freeM.2
  exact ⟨siteAt s.1 m,siteAt s.2.2 (fun j =>
    ⟨m j,fun e => False.elim (ne (index j) e)⟩)⟩

/-- B actually carries a visible non-bottom value. A free good candidate
such as small cannot be admitted unchanged at this tag. -/
def returnI := Tm.gen (.lam (.arr I (.var 0)) (.app (.var 0) ident))

theorem returnHas : Has 0 [] returnI B :=
  .gen (.lam ⟨Stream.larger (shape .one).1,Nat.zero_lt_succ _⟩
    (.app (a := I) (.var rfl)
      (.gen (.lam (Nat.zero_lt_succ _) (.var rfl)))))

theorem notSmall : ¬ small.holds (raw I returnI) := by
  let v := absD (fun x => x)
  let u := absD (fun _ => v)
  have cv : Closed v := Tags.closedAbs Tags.Boundary.finId (fun _ h => h)
  have ci : Closed (code I) := cp _
  have c : Clean v := by
    intro t h
    have a : ap v tick .ground :=
      ⟨[challenge t],h,by intro y m; simp at m; subst y; exact tickSupplies t⟩
    rw [show v = absD (fun x => x) from rfl,eval Tags.Boundary.finId
      (show Closed tick from cp _)] at a
    exact Tags.noGround _ a
  intro h
  have w := (((below.app h (tagLegal I)).app ⟨cv,.inl c⟩).app (tagLegal I)).app (tagLegal I)
  have z : ap (ap (ap (ap (raw I returnI) (code I)) v) (code I)) (code I) = code I := by
    change ap (ap (ap (ap (absD (fun _ => absD (fun x => ap x u))) (code I)) v)
      (code I)) (code I) = code I
    rw [eval (constFin _) ci,eval (Tags.finAp Tags.Boundary.finId (constFin u)) cv]
    have cu : Closed u := Tags.closedAbs (constFin _) (fun _ _ => cv)
    unfold v
    rw [eval Tags.Boundary.finId cu]
    unfold u
    rw [eval (constFin _) ci]
    exact eval Tags.Boundary.finId ci
  rw [z,Tags.apBot,Tags.apBot,Tags.apBot,Tags.apBot] at w
  exact w _ (keyVisible I) Ent.refl

theorem pinned : L .read (raw I returnI) ∧ ¬ policy B small := by
  have p := (original .read _).mpr (by
    rw [fixed (shape .read).1 _ initial (fun _ => Q .one)]
    exact typed before (shape .one).1 (own .one) returnHas)
  exact ⟨p,fun h => notSmall ((h.2 .read rfl _).mpr p)⟩

theorem newCase :
    Has 0 [] Programs.seed M ∧
    Has 0 [] Programs.codeM (.arr (Scott.G M) M) ∧
    Has 0 [] Programs.readM (Interaction.recursion M (Scott.G (.var 0))) ∧
    ∀ c r, Has 0 [] c (.arr (Scott.G M) M) →
      Has 0 [] r (Interaction.recursion M (Scott.G (.var 0))) →
        ¬ Algebra.Law M c r :=
  ⟨Programs.seedHas,Programs.codeHas,Programs.readHas,fun _ _ p q => Programs.excluded p q⟩

end F17.SelectorReader.Control
