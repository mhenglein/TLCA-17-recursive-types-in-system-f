import FrontierResearch.Axes.Order

/-! The value E i detects whether the (zero-based) input position i
is a universal binder. No restriction on types within arrow domains. -/
namespace F17.Axes
open Pure.Model
open Tags (ap absD bot cb token codes basic closedAbs eval constFin holds)
open Positions (big bigAp)

def binder : Ty → Nat → Prop
  | .var _, _ => False
  | .arr _ _, 0 => False
  | .arr _ b, i+1 => binder b i
  | .all _, 0 => True
  | .all b, i+1 => binder b i

theorem skipAp (i x) : ap (E (i+1)) x = E i := by
  funext t
  exact propext ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨[],h,by simp [Fits]⟩⟩

theorem emptyAp : ap (E 0) bot = bot := by
  funext t
  apply propext
  refine ⟨?_,False.elim⟩
  rintro ⟨l,h,k⟩
  exact False.elim (h (List.eq_nil_iff_forall_not_mem.mpr fun a m => k a m))

theorem liveAp {x : D} {a} (h : x a) : ap (E 0) x = big := by
  funext t
  apply propext
  exact ⟨fun _ => trivial,fun _ => ⟨[a],by simp [E,req,dom],
    fun v m => (List.mem_singleton.mp m).symm ▸ h⟩⟩

def test : Tags.Can := ⟨fun x => x = bot ∨ x = Q 0,.inl rfl⟩
def env : Tags.Assignment := fun _ => test
def only : Tags.World := fun i => i = 0
def Pass (t : Ty) := holds codes only t env

theorem extend : Tags.extendAt 0 test env = env := by funext i; cases i <;> rfl

theorem notBig : ¬ test.holds big := by
  rintro (a|a)
  · exact show bot .ground from a ▸ (show big .ground from trivial)
  · exact (primeQ 0).proper (a ▸ (show big .ground from trivial))

theorem notE (i) : ¬ test.holds (E i) := by
  rintro (a|a)
  · exact show bot (token i) from a ▸ (has i i).mpr rfl
  · have r : E i (token 0) := by rw [a]; exact Ent.refl
    have eq := (has i 0).mp r
    subst i
    have v : E 0 (.arr [token 0] .ground) := by simp [E,req,dom]
    rw [a] at v
    obtain ⟨_,m,h⟩ := (requestsTop 0 _).mp v
    rw [List.mem_singleton.mp m] at h
    exact Tags.noGround _ h

theorem rejects (t) : ¬ Pass t big := by
  induction t with
  | var _ => exact notBig
  | arr _ _ _ ih =>
    intro h
    have r := h bot cb (basic _ _ _ _)
    rw [bigAp] at r
    exact ih r
  | all _ ih =>
    intro h
    have r := h 0 rfl test
    rw [bigAp,extend] at r
    exact ih r

theorem available (t) : ∃ x, Closed x ∧ Pass t x ∧ ∃ a, x a := by
  induction t with
  | var _ => exact ⟨Q 0,(primeQ 0).closed,Or.inr rfl,(primeQ 0).live⟩
  | arr a b _ ih =>
    obtain ⟨x,c,r,w⟩ := ih
    obtain ⟨v,h⟩ := w
    refine ⟨absD (fun _ => x),closedAbs (constFin _) (fun _ _ => c),?_,.arr [] v,h⟩
    intro y cy _
    rw [eval (constFin _) cy]
    exact r
  | all b =>
    refine ⟨E 0,(primeE 0).closed,?_,(primeE 0).live⟩
    rintro i (rfl : i = 0) a
    rw [codes.zero,emptyAp]
    exact basic _ _ _ _

theorem passes {t i} (h : binder t i) (ρ) : holds codes only t ρ (E i) := by
  induction t generalizing i ρ with
  | var _ => exact False.elim h
  | arr _ _ _ ih =>
    cases i with
    | zero => exact False.elim h
    | succ i =>
      intro x _ _
      rw [skipAp]
      exact ih h _
  | all _ ih =>
    cases i with
    | zero =>
      rintro _ (rfl : _ = 0) _
      rw [codes.zero,emptyAp]
      exact basic _ _ _ _
    | succ i =>
      intro j w c
      rw [skipAp]
      exact ih h _

theorem required (t i) : Pass t (E i) → binder t i := by
  induction t generalizing i with
  | var _ => exact notE i
  | arr a b _ ih =>
    cases i with
    | zero =>
      intro h
      obtain ⟨x,c,u,_,v⟩ := available a
      have r := h x c u
      rw [liveAp v] at r
      exact rejects b r
    | succ i =>
      intro h
      have r := h bot cb (basic _ _ _ _)
      rw [skipAp] at r
      exact ih i r
  | all b ih =>
    cases i with
    | zero => exact fun _ => trivial
    | succ i =>
      intro h
      have r := h 0 rfl test
      rw [skipAp,extend] at r
      exact ih i r

theorem detects (t i) : Pass t (E i) ↔ binder t i :=
  ⟨required t i,fun h => passes h _⟩

end F17.Axes
