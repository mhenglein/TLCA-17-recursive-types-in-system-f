import FrontierResearch.MarkedObservations.Bit

/-! At each term slot we can follow the result or one demanded
token. Identical demands give the same test. Only entering a
demand changes sign. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

variable {H : Heads}


def member {A : Type} (x : A) (l : Bag A) := ∃ k, bag k = l ∧ x ∈ k

theorem fitsMembers {A : Type} (P : Pred A) (l : Bag A) :
    fits P l ↔ ∀ x, member x l → P x := by
  constructor
  · rintro h x ⟨k,rfl,v⟩
    exact (fitsAt _ _).mp h _ v
  intro h
  obtain ⟨k,rfl⟩ := listRep l
  exact (fitsAt _ _).mpr fun x e => h x ⟨_,rfl,e⟩

def wants (H : Heads) (p x) := member x (H.w.tm.arg p)

theorem arrTest (m : Menu H) (a b σ p) :
    interp m (.arr a b) σ p ↔
    ((∀ x, wants H p x → interp m a σ x) → interp m b σ (H.w.tm.result p)) := by
  simp only [interp,fitsMembers,wants]

/-- A visit includes the current head, even at a universal. -/
inductive Visit (H : Heads) : Ty → H.w.D → Bool → Nat → Prop where
  | root {t p} : Visit H t p true (H.name p)
  | left {a b p q u n} (d : wants H p q) (h : Visit H a q u n) :
      Visit H (.arr a b) p (!u) n
  | right {a b p u n} (h : Visit H b (H.w.tm.result p) u n) :
      Visit H (.arr a b) p u n
  | all {b p u n} (h : Visit H b (H.w.ty.result p) u n) :
      Visit H (.all b) p u n

def seen (H : Heads) (t p n) := ∃ u, Visit H t p u n
def consistent (H : Heads) (t p) (s : SetN) :=
  ∀ n, s n → ∀ u v, Visit H t p u n → Visit H t p v n → u = v

/-- Separate the live heads of the result and of the different
domain demands at every arrow, ignoring repeated identical tokens. -/
def apart (H : Heads) (s : SetN) : Ty → H.w.D → Prop
  | .var _, _ => True
  | .all b, p => apart H s b (H.w.ty.result p)
  | .arr a b, p =>
    apart H s b (H.w.tm.result p) ∧
    (∀ q, wants H p q → apart H s a q) ∧
    (∀ n, s n → ∀ q, wants H p q → seen H a q n →
      ¬ seen H b (H.w.tm.result p) n) ∧
    (∀ n, s n → ∀ q r, wants H p q → wants H p r →
      seen H a q n → seen H a r n → q = r)

theorem oneSign {t p s} (v : apart H s t p) : consistent H t p s := by
  induction t generalizing p with
  | var i =>
    intro n _ u w a b
    cases a; cases b; rfl
  | all b h =>
    intro n l
    have sub (u) (k : Visit H (.all b) p u n) : Visit H b (H.w.ty.result p) u n := by
      cases k with
      | root => rw [← H.gen p]; exact .root
      | all q => exact q
    exact fun u w x y => h v n l u w (sub u x) (sub w y)
  | arr a b i j =>
    obtain ⟨g,h,o,y⟩ := v
    intro n l
    have sub (u) (k : Visit H (.arr a b) p u n) :
        Visit H b (H.w.tm.result p) u n ∨ ∃ q, wants H p q ∧ Visit H a q (!u) n := by
      cases k with
      | root => left;rw [← H.arr p];exact .root
      | right q => exact .inl q
      | left d q => exact .inr ⟨_,d,by simpa using q⟩
    intro u w x z
    rcases sub _ x with f|⟨q,d,f⟩ <;> rcases sub _ z with r|⟨k,e,r⟩
    · exact j g n l u w f r
    · exact False.elim (o n l _ e ⟨_,r⟩ ⟨_,f⟩)
    · exact False.elim (o n l _ d ⟨_,f⟩ ⟨_,r⟩)
    · have eq := y n l _ _ d e ⟨_,f⟩ ⟨_,r⟩
      subst k
      simpa using i (h q d) n l _ _ f r

end F17.MarkedObservations
