import FrontierResearch.SelectorReader.Guard

/-! Query B repeatedly, then I. The answer must miss some such
observation. Growth prepends a successful observation. -/
namespace F17.SelectorReader
open Pure.Model
open Tags (Can ap bot closedAp cp absD closedAbs constFin eval)
open Tags.Boundary (finId)

def seen : Nat → D → Prop
  | 0, x => ap x (code I) .ground
  | n+1, x => seen n (ap x (code B))

theorem seenMono (n) {x y} (p : below x y) : seen n x → seen n y := by
  induction n generalizing x y with
  | zero => exact p.app (tagLegal I) _ .stop
  | succ _ ih => exact ih (p.app (tagLegal B))

def answer : Can :=
  ⟨fun x => Clean x ∧ ∃ n, ¬ seen n x,
    ⟨fun _ h => h,0,by rw [seen,Tags.apBot]; exact fun h => h⟩⟩

theorem goodAnswer : Good answer.holds := by
  constructor
  · rintro x y p ⟨c,n,h⟩
    exact ⟨p.clean c,n,fun v => h (seenMono n p v)⟩
  exact fun _ _ h => h.1

def branch (x t : D) : D := fun a => t (key I) ∨ (t (key B) ∧ x a)
def grow (x) := absD (branch x)

theorem either {X p q} (a : FiniteAt X p) (b : FiniteAt X q) :
    FiniteAt X (fun Y => p Y ∨ q Y) := by
  rintro (h|h)
  · obtain ⟨u,m,e⟩ := a h
    exact ⟨u,m,fun y f => .inl (e y f)⟩
  obtain ⟨u,m,e⟩ := b h
  exact ⟨u,m,fun y f => .inr (e y f)⟩

theorem finBranch (x) : Tags.Fin (branch x) :=
  fun y a => either (finId y _) (both (finId y _) (constFin x y a))

theorem growClosed {x} (h : Closed x) : Closed (grow x) :=
  closedAbs (finBranch _) (fun _ _ _ _ e p => p.imp_right (And.imp_right (h e)))

theorem finGrow {f : D → D} (g : Tags.Fin f) : Tags.Fin (fun x => grow (f x)) :=
  fun x a => either (constFin (hull (dom a)) x _) (both (constFin (hull (dom a)) x _) (g x _))

theorem cleanGrow (x) : Clean (grow x) := by
  intro t h
  have a : ap (grow x) tick .ground :=
    ⟨[challenge t],h,by intro y m; simp at m; subst y; exact tickSupplies t⟩
  rw [grow,eval (finBranch _) (show Closed tick from cp _)] at a
  have e : Clean tick := tickSmall.clean (fun _ p => p)
  exact a.elim (e _) (fun u => e _ u.1)

theorem seenZero (x) : seen 0 (grow x) := by
  rw [seen,grow,eval (finBranch _) (show Closed (code I) from cp _)]
  exact .inl Ent.refl

theorem seenNext (n x) : seen (n+1) (grow x) = seen n x := by
  rw [seen,grow,eval (finBranch _) (show Closed (code B) from cp _)]
  have e : branch x (code B) = x := by
    funext a
    simp [branch,show B ≠ I by decide]
  rw [e]

theorem builds {x} (h : answer.holds x) : answer.holds (grow x) := by
  obtain ⟨n,v⟩ := h.2
  exact ⟨cleanGrow _,n+1,by rw [seenNext]; exact v⟩

theorem noFix {x} (h : answer.holds x) (e : x = grow x) : False := by
  obtain ⟨n,v⟩ := h.2
  apply v
  clear v
  induction n with
  | zero => rw [e]; exact seenZero x
  | succ n ih => rw [e,seenNext]; exact ih

end F17.SelectorReader
