import FrontierResearch.Axes.Count

/-! Both open equations give an order isomorphism at bottom type tags.
Types may have arbitrary free parameters. Only the maps are closed in terms. -/
namespace F17.Axes
open Pure.Model F17.Stream
open Tags (ap closedVal closedAp val count)

def act (m : Tm) := ap (Raw.value m)

theorem maps (m) : Map (act m) := by
  refine ⟨fun x _ => closedAp (closedVal _ Raw.valid Raw.valid) x,?_⟩
  rintro x y h a ⟨l,u,v⟩
  exact ⟨l,u,fun b m => h b (v b m)⟩

theorem ignore {n t a} (v : Has n [] t a) (x : D) :
    val t Raw.empty (push x Raw.empty) = Raw.value t := by
  have k : t.liftAt 0 = t := (F17.Stream.closed v (Nat.le_refl 0)).1
  simpa [insert_zero,k,Raw.value] using Tags.upTm t 0 x Raw.empty Raw.empty

theorem cancel {n a b c d} (u : Embeds n a b c d) {x} (v : Closed x) :
    act d (act c x) = x := by
  have e := Tags.sound u.left Raw.valid (Raw.valid.pushD v)
  simp only [val,ignore u.code,ignore u.decode] at e
  exact e

theorem carries {n a b c} (h : Has n [] c (.arr a b)) : Carries a b (act c) := by
  have p : Pass (.arr a b) (Raw.value c) :=
    Tags.fundamental h (z := Tags.codes) (W := only) (σ := env) rfl
      Raw.valid Raw.valid (fun _ => ⟨0,rfl,rfl⟩) (by intro i t e; simp at e)
  exact p

theorem invariant {n a b c d} (u : Embeds n a b c d) (v : LeftInv c d) :
    count a = count b := by
  have r : Embeds n b a d c := ⟨u.target,u.source,u.decode,u.code,v⟩
  exact same (f := act c) (g := act d) ⟨maps _,maps _,cancel u,cancel r⟩
    (carries u.code) (carries u.decode)

theorem noIso {n t c d} (u : Embeds n (P t) t c d) : ¬ LeftInv c d := by
  intro v
  have h := invariant u v
  simp [P,count] at h

theorem loses {n a b c d} (u : Embeds n a b c d) (h : count b < count a) :
    ¬ Moves a (act c) := fun p => Nat.not_le.mpr h (positions (carries u.code) (cancel u) p)

theorem escape {n t c d} (u : Embeds n (P t) t c d) : ¬ Moves (P t) (act c) :=
  loses u (by simp [P,count])

def Mutual (n a b) := (∃ c d, Embeds n a b c d) ∧ (∃ e f, Embeds n b a e f)
def Isomorphic (n a b) := ∃ c d, Embeds n a b c d ∧ LeftInv c d

/-- The mutual retractions may use four different terms. Isomorphism
requires one pair, which can be different from all four terms. -/
theorem localBridge (n t) :
    (Mutual n (P t) t → Isomorphic n (P t) t) ↔ ¬ ∃ c d, Embeds n (P t) t c d := by
  constructor
  · rintro k ⟨c,d,u⟩
    obtain ⟨_,_,i,e⟩ := k ⟨⟨c,d,u⟩,⟨_,_,reverseEmbedding u.target⟩⟩
    exact noIso i e
  · exact fun h w => False.elim (h w.1)

end F17.Axes
