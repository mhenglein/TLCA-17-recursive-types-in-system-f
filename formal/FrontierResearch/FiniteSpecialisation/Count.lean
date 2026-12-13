import FrontierResearch.FiniteSpecialisation.Reader
namespace F17.FiniteSpecialisation

theorem noPair {V : Type} (L : List V) (nd : L.Nodup) (covers : ∀ x, x ∈ L)
    (a b : V) (ne : a ≠ b) (e : V → V → V)
    (recover : ∀ x y u v, e x y = e u v → x = u ∧ y = v) : False := by
  have h : (e b a :: L.map (e a)).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro mem
      obtain ⟨x, _, eq⟩ := List.mem_map.mp mem
      exact ne (recover _ _ _ _ eq).1
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun diff eq => diff (recover _ _ _ _ eq).2) nd
  have bound := h.length_le_of_subset (l₂ := L) (fun {_} _ => covers _)
  simp at bound
  omega

theorem obstruction {V X : Type} (L : List V) (nd : L.Nodup) (covers : ∀ x, x ∈ L)
    (a b : V) (ne : a ≠ b) (encode : X → V) (decode : V → X)
    (inputs : V → V → X) (left right : X → V)
    (fst : ∀ u v, left (inputs u v) = u) (snd : ∀ u v, right (inputs u v) = v)
    (law : ∀ u v, decode (encode (inputs u v)) = inputs u v) : False := by
  apply noPair L nd covers a b ne (fun u v => encode (inputs u v))
  intro x y u v eq
  have h := congrArg decode eq
  change decode (encode (inputs x y)) = decode (encode (inputs u v)) at h
  rw [law, law] at h
  exact ⟨by simpa only [fst] using congrArg left h, by simpa only [snd] using congrArg right h⟩

def depth : Ty → Nat
  | .var _ => 0
  | .arr _ t => depth t + 1
  | .all t => depth t + 1

theorem noSchedule (S : List Ty) (seed : Ty) (start : seed ∈ S)
    (live : ∀ r ∈ S, W r ∈ S) : False := by
  let l := S.map depth
  have h : l ≠ [] := List.ne_nil_of_mem (List.mem_map.mpr ⟨seed,start,rfl⟩)
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp (List.max_mem h)
  have bound : depth (W r) ≤ l.max h :=
    List.le_max_of_mem (List.mem_map.mpr ⟨r |> W, live r hr,rfl⟩)
  change depth r + 1 ≤ l.max h at bound
  omega
end F17.FiniteSpecialisation
