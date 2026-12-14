import FrontierResearch.CapturedIdentity.Action

/-! At the first observation the pair is masked at Y. At later
observations it is cut as a row. The exposed identity acts in the
same way in both cases. -/
namespace F17.CapturedIdentity
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb codes)

open FiniteSpecialisation.Relative (a b)

theorem above {w r j} (h : on w r j) {s} (p : r ≤ s) : on w s j :=
  Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ p) _)

theorem keepKeep (w r s x) (h : r ≤ s) :
    keep w r (keep w s x) = keep w r x := by
  funext i
  by_cases a : on w r i
  · simp [keep,a,above a h]
  simp [keep,a]

theorem keepHere {w r i} (l : on w r i) (x) : keep w r x i = x i :=
  if_pos l

theorem maskO (w r) {x} (cx : valid x) : mask w r O x = keep w r x := by
  apply extR (masked _ _ _ _) (keepValid cx _ _)
  intro y cy
  rw [O,maskAll _ _ _ cx cy,a,maskV _ _ _ (actValid cx _),keepAct]

theorem maskI (w r) : mask w r I (raw ident) = keep w r (raw ident) := by
  have c := validRaw ident
  apply extR (masked _ _ _ _) (keepValid c _ _)
  intro y cy
  rw [I,maskArr _ _ _ _ c cy,maskO _ _ (actValid c _),maskO _ _ cy,
    idAt (keepValid cy _ _),keepAct,idAt cy,keepKeep _ _ _ _ (Nat.le_succ _)]

theorem beginPair (w) {x k} (cx : valid x) (ck : valid k) :
    act (act (mask w 2 Y (put x)) zero) k =
      keep w 2 (keep w 3 (act (act k (mask w 4 B x)) (mask w 4 I (raw ident)))) := by
  have c : valid (put x) := actValid (validRaw _) _
  rw [Y,maskAll _ _ _ c vz,maskArr _ _ _ _ (actValid c _) ck,
    take _ _ cx vz (masked _ _ _ _),a,
    maskV _ _ _ (actValid (actValid (masked _ _ _ _) _) _),
    maskArr _ _ _ _ ck cx,maskArr _ _ _ _ (actValid ck _) (validRaw _),
    maskV _ _ _ (actValid (actValid ck _) _)]

abbrev idCut (w) := keep w 2 (raw ident)

theorem firstMask (w) {x} (cx : valid x) :
    first (mask w 2 Y (put x)) = keep w 2 (mask w 4 B x) := by
  rw [first,beginPair _ cx (validRaw _),fstAt (masked _ _ _ _) (masked _ _ _ _),
    keepKeep _ _ _ _ (by decide)]

theorem secondMask (w) {x} (cx : valid x) :
    second (mask w 2 Y (put x)) = idCut w := by
  rw [second,beginPair _ cx (validRaw _),sndAt (masked _ _ _ _) (masked _ _ _ _),
    keepKeep _ _ _ _ (by decide),maskI,keepKeep _ _ _ _ (by decide)]

theorem firstCut (w) {x} (cx : valid x) :
    first (keep w 2 (put x)) = keep w 2 x := by
  rw [first,keepAct,keepAct,take _ _ cx vz (validRaw _),fstAt cx (validRaw _)]

theorem secondCut (w) {x} (cx : valid x) :
    second (keep w 2 (put x)) = idCut w := by
  rw [second,keepAct,keepAct,take _ _ cx vz (validRaw _),sndAt cx (validRaw _)]

theorem cutActs (w) {x} (cx : valid x) :
    act (idCut w) x = keep w 2 x := by rw [idCut,keepAct,idAt cx]

end F17.CapturedIdentity
