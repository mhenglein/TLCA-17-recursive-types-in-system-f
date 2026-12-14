import FrontierResearch.EarlierChoice.Forms

/-! For one fixed child predicate, truth of H at both pairs implies truth at their union, including at the predecessor. -/
namespace F17.EarlierChoice
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

open ChoiceUnions (extendsBy covers combined merge payloadKept bigger monotone against)

structure Incl (P Q : View) : Prop where
  now : ∀ z, P.now z → Q.now z
  high : fromHere none P.thenAt Q.thenAt

theorem stay (V : View) : Incl V V := ⟨fun _ => id,same _ _⟩

theorem arrows {A B C D : View} (u : Incl C A) (v : Incl B D) :
    Incl (implies A B) (implies C D) := by
  have h := variance (w := forest) u.high v.high
  exact ⟨fun z e => ⟨h none (here _) z e.1,fun a => v.now _ (e.2 (included u.now a))⟩,h⟩

theorem full {f g : View → View}
    (h : fromHere none (allV p f).thenAt (allV q g).thenAt)
    (a : ∀ X, Incl (f X) (g X)) : Incl (allV p f) (allV q g) :=
  ⟨fun z e => ⟨h none (here _) z e.1,fun L X c b => (a X).now _ (e.2 L X c b)⟩,h⟩

theorem raiseH (p) {U V} (e : Incl U V) : Incl (layer p U) (layer p V) := by
  apply full
  · exact monotone (policy p) e.high
  intro A
  apply arrows _ (stay A)
  apply full
  · exact against (policy p) e.high A.thenAt
  exact fun X => arrows (arrows (stay X) e) (stay _)

theorem carry (a : extendsBy (policy p) (policy q)) (c : covers (policy p) (policy q))
    (U A : View) : Incl (handle q U A) (handle p U A) := by
  apply full
  · exact bigger a c none U.thenAt A.thenAt
  intro X
  have w : Incl (payload p X) (payload q X) :=
    full (payloadKept c none _) (fun _ => stay _)
  exact arrows (stay _) (arrows (stay _) (arrows w (stay _)))

theorem joined (p q X z) (e : (layer p X).now z) (f : (layer q X).now z) :
    (layer (combine p q) X).now z := by
  have m := combined p q
  refine ⟨merge m X.thenAt none z e.1 f.1,?_⟩
  intro L A h g
  exact (arrows (carry m.left m.first X A) (stay A)).now _ (e.2 L A h g)

end F17.EarlierChoice
