import Scholasticism.Aquinas.MoralVirtueDivision
import Scholasticism.Aquinas.MoralWeakness

namespace Aquinas.TheMindThatSeesAndTheAffectionThatFollows

/-- The strong Socratic conclusion follows on the supposition that all
appetite complies immediately with a sound rational direction. One actual
instance of resistance defeats that supposition and its sufficiency claim. -/
theorem immediate_obedience_would_make_knowledge_sufficient_but_one_resisting_agent_breaks_the_inference
    {P : Type} (knows complies resists chooses : P → Prop) (person : P)
    (sees : knows person) (objects : resists person) (opposes : ∀ p, resists p → ¬ chooses p)
    (effective : ∀ p, knows p → complies p → chooses p) :
    ((∀ p, knows p → complies p) → ∀ p, knows p → chooses p) ∧
    ¬ (∀ p, knows p → chooses p) ∧ ¬ complies person := by
  have rebuttal := MoralVirtueDivision.resistant_appetite_defeats_intellectual_sufficiency
    knows resists chooses person sees objects opposes
  exact ⟨fun immediate p k => effective p k (immediate p k),rebuttal,
    fun consent => opposes person objects (effective person sees consent)⟩

/-- Habitual knowledge may persist when passion obstructs its operation in
the particular choice. Restricting the knowledge premise to an operative
judgment preserves the qualified Socratic claim of the respondeo. -/
theorem the_qualification_about_operative_particular_knowledge_survives_a_failure_of_habitual_knowledge
    {P : Type} (knows passion applies sins : P → Prop) (person : P)
    (stored : knows person) (stirred : passion person)
    (interference : ∀ p, passion p → ¬ applies p) (force : ∀ p, applies p → ¬ sins p)
    (fault : sins person) :
    ¬ (∀ p, knows p → applies p) ∧ (knows person ∧ ¬ applies person ∧ sins person) ∧
    ¬ (∀ p, knows p → ¬ sins p) ∧ (∀ p, sins p → ¬ applies p) := by
  have gap := MoralWeakness.knowledge_in_habit_does_not_entail_particular_application
    knows passion applies person stored stirred interference
  exact ⟨gap,⟨stored,interference person stirred,fault⟩,fun h => h person stored fault,
    fun p bad useHere => force p useHere bad⟩

/-- Augustine's psalm exposition distinguishes seeing how good something
is, desiring to delight in it, and taking delight in doing it. An ordering
among these descriptions need not collapse the middle stage into the last. -/
theorem one_can_want_the_delight_whose_absence_one_recognizes :
    let sees := fun (_stage : Nat) => True
    let wantsDelight := fun (stage : Nat) => 1 ≤ stage
    let delights := fun (stage : Nat) => 2 ≤ stage
    (sees 0 ∧ ¬ wantsDelight 0) ∧ (sees 1 ∧ wantsDelight 1 ∧ ¬ delights 1) ∧
    (wantsDelight 2 ∧ delights 2) ∧ ¬ (∀ t, wantsDelight t → delights t) := by
  exact ⟨⟨trivial,by decide⟩,⟨trivial,by decide,by decide⟩,⟨by decide,by decide⟩,
    fun h => (by decide : ¬ 2 ≤ 1) (h 1 (by decide))⟩

/-- The description 'art of living well' applies essentially to prudent
direction and participatively to a habit perfected under that direction.
The predicates thereby shared do not require identification of the habits. -/
theorem a_participant_can_share_the_description_of_the_directing_habit_without_being_that_habit
    {H : Type} (directs : H → H → Prop) (rectitude essentially titled : H → Prop) (prudence temperance : H)
    (right : rectitude prudence) (rule : directs prudence temperance)
    (participation : ∀ x y, rectitude x → directs x y → titled y)
    (proper : essentially prudence) (received : ¬ essentially temperance) :
    titled temperance ∧ temperance ≠ prudence ∧ ¬ (∀ h, titled h → essentially h) := by
  have named := participation prudence temperance right rule
  exact ⟨named,fun eq => received (eq ▸ proper),fun h => received (h temperance named)⟩

/-- Mention in a definition can specify the rule by which a disposition is
directed. Two dispositions may therefore depend on one another in the
definition of an act without having the same subject. -/
theorem naming_the_rule_of_a_mean_does_not_identify_its_director_and_the_appetitive_habit
    {H S : Type} (faculty : H → S) (directs : H → H → Prop) (prudence character : H)
    (intellect appetite : S) (distinguish : intellect ≠ appetite)
    (intellectual : faculty prudence = intellect) (appetitive : faculty character = appetite)
    (measure : directs prudence character) :
    directs prudence character ∧ prudence ≠ character ∧ ¬ (∀ h k, directs h k → h = k) := by
  have apart : prudence ≠ character := fun eq => distinguish
    (intellectual.symm.trans ((congrArg faculty eq).trans appetitive))
  exact ⟨measure,apart,fun h => apart (h prudence character measure)⟩

end Aquinas.TheMindThatSeesAndTheAffectionThatFollows
