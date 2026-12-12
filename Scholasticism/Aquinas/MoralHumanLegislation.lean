import Scholasticism.Aquinas.MoralNaturalLaw

namespace Aquinas.MoralHumanLegislation

/-- I-II.95.1. Legal restraint can produce repeated outward conformity and thereby prepare the acquisition of a voluntary good habit. -/
theorem discipline_of_law_can_prepare_voluntary_habit
    {A : Type}
    (initiallyRestrained repeatedGood preparedForHabit : A → Prop)
    (a : A)
    (discipline : initiallyRestrained a)
    (exercise : ∀ x, initiallyRestrained x → repeatedGood x)
    (formation : ∀ x, repeatedGood x → preparedForHabit x) :
    preparedForHabit a := formation a (exercise a discipline)

/-- I-II.95.2. The natural requirement of a proportionate response can admit distinct possible determinations, only one of which a lawgiver selects. -/
theorem a_general_requirement_can_leave_several_determinations_open
    {S : Type}
    (admissible selected : S → Prop)
    (x y : S)
    (options : admissible x ∧ admissible y)
    (decision : selected x ∧ ¬ selected y) :
    x ≠ y ∧ ¬ (∀ s, admissible s → selected s) := ⟨fun eq => decision.2 (eq ▸ decision.1), fun h => decision.2 (h y options.2)⟩

/-- I-II.95.3. The protective and beneficial purposes of law supply requirements of usefulness and intelligibility for those governed. -/
theorem legislative_qualities_follow_the_end_of_law
    {L : Type}
    (removesHarm promotesGood clear supportsWelfare : L → Prop)
    (l : L)
    (conditions : removesHarm l ∧ promotesGood l ∧ clear l)
    (fitting : ∀ x, removesHarm x → promotesGood x → clear x → supportsWelfare x) :
    supportsWelfare l := fitting l conditions.1 conditions.2.1 conditions.2.2

/-- I-II.95.4. Names derived from legislators leave distinct kinds of regulated action as a ground of dividing statutes. -/
theorem a_statute_can_be_divided_by_its_matter_despite_its_name
    {L A K : Type}
    (matter : L → A)
    (kind : L → K)
    (x y : L)
    (differentActs : matter x ≠ matter y)
    (grouping : ∀ a b, kind a = kind b → matter a = matter b) :
    kind x ≠ kind y := fun h => differentActs (grouping x y h)

end Aquinas.MoralHumanLegislation
