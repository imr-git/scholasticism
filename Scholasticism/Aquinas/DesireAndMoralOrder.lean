import Scholasticism.Aquinas.VirginityAndPurpose

namespace Aquinas.DesireAndMoralOrder

/-- II-II.153.1, co.. Aquinas moves from the general language of being loosened by pleasures to its particular use for sexual pleasure. -/
theorem the_restricted_sense_of_lust_depends_on_the_intensity_of_its_proper_pleasure
    {A : Type}
    (stronglyAbsorbsDesire canLoosenRationalControl specialMatter : A → Prop)
    (pleasure : A)
    (intensity : stronglyAbsorbsDesire pleasure)
    (effect : ∀ a, stronglyAbsorbsDesire a → canLoosenRationalControl a)
    (naming : ∀ a, canLoosenRationalControl a → specialMatter a) :
    specialMatter pleasure := naming pleasure (effect pleasure intensity)

/-- II-II.153.2, co.. Aquinas distinguishes the use of a natural power under what he judges a fitting order and end from the disorder defining the vice. -/
theorem sexual_activity_can_be_well_ordered_in_the_authors_teleology
    {A : Type}
    (forFittingGenerativeEnd dueCircumstances morallyDisordered : A → Prop)
    (unionAct : A)
    (endOfAct : forFittingGenerativeEnd unionAct)
    (order : dueCircumstances unionAct)
    (rule : ∀ a, forFittingGenerativeEnd a → dueCircumstances a → ¬ morallyDisordered a) :
    ¬ morallyDisordered unionAct := rule unionAct endOfAct order

/-- II-II.153.3, co.. Aquinas appeals to the importance of generation for humanity as a reason to observe a rational order. -/
theorem importance_to_the_common_good_does_not_exempt_an_act_from_due_order
    {A : Type}
    (importantToCommonGood requiresOrder lacksDueOrder defective : A → Prop)
    (act : A)
    (community : importantToCommonGood act)
    (importance : ∀ a, importantToCommonGood a → requiresOrder a)
    (defect : lacksDueOrder act)
    (judgmentRule : ∀ a, requiresOrder a → lacksDueOrder a → defective a) :
    defective act := judgmentRule act (importance act community) defect

/-- II-II.153.4, co.. The article uses final causation in classifying the inordinate desire as capital. -/
theorem intense_attraction_can_make_one_end_explanatory_of_many_other_acts
    {A E : Type}
    (seeksAsMeans : A → E → Prop)
    (motivatedBy : A → E → Prop)
    (endOfPleasure : E)
    (deed : A)
    (pursuit : seeksAsMeans deed endOfPleasure)
    (finalCause : ∀ a e, seeksAsMeans a e → motivatedBy a e) :
    ∃ e, seeksAsMeans deed e ∧ motivatedBy deed e := ⟨endOfPleasure, pursuit, finalCause deed endOfPleasure pursuit⟩

/-- II-II.153.5, co.. Aquinas traces one consequence to the practical intellect when attention to an attractive end impedes deliberation. -/
theorem intense_absorption_can_disable_practical_consideration
    {A : Type}
    (absorbedInPleasure obstructsDeliberation impairsPracticalJudgment : A → Prop)
    (act : A)
    (attention : absorbedInPleasure act)
    (counsel : ∀ a, absorbedInPleasure a → obstructsDeliberation a)
    (judgmentRule : ∀ a, obstructsDeliberation a → impairsPracticalJudgment a) :
    impairsPracticalJudgment act := judgmentRule act (counsel act attention)

end Aquinas.DesireAndMoralOrder
