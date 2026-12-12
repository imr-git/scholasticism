import Scholasticism.Aquinas.PreceptsOfFortitude

namespace Aquinas.TemperanceAndMeasure

/-- II-II.141.1, co.. Aquinas connects temperance to virtue through reason’s measure and the human good. -/
theorem temperance_serves_the_human_good_through_rational_moderation
    {A : Type}
    (rationallyModerated accordsWithReason humanGood : A → Prop)
    (response : A)
    (measure : rationallyModerated response)
    (proportion : ∀ a, rationallyModerated a → accordsWithReason a)
    (good : ∀ a, accordsWithReason a → humanGood a) :
    humanGood response := good response (proportion response measure)

/-- II-II.141.2, co.. General moderation extends across the virtues while temperance in its special sense concerns particularly attractive pleasures. -/
theorem moderation_in_general_outreaches_temperance_in_its_strict_matter
    {A : Type}
    (measured strictTemperance concernsStrongestAttractions : A → Prop)
    (judgmentAct : A)
    (order : measured judgmentAct)
    (otherMatter : ¬ concernsStrongestAttractions judgmentAct)
    (restriction : ∀ a, strictTemperance a → concernsStrongestAttractions a) :
    ∃ a, measured a ∧ ¬ strictTemperance a := ⟨judgmentAct, order, fun h => otherMatter (restriction judgmentAct h)⟩

/-- II-II.141.3, co.. Temperance directly measures desire and enjoyment and indirectly the distress that follows their objects’ absence. -/
theorem sorrow_at_absent_pleasure_can_enter_temperance_as_a_secondary_object
    {A : Type}
    (absenceOfDesiredPleasure givesRelatedSorrow indirectlyConcernsTemperance : A → Prop)
    (deprivation : A)
    (absence : absenceOfDesiredPleasure deprivation)
    (affect : ∀ a, absenceOfDesiredPleasure a → givesRelatedSorrow a)
    (relation : ∀ a, givesRelatedSorrow a → indirectlyConcernsTemperance a) :
    indirectlyConcernsTemperance deprivation := relation deprivation (affect deprivation absence)

/-- II-II.141.4, co.. Aquinas traces the chief pleasures of sustenance and generation to the sense of touch. -/
theorem pleasures_attending_preservation_identify_temperances_principal_sensory_matter
    {A : Type}
    (preservesIndividualOrSpecies chiefEmbodiedPleasure involvesTouch : A → Prop)
    (useOfFood : A)
    (preservation : preservesIndividualOrSpecies useOfFood)
    (affinity : ∀ a, preservesIndividualOrSpecies a → chiefEmbodiedPleasure a)
    (sense : ∀ a, chiefEmbodiedPleasure a → involvesTouch a) :
    involvesTouch useOfFood := sense useOfFood (affinity useOfFood preservation)

/-- II-II.141.5, co.. A sensory quality can assist the enjoyment of food without constituting the principal tactile use. -/
theorem another_senses_contribution_to_nourishment_connects_it_indirectly_with_temperance
    {A : Type}
    (assistsUseOfFood indirectlyRelated principalUse : A → Prop)
    (aroma : A)
    (contribution : assistsUseOfFood aroma)
    (secondary : ∀ a, assistsUseOfFood a → indirectlyRelated a)
    (distinction : ¬ principalUse aroma) :
    ∃ a, indirectlyRelated a ∧ ¬ principalUse a := ⟨aroma, secondary aroma contribution, distinction⟩

/-- II-II.141.6, co.. Aquinas measures the use of these goods by their relation to the necessities of human life. -/
theorem what_is_for_a_need_is_measured_by_the_end_it_serves
    {A : Type}
    (exceedsDueNeed proportionateToEnd temperate : A → Prop)
    (useOfGood : A)
    (excess : exceedsDueNeed useOfGood)
    (rule : ∀ a, exceedsDueNeed a → ¬ proportionateToEnd a)
    (order : ∀ a, temperate a → proportionateToEnd a) :
    ¬ temperate useOfGood := fun h => rule useOfGood excess (order useOfGood h)

/-- II-II.141.7, co.. Aquinas joins the universality of rational measure with the special difficulty of moderating necessary and naturally attractive pleasures. -/
theorem temperance_is_cardinal_by_moderation_in_a_preeminently_difficult_matter
    {V : Type}
    (moderatesStrongNaturalPleasures characteristicModeration cardinal : V → Prop)
    (temperance : V)
    (matter : moderatesStrongNaturalPleasures temperance)
    (excellence : ∀ v, moderatesStrongNaturalPleasures v → characteristicModeration v)
    (rank : ∀ v, characteristicModeration v → cardinal v) :
    cardinal temperance := rank temperance (excellence temperance matter)

/-- II-II.141.8, co.. The comparison with temperance proceeds from the wider object of justice and Aquinas’s ordering of common and private goods. -/
theorem the_more_immediate_relation_to_common_good_supplies_a_priority_of_justice
    {V : Type}
    (moreImmediatelyCommon higherOnThisGround : V → V → Prop)
    (justice temperance : V)
    (reach : moreImmediatelyCommon justice temperance)
    (comparison : ∀ v w, moreImmediatelyCommon v w → higherOnThisGround v w) :
    higherOnThisGround justice temperance := comparison justice temperance reach

end Aquinas.TemperanceAndMeasure
