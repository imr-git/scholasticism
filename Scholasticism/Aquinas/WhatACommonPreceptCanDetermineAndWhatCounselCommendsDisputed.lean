import Scholasticism.Aquinas.MoralLawFulfillment
import Scholasticism.Aquinas.MoralDecalogue
import Scholasticism.Aquinas.TheGiftOfFirmnessAndTheHungerForJusticeDisputed

namespace Aquinas.WhatACommonPreceptCanDetermineAndWhatCounselCommendsDisputed

/-- II-II.140.1, arg. 1. The objector compares Deuteronomy 20 with the New Law. Requiring identical teaching under a later law depends on perfection carrying over the earlier mode as well as an end or virtue. -/
theorem the_greater_perfection_of_the_new_law_entails_the_same_form_of_instruction_only_given_a_transfer_rule
    {L : Type}
    (morePerfect : L → L → Prop)
    (hasEarlierForm : L → Prop)
    (oldLaw newLaw : L)
    (perfection : morePerfect newLaw oldLaw)
    (deuteronomy : hasEarlierForm oldLaw)
    (transfer : ∀ l k, morePerfect k l → hasEarlierForm l → hasEarlierForm k) :
    hasEarlierForm newLaw := transfer oldLaw newLaw perfection deuteronomy

/-- II-II.140.1, arg. 2. The objection calls affirmatives stronger because they include a negative. A situation where a prohibited choice is avoided but a specific positive act remains unperformed witnesses failure of the converse. -/
theorem an_affirmative_requirement_may_imply_an_exclusion_without_the_exclusion_determining_a_single_positive_act
    {A : Type}
    (respondsInSpecifiedWay avoidsProhibitedChoice : A → Prop)
    (occasion : A)
    (inclusion : ∀ a, respondsInSpecifiedWay a → avoidsProhibitedChoice a)
    (avoids : avoidsProhibitedChoice occasion)
    (otherwise : ¬ respondsInSpecifiedWay occasion) :
    (∀ a, respondsInSpecifiedWay a → avoidsProhibitedChoice a) ∧ ¬ (∀ a, avoidsProhibitedChoice a → respondsInSpecifiedWay a) := ⟨inclusion,fun h => otherwise (h occasion avoids)⟩

/-- II-II.140.1, arg. 3. The objection compares the cardinal rank of fortitude with the principal precepts in the Decalogue. Its inference needs the order of instruction to match the ranking of virtues in this one-to-one manner. -/
theorem the_principal_rank_of_a_virtue_would_require_a_first_table_of_precepts_for_it_only_given_a_corresponding_rank_rule
    {V : Type}
    (principal hasDecalogueCommand : V → Prop)
    (fortitude : V)
    (cardinal : principal fortitude)
    (correspondence : ∀ v, principal v → hasDecalogueCommand v) :
    hasDecalogueCommand fortitude := correspondence fortitude cardinal

/-- II-II.140.1, s. c.. The contrary appeals to the transmission of Scripture. The answer interprets the lawgiver’s end as the measure of the precept and distinguishes it from laws directed to temporal ends. The proof uses that difference of ends. -/
theorem the_form_of_the_scriptural_precept_of_courage_can_reflect_its_legislators_end_of_adherence_to_god
    {L E : Type}
    (legislativeEnd endInPrecept : L → E)
    (divine civil : L)
    (ordering : ∀ l, endInPrecept l = legislativeEnd l)
    (difference : legislativeEnd divine ≠ legislativeEnd civil) :
    endInPrecept divine ≠ endInPrecept civil := Aquinas.PreceptsOfFortitude.the_end_of_a_law_specifies_the_end_of_its_precepts_of_courage legislativeEnd endInPrecept divine civil ordering difference

/-- II-II.140.1, ad 1. Aquinas cites Augustine on the two kinds of promise and reads 1 Peter 5 and James 4 as spiritual constancy. Matthew 10 concerns facing temporal danger for spiritual good. The earlier account of Old and New Law allows distinct modes of formation under the same ultimate end. -/
theorem distinct_temporal_and_spiritual_promises_can_give_different_instruction_beneath_one_ultimate_divine_end
    {L G M : Type}
    (ultimateEnd : L → G)
    (formOfPromise : L → M)
    (oldLaw newLaw : L)
    (unity : ultimateEnd oldLaw = ultimateEnd newLaw)
    (pedagogy : formOfPromise oldLaw ≠ formOfPromise newLaw) :
    ultimateEnd oldLaw = ultimateEnd newLaw ∧ oldLaw ≠ newLaw := Aquinas.MoralLawFulfillment.one_end_is_compatible_with_different_modes_of_formation ultimateEnd formOfPromise oldLaw newLaw unity pedagogy

inductive ResponseToAPrecept where
  | excluded | firstPermitted | secondPermitted
  deriving DecidableEq

theorem a_common_prohibition_can_leave_more_than_one_permissible_response_open :
    ∃ x y : ResponseToAPrecept, x ≠ .excluded ∧ y ≠ .excluded ∧ x ≠ y :=
  ⟨.firstPermitted,.secondPermitted,by decide⟩

/-- II-II.140.1, ad 3. Aquinas treats the Decalogue as immediate moral principles. Justice more readily exhibits its due object. The previous inference through a manifest debt shows how teaching can reach a further obligation without giving it the status of an immediately evident first precept. -/
theorem an_obligation_of_fortitude_can_follow_in_instruction_from_a_more_manifest_debt_in_the_decalogue
    {P : Type}
    (entails : P → P → Prop)
    (firstPrinciple manifestDebt furtherDuty : P)
    (debt : entails firstPrinciple manifestDebt)
    (specification : entails manifestDebt furtherDuty)
    (closure : ∀ a b c, entails a b → entails b c → entails a c) :
    entails firstPrinciple furtherDuty := Aquinas.TheDebtsOfTheDecalogueAndTheOrderOfTheFirstTableDisputed.the_order_of_instruction_can_begin_with_a_manifest_debt_and_extend_to_a_further_moral_conclusion entails firstPrinciple manifestDebt furtherDuty debt specification closure

/-- II-II.140.2, arg. 1. The objection compares patience and perseverance with magnificence and magnanimity. The transfer to every part would require inclusion in a single genus to fix whether the act is a necessity or an excellence of perfection. -/
theorem a_precept_addressing_one_part_of_fortitude_extends_to_all_its_parts_only_if_their_practical_necessities_agree
    {V : Type}
    (allied commanded : V → Prop)
    (patience magnificence : V)
    (parts : allied patience ∧ allied magnificence)
    (exemplar : commanded patience)
    (transfer : ∀ a b, allied a → allied b → commanded a → commanded b) :
    commanded magnificence := transfer patience magnificence parts.1 parts.2 exemplar

/-- II-II.140.2, arg. 2. The objection appeals to patience’s necessity for the virtues. The earlier reply on Gregory explains how it can guard their exercise by removing an obstacle, which leaves open when a particular outward act is due. -/
theorem gregorys_guardian_of_virtues_image_does_not_make_every_positive_act_of_patience_due_at_every_moment
    {V : Type}
    (preservedByPatience producedByPatience : V → Prop)
    (existingHabit : V)
    (guardian : preservedByPatience existingHabit)
    (prior : ¬ producedByPatience existingHabit) :
    ¬ (∀ v, preservedByPatience v → producedByPatience v) := Aquinas.TheGoodPreservedByPatienceTheFruitOfItsActAndItsPlaceAmongVirtuesDisputed.removing_an_obstacle_to_the_exercise_of_an_existing_virtue_can_preserve_it_without_having_produced_it preservedByPatience producedByPatience existingHabit guardian prior

/-- II-II.140.2, arg. 3. The objection argues from precepts of the principal virtue to those of allied virtues. This would require their precepts to have the same grammatical polarity despite differences of scope and circumstances. -/
theorem negative_wording_about_grave_danger_requires_an_additional_rule_to_determine_the_wording_of_every_affiliated_precept
    {V : Type}
    (allied : V → V → Prop)
    (onlyNegative : V → Prop)
    (patience fortitude : V)
    (affiliation : allied patience fortitude)
    (principal : onlyNegative fortitude)
    (transfer : ∀ v w, allied v w → onlyNegative w → onlyNegative v) :
    onlyNegative patience := transfer patience fortitude affiliation principal

/-- II-II.140.2, s. c.. The contrary cites Scriptural tradition, with its precepts for patience and perseverance. The answer explains the scope of this instruction by the need for such acts in right living. -/
theorem instruction_sufficient_for_right_living_extends_to_the_needed_acts_of_allied_virtues
    {A : Type}
    (necessary taught alliedVirtueAct : A → Prop)
    (endurance : A)
    (secondary : alliedVirtueAct endurance)
    (need : necessary endurance)
    (completeness : ∀ a, necessary a → taught a) :
    ∃ a, alliedVirtueAct a ∧ taught a := Aquinas.PreceptsOfFortitude.completeness_of_instruction_extends_to_acts_of_allied_virtues necessary taught alliedVirtueAct endurance secondary need completeness

/-- II-II.140.2, ad 1. Aquinas distinguishes adversity and labor of a kind encountered in human life from the exceptional scale of work in magnificence and magnanimity. The earlier distinction between necessary order and further perfection gives the two kinds of recommendation. -/
theorem patient_endurance_can_be_required_for_right_living_while_an_extraordinary_scale_of_work_is_counseled
    {A : Type}
    (necessary furtherPerfection commanded counseled : A → Prop)
    (ordinaryPatience greatWork : A)
    (need : necessary ordinaryPatience)
    (excellence : furtherPerfection greatWork)
    (precept : ∀ a, necessary a → commanded a)
    (counsel : ∀ a, furtherPerfection a → counseled a) :
    commanded ordinaryPatience ∧ counseled greatWork := Aquinas.MoralDecalogue.precept_and_counsel_follow_different_degrees_of_necessity necessary furtherPerfection commanded counseled ordinaryPatience greatWork need excellence precept counsel

/-- II-II.140.2, ad 2. Aquinas recalls the qualified force of affirmative precepts. The prior argument about fraternal correction proves the temporal distinction for a positive obligation at an occasion outside its due circumstances. Readiness is the abiding requirement. -/
theorem constant_readiness_under_an_affirmative_precept_of_patience_does_not_require_its_performance_at_every_instant
    {T : Type}
    (appropriate presentlyObligatory : T → Prop)
    (occasion : T)
    (circumstances : ¬ appropriate occasion)
    (norm : ∀ t, presentlyObligatory t → appropriate t) :
    ¬ (∀ t, presentlyObligatory t) := Aquinas.CharityAndCorrection.an_affirmative_precept_need_not_bind_at_every_instant appropriate presentlyObligatory occasion circumstances norm

/-- II-II.140.2, ad 3. The reply contrasts the case-sensitive demands of great danger with general teaching about lesser afflictions and labor. A common disposition may be required while more than one particular course remains available. -/
theorem a_general_positive_requirement_for_ordinary_hardships_can_leave_individual_responses_to_the_gravest_dangers_underdetermined
    {A : Type}
    (patientCourse : A → Prop)
    (thisCourse anotherCourse : A)
    (fittingOne : patientCourse thisCourse)
    (fittingOther : patientCourse anotherCourse)
    (distinct : thisCourse ≠ anotherCourse) :
    ¬ (∀ a b, patientCourse a → patientCourse b → a = b) := fun h => distinct (h thisCourse anotherCourse fittingOne fittingOther)

end Aquinas.WhatACommonPreceptCanDetermineAndWhatCounselCommendsDisputed
