import Scholasticism.Aquinas.AJustPersonsFearAndTheTwoMeasuresOfFortitudeDisputed

namespace Aquinas.DaringAfterCounselAndTheDirectOppositionOfAViceDisputed

/-- II-II.127.1, arg. 1. The objection interprets the horse of Job 39 as a figure of a good preacher, following Gregory. Granting the figurative premise supplies a praiseworthy instance under the name of daring, which excludes a universal condemnation of everything called daring. -/
theorem gregorys_reading_of_the_horse_in_job_gives_an_example_of_daring_used_in_praise
    {A : Type}
    (calledDaring praised vicious : A → Prop)
    (preaching : A)
    (figure : calledDaring preaching ∧ praised preaching)
    (ruleOfPraise : ∀ a, praised a → ¬ vicious a) :
    ¬ (∀ a, calledDaring a → vicious a) := fun h => ruleOfPraise preaching figure.2 (h preaching figure.1)

/-- II-II.127.1, arg. 2. The objector takes daring to assist the quick execution of a considered decision. The example supports praise under the joint conditions that the decision has been deliberated and its execution is timely. -/
theorem aristotles_praise_of_prompt_execution_depends_on_deliberation_preceding_the_act
    {A : Type}
    (deliberated prompt commendable : A → Prop)
    (deed : A)
    (assessment : deliberated deed)
    (timeliness : prompt deed)
    (aristotle : ∀ a, deliberated a → prompt a → commendable a) :
    commendable deed := aristotle deed assessment timeliness

/-- II-II.127.1, arg. 3. The objection recalls the earlier account of daring as a passion arising from hope. The earlier derivation gives a good for which a person hopes. It does not itself identify every movement so caused with the theological virtue. -/
theorem daring_can_derive_from_hope_for_a_good_without_being_identified_with_the_virtue_of_hope
    {P E G : Type}
    (dares : P → E → Prop)
    (approachesFor : P → E → G → Prop)
    (hopesFor : P → G → Prop)
    (person : P)
    (adversity : E)
    (bold : dares person adversity)
    (endGood : ∀ p e, dares p e → ∃ g, approachesFor p e g)
    (pursuit : ∀ p e g, approachesFor p e g → hopesFor p g) :
    ∃ g, approachesFor person adversity g ∧ hopesFor person g := Aquinas.MoralDaring.daring_derives_from_hope_of_overcoming dares approachesFor hopesFor person adversity bold endGood pursuit

/-- II-II.127.1, s. c.. The contrary invokes Sirach 8 on choosing companions. In the cited argument a warning against a companion’s disorder is a ground for identifying that instance as vicious. It does not apply to every daring person. -/
theorem sirachs_warning_about_the_rash_traveler_supports_a_vicious_instance_of_daring
    {P : Type}
    (rashCompanion warnedAgainstForFault exhibitsVice : P → Prop)
    (traveler : P)
    (sirach : rashCompanion traveler ∧ warnedAgainstForFault traveler)
    (assessment : ∀ p, warnedAgainstForFault p → exhibitsVice p) :
    ∃ p, rashCompanion p ∧ exhibitsVice p := ⟨traveler,sirach.1,assessment traveler sirach.2⟩

/-- II-II.127.1, ad 1. Aquinas interprets Gregory’s favorable image as daring under rational measure. The preceding distinction between the passion in measure and its excess provides the inference for the figurative example. -/
theorem the_preachers_daring_can_be_measured_by_reason_and_therefore_fall_outside_rashness
    {A : Type}
    (daring measured rash : A → Prop)
    (preaching : A)
    (movement : daring preaching)
    (proportion : measured preaching)
    (excess : ∀ a, rash a → ¬ measured a) :
    ∃ a, daring a ∧ ¬ rash a := Aquinas.DaringAndMeasure.a_measured_movement_of_daring_need_not_be_rashness daring measured rash preaching movement proportion excess

/-- II-II.127.1, ad 2. Aquinas expressly recalls the treatment of precipitation under imprudence. Its criterion shows why speed in acting upon advice cannot be extended to omitting a necessary consideration before a decision. -/
theorem speed_before_a_required_consideration_has_been_examined_is_precipitation_instead_of_prompt_execution
    {A S : Type}
    (needed examined : A → S → Prop)
    (dulyCounselled : A → Prop)
    (act : A)
    (step : S)
    (relevance : needed act step)
    (skipped : ¬ examined act step)
    (dueProcess : ∀ a s, dulyCounselled a → needed a s → examined a s) :
    ¬ dulyCounselled act := Aquinas.PrivationAndTheKindsOfImprudenceDisputed.skipping_a_required_consideration_is_a_direct_failure_of_due_counsel needed examined dulyCounselled act step relevance skipped dueProcess

/-- II-II.127.1, ad 3. Aquinas invokes Aristotle on unnamed habits. Vocabulary for passions is extended to virtues or vices, with words such as hope and love often used of virtues because of their objects. A common name can retain both a moderated and a disordered use. -/
theorem the_word_for_a_passion_can_also_designate_its_excess_without_identifying_the_passion_with_vice
    {A : Type}
    (namedDaring excessive : A → Prop)
    (ordered rash : A)
    (moderated : namedDaring ordered ∧ ¬ excessive ordered)
    (excessiveCase : namedDaring rash ∧ excessive rash) :
    (∃ a, namedDaring a ∧ excessive a) ∧ ¬ (∀ a, namedDaring a → excessive a) := ⟨⟨rash,excessiveCase⟩,fun h => moderated.2 (h ordered moderated.1)⟩

/-- II-II.127.2, arg. 1. The objector argues from presumption’s affinity with pride to opposition to humility. Excluding a different direct opposition for the resulting vice requires a rule that its cause alone determines its formal classification. -/
theorem presumption_as_a_cause_would_set_the_classification_of_rashness_only_if_cause_determined_species
    {V : Type}
    (springsFromPresumption opposesHumilityAlone : V → Prop)
    (rashness : V)
    (cause : springsFromPresumption rashness)
    (transfer : ∀ v, springsFromPresumption v → opposesHumilityAlone v) :
    opposesHumilityAlone rashness := transfer rashness cause

/-- II-II.127.2, arg. 2. The objector points to injury caused by rashness and associates injury with injustice. The inference that rashness therefore opposes justice alone relies on a premise granting its effects exclusive authority in the classification. -/
theorem the_effect_of_harm_determines_the_classification_of_rashness_only_given_a_rule_that_classifies_by_effects
    {V : Type}
    (producesHarm opposesJusticeAlone : V → Prop)
    (rashness : V)
    (effect : producesHarm rashness)
    (transfer : ∀ v, producesHarm v → opposesJusticeAlone v) :
    opposesJusticeAlone rashness := transfer rashness effect

/-- II-II.127.2, arg. 3. The objector reasons from the lack of a distinct name for insufficient daring. That linguistic absence bears on the reality of the excess only on the further premise that a distinct excess requires a distinctly named opposite. -/
theorem the_objection_from_an_unnamed_defect_requires_every_excess_to_have_a_separately_named_deficiency
    {P : Type}
    (viciousExcess separateNameForDefect : P → Prop)
    (daring : P)
    (absence : ¬ separateNameForDefect daring)
    (symmetry : ∀ p, viciousExcess p → separateNameForDefect p) :
    ¬ viciousExcess daring := fun h => absence (symmetry daring h)

/-- II-II.127.2, s. c.. The contrary cites the Ethics. The answer locates the direct opposition in the excess of the very passion fortitude is responsible for moderating. -/
theorem aristotles_opposition_between_rashness_and_fortitude_follows_from_the_same_measure_of_daring
    {A : Type}
    (excessive rightlyMeasured conformsToFortitude : A → Prop)
    (response : A)
    (rash : excessive response)
    (defect : ∀ a, excessive a → ¬ rightlyMeasured a)
    (virtue : ∀ a, conformsToFortitude a → rightlyMeasured a) :
    ¬ conformsToFortitude response := Aquinas.DaringAndMeasure.excessive_daring_opposes_the_measure_proper_to_fortitude excessive rightlyMeasured conformsToFortitude response rash defect virtue

/-- II-II.127.2, ad 1. Aquinas again distinguishes the cause of a vice from the matter its form corrupts. Applying the immediately preceding question’s result to daring preserves both relations. -/
theorem rashness_can_oppose_fortitude_directly_while_its_presumptuous_origin_is_opposed_to_humility
    {V : Type}
    (disorderedDaring causedByPride directlyOpposesFortitude opposedToHumilityByCause : V → Prop)
    (rashness : V)
    (matter : disorderedDaring rashness)
    (origin : causedByPride rashness)
    (directGround : ∀ v, disorderedDaring v → directlyOpposesFortitude v)
    (indirectGround : ∀ v, causedByPride v → opposedToHumilityByCause v) :
    directlyOpposesFortitude rashness ∧ opposedToHumilityByCause rashness := Aquinas.AJustPersonsFearAndTheTwoMeasuresOfFortitudeDisputed.a_direct_defect_in_a_virtues_matter_is_compatible_with_another_defect_in_its_causes disorderedDaring causedByPride directlyOpposesFortitude opposedToHumilityByCause rashness matter origin directGround indirectGround

/-- II-II.127.2, ad 2. The reply gives the same logical distinction for effects. A harmful outcome may come within the concerns of justice while the failure of measure in daring is already a failure of fortitude. -/
theorem an_injurious_effect_can_coexist_with_a_distinct_formal_defect_in_daring_itself
    {A : Type}
    (exceedsDaring harmsAnother againstFortitude : A → Prop)
    (rashAct : A)
    (defect : exceedsDaring rashAct)
    (effect : harmsAnother rashAct)
    (matter : ∀ a, exceedsDaring a → againstFortitude a) :
    againstFortitude rashAct ∧ harmsAnother rashAct := ⟨matter rashAct defect,effect⟩

/-- II-II.127.2, ad 3. Aquinas reads Aristotle’s example as distinguishing how people react beforehand and when the difficulty is present. It disproves a fixed rule identifying initial excess of daring with the absence of subsequent fear. The case expresses a comparison of attitudes only. -/
theorem rash_anticipation_and_fear_on_the_actual_occasion_can_belong_to_one_person_at_different_times
    {P : Type}
    (anticipatesRashly fearsWhenPresent : P → Prop)
    (person : P)
    (before : anticipatesRashly person)
    (during : fearsWhenPresent person) :
    ¬ (∀ p, anticipatesRashly p → ¬ fearsWhenPresent p) := fun h => h person before during

end Aquinas.DaringAfterCounselAndTheDirectOppositionOfAViceDisputed
