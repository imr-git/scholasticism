import Scholasticism.Aquinas.PrudenceInTheHouseholdAndCityDisputed

namespace Aquinas.AcquisitionLossAndSensesOfPrudenceDisputed

/-- II-II.47.13, arg. 1. Luke’s comparison is read as furnishing a person described both as a child of this age and as prudent, on the unrestricted interpretation proposed by the objector. -/
theorem the_objection_from_luke_takes_a_comparison_within_a_generation_as_an_unrestricted_ascription_of_prudence
    {P : Type}
    (childOfAge sinner prudent : P → Prop)
    (person : P)
    (lukeReading : childOfAge person ∧ prudent person)
    (interpretation : ∀ p, childOfAge p → sinner p) :
    ∃ p, sinner p ∧ prudent p := ⟨person, interpretation person lukeReading.1, lukeReading.2⟩

/-- II-II.47.13, arg. 2. The objection treats faith’s nobility as guaranteeing that a condition compatible with faith is also compatible with every less noble virtue. -/
theorem a_ranking_of_faith_above_prudence_yields_the_objection_only_if_compatibility_with_sin_descends_that_ranking
    {H : Type}
    (nobler : H → H → Prop)
    (compatibleWithSin : H → Prop)
    (faith prudence : H)
    (ranking : nobler faith prudence)
    (caseOfFaith : compatibleWithSin faith)
    (transfer : ∀ x y, nobler x y → compatibleWithSin x → compatibleWithSin y) :
    compatibleWithSin prudence := transfer faith prudence ranking caseOfFaith

/-- II-II.47.13, arg. 3. The objection adduces a sinful but skillful counselor and construes good counsel as a sufficient condition. -/
theorem the_objection_from_good_advice_treats_the_ability_to_give_it_as_sufficient_for_complete_prudence
    {P : Type}
    (sinner givesAdvice prudent : P → Prop)
    (adviser : P)
    (caseReported : sinner adviser ∧ givesAdvice adviser)
    (sufficient : ∀ p, givesAdvice p → prudent p) :
    ∃ p, sinner p ∧ prudent p := ⟨adviser, caseReported.1, sufficient adviser caseReported.2⟩

/-- II-II.47.13, s. c.. Aquinas quotes Aristotle’s condition that the prudent person is good. The exclusion follows for the subject characterized in the opposing argument as lacking that goodness. -/
theorem the_ethics_excludes_prudence_in_the_unqualified_sense_where_the_required_goodness_is_absent
    {P : Type}
    (prudent good sinner : P → Prop)
    (ethics : ∀ p, prudent p → good p)
    (scope : ∀ p, sinner p → ¬ good p) :
    ∀ p, sinner p → ¬ prudent p := fun p hSin hPrud => scope p hSin (ethics p hPrud)

/-- II-II.47.13, ad 1. For the false prudence at issue the reply restricts the description to its end. The article’s prior result proves the distinction between effectiveness and a good end. -/
theorem luke_can_describe_effectiveness_within_a_particular_generation_without_ascribing_unqualified_prudence
    {A G : Type}
    (suitedTo : A → G → Prop)
    (goodEnd : G → Prop)
    (trulyPrudentAt : A → G → Prop)
    (means : A)
    (endInView : G)
    (effectiveness : suitedTo means endInView)
    (corruptEnd : ¬ goodEnd endInView)
    (rightAim : ∀ a g, trulyPrudentAt a g → goodEnd g) :
    suitedTo means endInView ∧ ¬ trulyPrudentAt means endInView := Aquinas.PrudenceInAction.skill_in_choosing_means_to_a_bad_end_is_not_complete_prudence suitedTo goodEnd trulyPrudentAt means endInView effectiveness corruptEnd rightAim

/-- II-II.47.13, ad 2. The earlier work on unformed faith supplies the first conjuncts. Applying the requirement of right appetite to prudence gives the further moral distinction. -/
theorem the_presence_of_assent_and_the_absence_of_right_appetite_allow_distinct_verdicts_about_faith_and_prudence
    {P : Type}
    (assents charity rightlyWills formed prudent : P → Prop)
    (person : P)
    (belief : assents person)
    (unformed : ¬ charity person)
    (form : ∀ x, formed x → rightlyWills x)
    (will : ∀ x, rightlyWills x → charity x)
    (appetite : ∀ x, prudent x → rightlyWills x) :
    (assents person ∧ ¬ formed person) ∧ ¬ prudent person := ⟨Aquinas.MoralVirtueConnection.unformed_faith_lacks_the_perfection_of_virtue assents charity rightlyWills formed person belief unformed form will, fun h => unformed (will person (appetite person h))⟩

inductive PrudentialEnd where
  | defective | particularGood | goodOfWholeLife
  deriving DecidableEq
inductive PrudentialAssessment where
  | falsePrudence | limitedByEnd | limitedByCommand | complete
  deriving DecidableEq

def assessGoodCounsel : PrudentialEnd → Bool → PrudentialAssessment
  | .defective, _ => .falsePrudence
  | .particularGood, _ => .limitedByEnd
  | .goodOfWholeLife, false => .limitedByCommand
  | .goodOfWholeLife, true => .complete

/-- II-II.47.13, ad 3. Hold effective counsel and judgment relative to the proposed end fixed. -/
theorem adequate_deliberation_has_four_different_prudential_assessments_depending_on_end_scope_and_command :
    (∀ e command, assessGoodCounsel e command = .complete ↔ e = .goodOfWholeLife ∧ command = true) ∧
    (∀ command, assessGoodCounsel .defective command = .falsePrudence ∧
      assessGoodCounsel .particularGood command = .limitedByEnd) ∧
    assessGoodCounsel .goodOfWholeLife false = .limitedByCommand := by
  constructor
  · intro e command
    cases e <;> cases command <;> decide
  · exact ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩

/-- II-II.47.14, arg. 1. The objector describes a graced person without the specified practical skill and makes that skill necessary for prudence. -/
theorem the_objection_from_practical_resourcefulness_treats_a_particular_level_of_skill_as_required_in_every_graced_person
    {P : Type}
    (graced resourceful prudent : P → Prop)
    (person : P)
    (counterexample : graced person ∧ ¬ resourceful person)
    (requiredSkill : ∀ p, prudent p → resourceful p) :
    ¬ (∀ p, graced p → prudent p) := fun h => counterexample.2 (requiredSkill person (h person counterexample.1))

/-- II-II.47.14, arg. 2. A person in grace who consults another defeats the objector’s universal claim only under an assumption about what prudence excludes. -/
theorem the_objection_from_needing_advice_assumes_prudence_excludes_reliance_on_others
    {P : Type}
    (graced needsAdvice prudent : P → Prop)
    (person : P)
    (instanceGiven : graced person ∧ needsAdvice person)
    (restriction : ∀ p, prudent p → ¬ needsAdvice p) :
    ¬ (∀ p, graced p → prudent p) := fun h => restriction person (h person instanceGiven.1) instanceGiven.2

/-- II-II.47.14, arg. 3. The objection uses a young person in grace together with an unrestricted reading of Aristotle’s comment about the young. -/
theorem the_argument_from_the_young_transfers_a_restriction_on_experienced_judgment_to_all_prudence
    {P : Type}
    (young graced prudent : P → Prop)
    (learner : P)
    (youngInGrace : young learner ∧ graced learner)
    (topicsReading : ∀ p, young p → ¬ prudent p) :
    ¬ (∀ p, graced p → prudent p) := fun h => topicsReading learner youngInGrace.1 (h learner youngInGrace.2)

/-- II-II.47.14, s. c.. The contrary joins grace’s bestowal of virtue to Gregory’s condition of prudence for genuinely virtuous action. -/
theorem gregorys_condition_on_the_virtues_connects_a_person_in_grace_to_prudent_action
    {P : Type}
    (graced virtuous prudent : P → Prop)
    (graceRule : ∀ p, graced p → virtuous p)
    (gregory : ∀ p, virtuous p → prudent p) :
    ∀ p, graced p → prudent p := fun p h => gregory p (graceRule p h)

/-- II-II.47.14, ad 1. Aquinas distinguishes two scopes of skill in interpreting First John. Sufficiency for salvific necessity can coexist with lack of skill in some further matter. -/
theorem the_anointing_text_allows_sufficiency_for_salvation_without_universal_expertise_in_every_affair
    {P A : Type}
    (knows : P → A → Prop)
    (necessary : A → Prop)
    (person : P)
    (additionalAffair : A)
    (anointing : ∀ a, necessary a → knows person a)
    (limitedSkill : ¬ knows person additionalAffair) :
    ¬ necessary additionalAffair ∧ ¬ (∀ a, knows person a) := ⟨fun h => limitedSkill (anointing additionalAffair h), fun h => limitedSkill (h additionalAffair)⟩

/-- II-II.47.14, ad 2. Aquinas singles out seeking counsel and discriminating what is offered. The model shows how dependence on a counselor is compatible with a real choice of advice. -/
theorem a_learner_can_exercise_judgment_by_distinguishing_good_advice_from_bad_advice_received
    {P A : Type}
    (asksAdvice : P → Prop)
    (accepts : P → A → Prop)
    (sound : A → Prop)
    (person : P)
    (good bad : A)
    (consults : asksAdvice person)
    (criteria : ∀ a, accepts person a ↔ sound a)
    (judgments : sound good ∧ ¬ sound bad) :
    asksAdvice person ∧ accepts person good ∧ ¬ accepts person bad := ⟨consults, (criteria good).2 judgments.1, fun h => judgments.2 ((criteria bad).1 h)⟩

/-- II-II.47.14, ad 3. The reply distinguishes the baptized child’s infused habit from current rational exercise and does not assign the acquired habit produced by experience. -/
theorem infused_habit_in_a_baptized_child_is_compatible_with_lacking_a_present_exercise_of_reason
    {P : Type}
    (baptized infusedHabit useOfReason exercisesPrudence : P → Prop)
    (child : P)
    (sacramental : baptized child)
    (infusion : ∀ p, baptized p → infusedHabit p)
    (beforeUse : ¬ useOfReason child)
    (needed : ∀ p, exercisesPrudence p → useOfReason p) :
    infusedHabit child ∧ ¬ exercisesPrudence child := ⟨infusion child sacramental, fun h => beforeUse (needed child h)⟩

/-- II-II.47.15, arg. 1. The cited Aristotelian observation about related dispositions is extended to prudence by a common-origin premise. -/
theorem the_objection_from_synesis_and_gnome_requires_a_common_origin_for_all_habits_in_the_proposed_genus
    {H G : Type}
    (genus : H → G)
    (natural : H → Prop)
    (synesis prudence : H)
    (ethics : natural synesis)
    (commonGenus : genus synesis = genus prudence)
    (transfer : ∀ x y, genus x = genus y → natural x → natural y) :
    natural prudence := transfer synesis prudence commonGenus ethics

/-- II-II.47.15, arg. 2. Job’s association of years with prudence proves the conclusion under the objector’s assumption that every property increasing with age is naturally produced. -/
theorem the_appeal_to_age_treats_an_association_with_age_as_sufficient_evidence_of_a_natural_origin
    {H : Type}
    (followsAge natural : H → Prop)
    (prudence : H)
    (job : followsAge prudence)
    (causalAssumption : ∀ h, followsAge h → natural h) :
    natural prudence := causalAssumption prudence job

/-- II-II.47.15, arg. 3. The objector extends examples of naturally guided animal behavior to human prudence by analogy. -/
theorem the_animal_analogy_requires_shared_natural_origin_across_different_kinds_of_practical_direction
    {K : Type}
    (naturalGuidance : K → Prop)
    (analogous : K → K → Prop)
    (animal human : K)
    (reported : naturalGuidance animal)
    (likeness : analogous animal human)
    (transfer : ∀ x y, analogous x y → naturalGuidance x → naturalGuidance y) :
    naturalGuidance human := transfer animal human likeness reported

/-- II-II.47.15, s. c.. The opposing authority applies Aristotle’s account of the origin of intellectual virtues to the acquired prudence under discussion. -/
theorem the_aristotelian_account_of_intellectual_virtue_assigns_a_role_to_teaching_experience_and_time
    {H : Type}
    (acquiredIntellectual requiresExperience : H → Prop)
    (prudence : H)
    (classification : acquiredIntellectual prudence)
    (ethics : ∀ h, acquiredIntellectual h → requiresExperience h) :
    requiresExperience prudence := ethics prudence classification

/-- II-II.47.15, ad 1. Aquinas confines the Aristotelian observation to what concerns ends and notes that eubulia, the good counsel concerned with means, is absent from the list. -/
theorem a_natural_orientation_toward_ends_does_not_transfer_to_eubulia_about_means_under_the_restricted_aristotelian_claim
    {H : Type}
    (listed concernsEnds : H → Prop)
    (eubulia : H)
    (limitedScope : ∀ h, listed h → concernsEnds h)
    (means : ¬ concernsEnds eubulia) :
    ¬ listed eubulia := fun h => means (limitedScope eubulia h)

/-- II-II.47.15, ad 2. Aquinas adds long experience to the quieter passions associated with age. A role for both conditions excludes the proposed explanation by natural disposition alone. -/
theorem the_presence_of_long_experience_prevents_an_inference_from_advanced_age_to_an_exclusively_natural_explanation
    {P : Type}
    (quieterPassions reliesOnExperience solelyNatural : P → Prop)
    (elder : P)
    (ageAndPractice : quieterPassions elder ∧ reliesOnExperience elder)
    (contrast : ∀ p, solelyNatural p → ¬ reliesOnExperience p) :
    quieterPassions elder ∧ ¬ solelyNatural elder := ⟨ageAndPractice.1, fun h => contrast elder h ageAndPractice.2⟩

/-- II-II.47.15, ad 3. The human side of Aquinas’s comparison with animals can reuse the earlier theorem on varying concrete means. His claims about animal kinds are historical premises outside this deduction. -/
theorem variation_in_the_means_to_a_human_end_thwarts_a_single_invariant_response
    {C A : Type}
    (fittingResponse : C → A)
    (first second : C)
    (variation : fittingResponse first ≠ fittingResponse second) :
    ¬ (∃ fixedResponse, ∀ c, fittingResponse c = fixedResponse) := Aquinas.PrudenceAsVirtueAndCommandDisputed.one_invariant_response_cannot_realize_two_different_circumstantial_means fittingResponse first second variation

/-- II-II.47.16, arg. 1. The objector compares necessary objects of science and contingent objects of prudence and transfers complete loss by forgetting down this ordering. -/
theorem the_objection_from_science_treats_lesser_certainty_as_entailing_at_least_the_same_vulnerability_to_forgetting
    {H : Type}
    (moreCertain : H → H → Prop)
    (lostByForgetting : H → Prop)
    (science prudence : H)
    (certainty : moreCertain science prudence)
    (loss : lostByForgetting science)
    (transfer : ∀ x y, moreCertain x y → lostByForgetting x → lostByForgetting y) :
    lostByForgetting prudence := transfer science prudence certainty loss

/-- II-II.47.16, arg. 2. The objection argues from memory contributing to experience and experience to acquisition, then reads forgetting as sufficient for loss. -/
theorem the_objection_from_experience_requires_the_reverse_of_a_condition_for_acquisition_to_be_sufficient_for_destruction
    {H : Type}
    (dependsOnExperience dependsOnMemories lostByForgetting : H → Prop)
    (prudence : H)
    (formation : dependsOnExperience prudence)
    (recollections : ∀ h, dependsOnExperience h → dependsOnMemories h)
    (destruction : ∀ h, dependsOnMemories h → lostByForgetting h) :
    lostByForgetting prudence := destruction prudence (recollections prudence formation)

/-- II-II.47.16, arg. 3. The objector argues from forgotten universals and a requirement that the habit retain the corresponding knowledge. -/
theorem the_objection_from_universals_treats_their_loss_as_excluding_the_habit_itself
    {P : Type}
    (knowsUniversal prudent : P → Prop)
    (person : P)
    (forgetting : ¬ knowsUniversal person)
    (necessity : ∀ p, prudent p → knowsUniversal p) :
    ¬ prudent person := fun h => forgetting (necessity person h)

/-- II-II.47.16, s. c.. The opposing authority contrasts art and prudence regarding forgetting. Their reported predicates give an immediate distinction on this score. -/
theorem aristotles_distinction_about_forgetting_separates_art_and_prudence_with_respect_to_direct_loss
    {H : Type}
    (directlyLostByForgetting : H → Prop)
    (craft prudence : H)
    (ethics : directlyLostByForgetting craft ∧ ¬ directlyLostByForgetting prudence) :
    craft ≠ prudence := fun h => ethics.2 (h ▸ ethics.1)

/-- II-II.47.16, ad 1. The reply distinguishes science’s exclusively cognitive constitution from the additional appetitive relation of prudence, blocking determination by the shared cognitive feature alone. -/
theorem a_condition_that_destroys_knowledge_as_such_need_not_directly_destroy_a_habit_involving_appetite_as_well
    {H : Type}
    (includesCognition requiresRightAppetite : H → Prop)
    (science prudence : H)
    (scienceAccount : includesCognition science ∧ ¬ requiresRightAppetite science)
    (prudenceAccount : includesCognition prudence ∧ requiresRightAppetite prudence) :
    includesCognition science ∧ includesCognition prudence ∧ science ≠ prudence := ⟨scienceAccount.1, prudenceAccount.1, fun h => scienceAccount.2 (h ▸ prudenceAccount.2)⟩

/-- II-II.47.16, ad 2. The reply requires exercise of right command in addition to memory. An agent with memories but without the required practice supplies the counterexample. -/
theorem remembering_cases_is_insufficient_for_acquired_prudential_experience_in_the_absence_of_practice_in_right_command
    {P : Type}
    (remembersCases practicesCommand acquiredExperience : P → Prop)
    (learner : P)
    (memory : remembersCases learner)
    (noPractice : ¬ practicesCommand learner)
    (formation : ∀ p, acquiredExperience p → practicesCommand p) :
    ¬ (∀ p, remembersCases p → acquiredExperience p) := fun h => noPractice (formation learner (h learner memory))

/-- II-II.47.16, ad 3. The answer refers back to the body. The earlier theorem about a forgotten fact yields the specific impediment to this command. -/
theorem loss_of_a_necessary_item_of_knowledge_can_impede_the_act_of_prudent_command
    {P F : Type}
    (recalls : P → F → Prop)
    (effectivelyCommands : P → Prop)
    (agent : P)
    (fact : F)
    (lost : ¬ recalls agent fact)
    (dependence : ∀ p, effectivelyCommands p → recalls p fact) :
    ¬ effectivelyCommands agent := Aquinas.PrudenceInAction.forgetting_a_necessary_fact_can_impede_a_particular_command recalls effectivelyCommands agent fact lost dependence

end Aquinas.AcquisitionLossAndSensesOfPrudenceDisputed
