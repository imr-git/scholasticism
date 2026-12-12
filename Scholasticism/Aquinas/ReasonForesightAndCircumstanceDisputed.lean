import Scholasticism.Aquinas.MemoryUnderstandingAndLearningDisputed

namespace Aquinas.ReasonForesightAndCircumstanceDisputed

/-- II-II.49.5, arg. 1. The objection identifies the subject in which the habit inheres and uses the claim that such a subject is not an integral part of its accident. -/
theorem calling_reason_the_subject_of_prudence_would_exclude_it_as_a_part_if_the_term_designated_only_the_faculty
    {H : Type}
    (subjectOf partOf : H → H → Prop)
    (reason prudence : H)
    (seat : subjectOf reason prudence)
    (restriction : ∀ x y, subjectOf x y → ¬ partOf x y) :
    ¬ partOf reason prudence := restriction reason prudence seat

/-- II-II.49.5, arg. 2. The objector compares demonstrative sciences with prudence and treats certainty as decisive in assigning the importance of reasoning. -/
theorem the_argument_from_demonstrative_certainty_assumes_special_need_for_reason_tracks_greater_certainty
    {H : Type}
    (moreCertain greaterNeed : H → H → Prop)
    (demonstration prudence : H)
    (degrees : moreCertain demonstration prudence)
    (transfer : ∀ x y, moreCertain x y → greaterNeed x y)
    (asymmetric : ∀ x y, greaterNeed x y → ¬ greaterNeed y x) :
    ¬ greaterNeed prudence demonstration := asymmetric demonstration prudence (transfer demonstration prudence degrees)

/-- II-II.49.5, arg. 3. The objector treats reasoning and understanding as one capacity and concludes that listing both is redundant under that premise. -/
theorem the_redundancy_objection_requires_identity_of_faculty_to_entail_identity_of_act
    {A F : Type}
    (faculty : A → F)
    (understanding reasoning : A)
    (onePower : faculty understanding = faculty reasoning)
    (injectiveReading : ∀ x y, faculty x = faculty y → x = y) :
    understanding = reasoning := injectiveReading understanding reasoning onePower

/-- II-II.49.5, s. c.. The contrary cites the division transmitted by Macrobius from Plotinus. An interpretation of its members as required acts gives a place to reasoning. -/
theorem macrobiuss_plotinian_list_ascribes_reason_to_the_integral_conditions_of_prudence
    {H : Type}
    (namedInDivision requiredAct : H → Prop)
    (reasoning : H)
    (list : namedInDivision reasoning)
    (reading : ∀ h, namedInDivision h → requiredAct h) :
    requiredAct reasoning := reading reasoning list

/-- II-II.49.5, ad 1. Aquinas means the good use of reason. Possession of the power can coexist with failure to use it well, distinguishing the two predicates. -/
theorem the_good_use_of_a_faculty_can_be_required_of_someone_who_already_possesses_the_faculty
    {P : Type}
    (hasReason usesReasonWell : P → Prop)
    (person : P)
    (faculty : hasReason person)
    (misuse : ¬ usesReasonWell person) :
    ¬ (∀ p, hasReason p → usesReasonWell p) := fun h => misuse (h person faculty)

/-- II-II.49.5, ad 2. The reply appeals to variation and uncertainty among singulars. The earlier two-case argument supplies one precise respect in which fixed direction can fall short. -/
theorem two_different_fitting_responses_explain_why_a_single_determinate_artistic_rule_cannot_settle_every_practical_case
    {C A : Type}
    (fittingResponse : C → A)
    (first second : C)
    (variation : fittingResponse first ≠ fittingResponse second) :
    ¬ (∃ fixedResponse, ∀ c, fittingResponse c = fixedResponse) := Aquinas.PrudenceAsVirtueAndCommandDisputed.one_invariant_response_cannot_realize_two_different_circumstantial_means fittingResponse first second variation

/-- II-II.49.5, ad 3. Aquinas retains the First Part’s identity of faculty and distinguishes activities. The earlier theorem establishes the identity from the beginning and completion of one movement. -/
theorem one_intellectual_faculty_can_account_for_distinct_acts_of_insight_and_discursive_inquiry
    {E F A : Type}
    (rationalPower understandingPower : E)
    (initialPrinciple conclusion : F)
    (powerAt : F → E)
    (grasp inquiry : A)
    (start : powerAt initialPrinciple = understandingPower)
    (endAct : powerAt conclusion = rationalPower)
    (oneMovement : powerAt initialPrinciple = powerAt conclusion)
    (actsDiffer : grasp ≠ inquiry) :
    rationalPower = understandingPower ∧ grasp ≠ inquiry := ⟨Aquinas.Prima.reasoning_starts_and_ends_in_the_power_of_understanding E F rationalPower understandingPower initialPrinciple conclusion powerAt start endAct oneMovement, actsDiffer⟩

/-- II-II.49.6, arg. 1. The objector uses the etymological proximity of providentia and prudentia as identity under the proper-part relation. -/
theorem a_whole_cannot_be_its_own_proper_part_so_identifying_foresight_and_prudence_would_defeat_the_classification
    {H : Type}
    (properPart : H → H → Prop)
    (foresight prudence : H)
    (identification : foresight = prudence)
    (irreflexive : ∀ x, ¬ properPart x x) :
    ¬ properPart foresight prudence := fun h => irreflexive prudence (identification ▸ h)

/-- II-II.49.6, arg. 2. The objection moves from the speculative sense of seeing to an exclusion of practical foresight. -/
theorem a_speculative_use_of_vision_would_exclude_foresight_only_if_every_use_of_that_term_had_the_same_formal_object
    {H : Type}
    (speculative practical belongsToPrudence : H → Prop)
    (foresight : H)
    (wordReading : speculative foresight)
    (division : ∀ h, speculative h → ¬ practical h)
    (restriction : ∀ h, belongsToPrudence h → practical h) :
    ¬ belongsToPrudence foresight := fun h => division foresight wordReading (restriction foresight h)

/-- II-II.49.6, arg. 3. The objection looks for counsel, judgment or command in the term foresight and requires an explicit name for membership. -/
theorem the_objection_from_the_three_acts_assumes_a_component_must_explicitly_name_one_of_them
    {H : Type}
    (namesOneOfThree partOfPrudence : H → Prop)
    (foresight : H)
    (omission : ¬ namesOneOfThree foresight)
    (lexicalRequirement : ∀ h, partOfPrudence h → namesOneOfThree h) :
    ¬ partOfPrudence foresight := fun h => omission (lexicalRequirement foresight h)

/-- II-II.49.6, s. c.. The contrary invokes both authorities by name. Their enumerations have foresight in common. -/
theorem cicero_and_macrobius_independently_include_foresight_in_their_classifications
    {H : Type}
    (ciceroList macrobiusList : H → Prop)
    (foresight : H)
    (cicero : ciceroList foresight)
    (macrobius : macrobiusList foresight) :
    ∃ h, ciceroList h ∧ macrobiusList h := ⟨foresight, cicero, macrobius⟩

/-- II-II.49.6, ad 1. The reply gives foresight priority because other conditions serve its direction toward an end. A distinct condition as well as foresight belongs to the whole. -/
theorem a_principal_requirement_can_lend_its_name_to_a_whole_with_other_requirements
    {H : Type}
    (condition : H → Prop)
    (orderedTo : H → H → Prop)
    (memory foresight : H)
    (requirements : condition memory ∧ condition foresight)
    (functions : memory ≠ foresight)
    (direction : orderedTo memory foresight) :
    condition foresight ∧ (∃ h, condition h ∧ h ≠ foresight ∧ orderedTo h foresight) := ⟨requirements.2, memory, requirements.1, functions, direction⟩

/-- II-II.49.6, ad 2. Aquinas distinguishes universals that are remote to us because unknown from an actual distant practical end. -/
theorem distance_from_a_learners_present_knowledge_and_distance_in_time_are_different_relations
    {O : Type}
    (unknownToLearner remoteInTime : O → Prop)
    (necessaryTruth : O)
    (distanceForUs : unknownToLearner necessaryTruth)
    (timeless : ¬ remoteInTime necessaryTruth) :
    ¬ (∀ x, unknownToLearner x → remoteInTime x) := fun h => timeless (h necessaryTruth distanceForUs)

/-- II-II.49.6, ad 3. Aquinas says that rightly ordering to an end entails sound counsel, judgment and command. Failure of any one of these conditions blocks that ordering in the case considered. -/
theorem ordering_a_means_to_an_end_can_require_all_three_acts_without_the_word_foresight_naming_each_one
    {A : Type}
    (ordered counsel judgmentSound command : A → Prop)
    (act : A)
    (necessaryActs : ∀ a, ordered a → counsel a ∧ judgmentSound a ∧ command a)
    (omission : ¬ counsel act ∨ ¬ judgmentSound act ∨ ¬ command act) :
    ¬ ordered act := fun h => let result := necessaryActs act h; omission.elim (fun no => no result.1) (fun others => others.elim (fun no => no result.2.1) (fun no => no result.2.2))

/-- II-II.49.7, arg. 1. The objection supposes circumspection of a case would require awareness of every possible surrounding condition. -/
theorem the_objection_to_circumspection_confuses_unbounded_possible_conditions_with_all_the_conditions_of_one_act
    {C : Type}
    (known : C → Prop)
    (circumspect : Prop)
    (incompleteness : ¬ (∀ c, known c))
    (exhaustiveReading : circumspect → ∀ c, known c) :
    ¬ circumspect := fun h => incompleteness (exhaustiveReading h)

/-- II-II.49.7, arg. 2. The objection takes the relation of circumstances to moral virtue as an exclusive assignment. -/
theorem assigning_circumstances_to_moral_virtue_excludes_prudence_only_if_the_same_feature_cannot_serve_two_offices
    {C : Type}
    (relevantToMorals relevantToPrudence : C → Prop)
    (circumstance : C)
    (moralRelation : relevantToMorals circumstance)
    (exclusivity : ∀ c, relevantToMorals c → ¬ relevantToPrudence c) :
    ¬ relevantToPrudence circumstance := exclusivity circumstance moralRelation

/-- II-II.49.7, arg. 3. The objection assumes that grasp of a distant end already gives knowledge of every proximate circumstance. -/
theorem the_inference_from_seeing_the_distant_to_seeing_all_circumstances_requires_a_single_scale_of_difficulty
    {P C : Type}
    (graspsEnd : P → Prop)
    (sees : P → C → Prop)
    (agent : P)
    (circumstance : C)
    (foresight : graspsEnd agent)
    (visibilityAssumption : ∀ p, graspsEnd p → ∀ c, sees p c) :
    sees agent circumstance := visibilityAssumption agent foresight circumstance

/-- II-II.49.7, s. c.. The contrary refers to the earlier Macrobian classification and applies its interpretation to the named part. -/
theorem macrobius_assigns_circumspection_a_place_in_his_division_of_prudence
    {H : Type}
    (listedByMacrobius integral : H → Prop)
    (circumspection : H)
    (list : listedByMacrobius circumspection)
    (reading : ∀ h, listedByMacrobius h → integral h) :
    integral circumspection := reading circumspection list

/-- II-II.49.7, ad 1. A judgment tracking two relevant circumstances is fixed by those two observations. -/
theorem a_judgment_depending_on_two_present_circumstances_is_stable_under_changes_to_other_possible_circumstances
    {C A : Type} (first second : C) (assess : Bool → Bool → A)
    (earlier later : C → Bool) (unchangedFirst : earlier first = later first)
    (unchangedSecond : earlier second = later second) :
    assess (earlier first) (earlier second) = assess (later first) (later second) := by
  rw [unchangedFirst, unchangedSecond]

/-- II-II.49.7, ad 2. Aquinas distinguishes determining the circumstance by reason from the completion it gives to the act of virtue. -/
theorem a_circumstance_can_be_determined_by_prudence_and_improve_the_structure_of_the_moral_act
    {C A : Type}
    (determined : C → Prop)
    (perfects : C → A → Prop)
    (circumstance : C)
    (action : A)
    (determination : determined circumstance)
    (effect : perfects circumstance action) :
    ∃ c, determined c ∧ perfects c action := ⟨circumstance, determination, effect⟩

/-- II-II.49.7, ad 3. Aquinas distinguishes the offices of foresight and circumspection. His preceding example of praise or apparent flattery demonstrates the need for the second assessment. -/
theorem the_fittingness_of_praise_in_general_leaves_a_separate_judgment_about_its_fittingness_in_these_circumstances
    {A C : Type}
    (ordinarilyApt : A → Prop)
    (aptHere : A → C → Prop)
    (praise : A)
    (circumstance : C)
    (ordinaryMeans : ordinarilyApt praise)
    (impediment : ¬ aptHere praise circumstance) :
    ¬ (∀ a, ordinarilyApt a → ∀ c, aptHere a c) := Aquinas.PrudenceIntegralParts.praise_can_fail_its_purpose_in_a_particular_circumstance ordinarilyApt aptHere praise circumstance ordinaryMeans impediment

/-- II-II.49.8, arg. 1. The objection invokes the impossibility of using a virtue badly and assumes every need for caution would involve precisely such misuse. -/
theorem the_objection_against_caution_treats_bad_use_of_virtue_as_the_only_possible_object_of_caution
    {H : Type}
    (canBeMisused needsCaution : H → Prop)
    (virtue : H)
    (augustine : ¬ canBeMisused virtue)
    (restriction : ∀ h, needsCaution h → canBeMisused h) :
    ¬ needsCaution virtue := fun h => augustine (restriction virtue h)

/-- II-II.49.8, arg. 2. The objector takes the same art’s pursuit of health and correction of disease as a reason to identify the offices of foresight and caution. -/
theorem the_health_analogy_requires_identity_of_office_in_addition_to_a_shared_art
    {A H : Type}
    (belongsTo : A → H)
    (securingGood avoidingEvil : A)
    (sameArt : belongsTo securingGood = belongsTo avoidingEvil)
    (transfer : ∀ x y, belongsTo x = belongsTo y → x = y) :
    securingGood = avoidingEvil := transfer securingGood avoidingEvil sameArt

/-- II-II.49.8, arg. 3. The objection makes prevention of every possible harm necessary for exercising caution. -/
theorem the_impossibility_of_preventing_every_evil_excludes_caution_only_if_caution_requires_universal_prevention
    {H : Type}
    (preventable : H → Prop)
    (exercisesCaution : Prop)
    (limit : ¬ (∀ h, preventable h))
    (totalRequirement : exercisesCaution → ∀ h, preventable h) :
    ¬ exercisesCaution := fun h => limit (totalRequirement h)

/-- II-II.49.8, s. c.. The contrary reads Ephesians 5 on walking carefully as an exhortation concerning practical conduct. -/
theorem the_exhortation_in_ephesians_authorizes_care_in_the_conduct_of_life
    {A : Type}
    (commended concernsConduct : A → Prop)
    (walkingCarefully : A)
    (ephesians : commended walkingCarefully)
    (interpretation : concernsConduct walkingCarefully) :
    ∃ a, commended a ∧ concernsConduct a := ⟨walkingCarefully, ephesians, interpretation⟩

/-- II-II.49.8, ad 1. The reply distinguishes the object to be guarded against from the act it would hinder. -/
theorem caution_can_concern_an_impediment_to_a_virtuous_act_while_leaving_the_act_as_such_desirable
    {A : Type}
    (shouldAvoid : A → Prop)
    (impedes : A → A → Prop)
    (obstacle virtuousAct : A)
    (target : shouldAvoid obstacle)
    (directedAct : ¬ shouldAvoid virtuousAct)
    (obstruction : impedes obstacle virtuousAct) :
    impedes obstacle virtuousAct ∧ obstacle ≠ virtuousAct := ⟨obstruction, fun h => directedAct (h ▸ target)⟩

/-- II-II.49.8, ad 2. A further relation to an extrinsic obstacle specifies the office of caution and allows distinction within the same virtue. -/
theorem removing_an_extrinsic_impediment_can_differ_from_pursuing_a_good_under_its_ordinary_description
    {A : Type}
    (orderedToGood removesExtrinsicObstacle : A → Prop)
    (pursuit precaution : A)
    (ends : orderedToGood pursuit ∧ orderedToGood precaution)
    (extra : removesExtrinsicObstacle precaution ∧ ¬ removesExtrinsicObstacle pursuit) :
    orderedToGood pursuit ∧ orderedToGood precaution ∧ pursuit ≠ precaution := ⟨ends.1, ends.2, fun h => extra.2 (h ▸ extra.1)⟩

/-- II-II.49.8, ad 3. Aquinas distinguishes frequent events that can be anticipated from exceptional ones and allows mitigation where complete prevention exceeds human foresight. -/
theorem the_possibility_of_reducing_harm_is_distinct_from_the_possibility_of_preventing_every_contingency
    {E : Type}
    (canPrevent canMitigate : E → Prop)
    (usual unexpected : E)
    (frequentEvent : canPrevent usual)
    (rareEvent : ¬ canPrevent unexpected ∧ canMitigate unexpected) :
    (∃ e, canPrevent e) ∧ (∃ e, canMitigate e ∧ ¬ canPrevent e) ∧ ¬ (∀ e, canPrevent e) := ⟨⟨usual, frequentEvent⟩, ⟨unexpected, rareEvent.2, rareEvent.1⟩, fun h => rareEvent.1 (h unexpected)⟩

end Aquinas.ReasonForesightAndCircumstanceDisputed
