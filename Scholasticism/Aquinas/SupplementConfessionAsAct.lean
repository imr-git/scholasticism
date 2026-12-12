import Scholasticism.Aquinas.SupplementConfessionConditions

namespace Aquinas.Supplement

/-- ST Suppl. 7.1. An already manifest disease (objection 1). -/
theorem a_public_fault_would_refute_a_definition_requiring_unqualified_secrecy
    (E : Type)
    (publicFault : E)
    (confessible publiclyManifest : E → Prop)
    (properObject : confessible publicFault)
    (known : publiclyManifest publicFault)
    : ¬ (∀ x, confessible x → ¬ publiclyManifest x) := fun h => h publicFault properObject known

/-- ST Suppl. 7.1. Fear and hope as beginnings (objection 2). -/
theorem an_earliest_cause_would_displace_hope_only_if_a_definition_must_name_that_earliest_cause
    (E : Type)
    (fear hope : E)
    (earlierThan : E → E → Prop)
    (mayNameAsMotive : E → Prop)
    (order : earlierThan fear hope)
    (exclusivePriority : ∀ x y, earlierThan x y → ¬ mayNameAsMotive y)
    : ¬ mayNameAsMotive hope := exclusivePriority fear hope order

/-- ST Suppl. 7.1. Disclosure under a seal (objection 3). -/
theorem a_seal_would_preclude_disclosure_only_if_the_same_audience_were_meant
    (E : Type)
    (fault : E)
    (underSeal disclosedToAny : E → Prop)
    (secrecy : underSeal fault)
    (proposedClosure : ∀ x, underSeal x → ¬ disclosedToAny x)
    : ¬ disclosedToAny fault := proposedClosure fault secrecy

/-- ST Suppl. 7.1. Different definitions and their features (objection 4). -/
theorem an_omission_would_make_a_definition_inadequate_only_under_an_exhaustiveness_requirement
    (E : Type)
    (keys : E)
    (relevantFeature namedInFirstDefinition : E → Prop)
    (adequate : Prop)
    (relevance : relevantFeature keys)
    (omission : ¬ namedInFirstDefinition keys)
    (exhaustiveness : adequate → ∀ x, relevantFeature x → namedInFirstDefinition x)
    : ¬ adequate := fun h => omission (exhaustiveness h keys relevance)

/-- ST Suppl. 7.1. Knowledge under an office (reply 1). -/
theorem knowledge_as_a_private_person_can_coexist_with_absence_of_knowledge_as_judge
    (E F : Type)
    (priest : E)
    (fault : F)
    (knowsPrivately knowsJudicially : E → F → Prop)
    (publicKnowledge : knowsPrivately priest fault)
    (priorToHearing : ¬ knowsJudicially priest fault)
    : ¬ (∀ x y, knowsPrivately x y → knowsJudicially x y) := fun h => priorToHearing (h priest fault publicKnowledge)

/-- ST Suppl. 7.1. Hope in a person already living by charity (reply 2). -/
theorem the_primary_motive_at_confession_need_not_be_the_earliest_movement_of_penance
    (fear charity hopeAtConfession : Nat)
    (preparation : fear < charity)
    (formedAct : charity ≤ hopeAtConfession)
    : fear < hopeAtConfession := Nat.lt_of_lt_of_le preparation formedAct

/-- ST Suppl. 7.1. The addressee of the disclosure (reply 3). -/
theorem disclosure_to_the_priest_and_concealment_from_others_are_consistent
    (E F : Type)
    (priest other : E)
    (fault : F)
    (disclosedTo : F → E → Prop)
    (hearing : disclosedTo fault priest)
    (secrecy : ¬ disclosedTo fault other)
    : priest ≠ other ∧ (∃ x, disclosedTo fault x) := ⟨fun h => secrecy (h ▸ hearing), ⟨priest, hearing⟩⟩

/-- ST Suppl. 7.1. Definitions framed through different causes (reply 4). -/
theorem two_descriptions_can_attend_to_different_causes_of_one_act
    (E F : Type)
    (first second : E)
    (act : F)
    (describes : E → F → Prop)
    (mentionsKeys : E → Prop)
    (one : describes first act)
    (another : describes second act)
    (firstScope : ¬ mentionsKeys first)
    (secondScope : mentionsKeys second)
    : ∃ x y, describes x act ∧ describes y act ∧ x ≠ y := ⟨first, second, one, another, fun h => firstScope (h ▸ secondScope)⟩

/-- ST Suppl. 7.2. Natural aptitude for virtue (objection 1). -/
theorem restricting_every_virtuous_act_to_natural_law_would_exclude_the_instituted_rite
    (E : Type)
    (rite : E)
    (naturalPrescription virtuousAct : E → Prop)
    (institution : ¬ naturalPrescription rite)
    (proposedUniversality : ∀ x, virtuousAct x → naturalPrescription x)
    : ¬ virtuousAct rite := fun h => institution (proposedUniversality rite h)

/-- ST Suppl. 7.2. The question about an innocent person (objection 2). -/
theorem requiring_every_virtuous_act_to_be_available_to_the_innocent_would_exclude_an_act_about_past_fault
    (E : Type)
    (confessesFault : E)
    (availableToInnocent virtuousAct : E → Prop)
    (objectMissing : ¬ availableToInnocent confessesFault)
    (test : ∀ x, virtuousAct x → availableToInnocent x)
    : ¬ virtuousAct confessesFault := fun h => objectMissing (test confessesFault h)

/-- ST Suppl. 7.2. Sacramental grace and the virtues (objection 3). -/
theorem distinct_graces_would_imply_exclusive_classes_of_acts_only_with_a_disjointness_premise
    (E : Type)
    (confession : E)
    (sacramental virtuous : E → Prop)
    (rite : sacramental confession)
    (disjointness : ∀ x, sacramental x → ¬ virtuous x)
    : ¬ virtuous confession := disjointness confession rite

/-- ST Suppl. 7.2. The affirmative Leonine conclusion and a transcription discrepancy (contrary argument 1). -/
theorem the_transcribed_negative_conflicts_with_the_affirmative_conclusion_of_the_leonine_edition
    (E : Type)
    (confession : E)
    (commanded virtuous : E → Prop)
    (rule : ∀ x, commanded x → virtuous x)
    (instanceOfPrecept : commanded confession)
    : virtuous confession ∧ ¬ (¬ virtuous confession) := ⟨rule confession instanceOfPrecept, fun h => h (rule confession instanceOfPrecept)⟩

/-- ST Suppl. 7.2. Merit as an independent ground (contrary argument 2). -/
theorem meritorious_confession_meets_the_criterion_for_an_act_of_virtue_in_the_second_contrary_argument
    (E : Type)
    (confession : E)
    (opensHeaven meritorious virtuous : E → Prop)
    (master : opensHeaven confession)
    (merit : ∀ x, opensHeaven x → meritorious x)
    (criterion : ∀ x, meritorious x → virtuous x)
    : virtuous confession := criterion confession (merit confession master)

/-- ST Suppl. 7.2. Truth in general and the rite’s circumstances (reply 1). -/
theorem natural_inclination_to_truth_and_divine_specification_of_circumstances_have_distinct_objects
    (E : Type)
    (generalTruth specifiedForm : E)
    (naturallyInclined divinelyDetermined : E → Prop)
    (inclination : naturallyInclined generalTruth)
    (institution : divinelyDetermined specifiedForm)
    (difference : generalTruth ≠ specifiedForm)
    : ∃ x y, naturallyInclined x ∧ divinelyDetermined y ∧ x ≠ y := ⟨generalTruth, specifiedForm, inclination, institution, difference⟩

/-- ST Suppl. 7.2. Habit and exercise in an innocent person (reply 2). -/
theorem a_habit_can_be_present_while_the_object_of_its_particular_act_is_absent
    (E : Type)
    (innocent : E)
    (hasHabit previouslySinned makesPenitentialConfession : E → Prop)
    (virtue : hasHabit innocent)
    (innocence : ¬ previouslySinned innocent)
    (object : ∀ x, makesPenitentialConfession x → previouslySinned x)
    : hasHabit innocent ∧ ¬ makesPenitentialConfession innocent := ⟨virtue, fun h => innocence (object innocent h)⟩

/-- ST Suppl. 7.2. Distinct respects of one act (reply 3). -/
theorem a_freely_chosen_graced_act_can_also_be_a_sacramental_remedy
    (E : Type)
    (act : E)
    (proceedsFromGracedChoice appointedRemedy virtuous sacramental : E → Prop)
    (choice : proceedsFromGracedChoice act)
    (remedy : appointedRemedy act)
    (moralRule : ∀ x, proceedsFromGracedChoice x → virtuous x)
    (ritualRule : ∀ x, appointedRemedy x → sacramental x)
    : ∃ x, virtuous x ∧ sacramental x := ⟨act, moralRule act choice, ritualRule act remedy⟩

/-- ST Suppl. 7.3. Hope as a cause (objection 1). -/
theorem the_argument_for_hope_as_eliciting_virtue_requires_every_motive_to_be_an_eliciting_principle
    (E : Type)
    (hope : E)
    (movesToConfession elicitsConfession : E → Prop)
    (motive : movesToConfession hope)
    (proposedIdentity : ∀ x, movesToConfession x → elicitsConfession x)
    : elicitsConfession hope := proposedIdentity hope motive

/-- ST Suppl. 7.3. The association with shame (objection 2). -/
theorem the_inference_to_temperance_depends_on_treating_shame_as_the_eliciting_cause
    (E : Type)
    (shame : E)
    (associatedWithTemperance elicits : E → Prop)
    (actOfTemperance : Prop)
    (association : associatedWithTemperance shame)
    (proposedCause : elicits shame)
    (classification : ∀ x, associatedWithTemperance x → elicits x → actOfTemperance)
    : actOfTemperance := classification shame association proposedCause

/-- ST Suppl. 7.3. Wisdom, truth and mercy (objection 3). -/
theorem the_argument_from_wisdom_to_excluding_penance_requires_an_exclusive_appropriation
    (E : Type)
    (confession : E)
    (associatedWithWisdom actOfPenance : E → Prop)
    (truth : associatedWithWisdom confession)
    (exclusivity : ∀ x, associatedWithWisdom x → ¬ actOfPenance x)
    : ¬ actOfPenance confession := exclusivity confession truth

/-- ST Suppl. 7.3. Judgment and eternal life (objection 4). -/
theorem different_creedal_motives_would_separate_the_virtues_if_each_act_shared_the_motive_of_every_part
    (E : Type)
    (confession penance : E)
    (principallyMovedByJudgment : E → Prop)
    (fear : principallyMovedByJudgment penance)
    (hope : ¬ principallyMovedByJudgment confession)
    : confession ≠ penance := fun h => hope (h ▸ fear)

/-- ST Suppl. 7.3. The virtue of truthfulness (objection 5). -/
theorem mere_truthful_self_manifestation_would_fix_the_eliciting_virtue_only_under_an_exhaustive_criterion
    (E : Type)
    (confession : E)
    (manifestsTruth elicitedByTruthAlone : E → Prop)
    (speech : manifestsTruth confession)
    (proposedSufficiency : ∀ x, manifestsTruth x → elicitedByTruthAlone x)
    : elicitedByTruthAlone confession := proposedSufficiency confession speech

/-- ST Suppl. 7.3. The end common to confession and penance (contrary argument 1). -/
theorem the_specific_end_of_removing_a_fault_connects_confession_with_penance
    (E : Type)
    (act : E)
    (orderedToRemovalOfFault actOfPenance : E → Prop)
    (aim : orderedToRemovalOfFault act)
    (specificity : ∀ x, orderedToRemovalOfFault x → actOfPenance x)
    : actOfPenance act := specificity act aim

/-- ST Suppl. 7.3. Command and elicitation (reply 1). -/
theorem commanding_confession_does_not_require_hope_to_elicit_it
    (E : Type)
    (hope : E)
    (commandsConfession elicitsConfession : E → Prop)
    (imperative : commandsConfession hope)
    (distinction : ¬ elicitsConfession hope)
    : ¬ (∀ x, commandsConfession x → elicitsConfession x) := fun h => distinction (h hope imperative)

/-- ST Suppl. 7.3. The penal contribution of shame (reply 2). -/
theorem a_difficulty_that_inhibits_speech_can_share_in_satisfaction_without_eliciting_the_speech
    (E : Type)
    (shame : E)
    (impedesAvowal contributesToPenalty elicitsAvowal : E → Prop)
    (barrier : impedesAvowal shame)
    (costlyAct : contributesToPenalty shame)
    (causeRule : ∀ x, impedesAvowal x → ¬ elicitsAvowal x)
    : contributesToPenalty shame ∧ ¬ elicitsAvowal shame := ⟨costlyAct, causeRule shame barrier⟩

/-- ST Suppl. 7.3. Three appropriations (reply 3). -/
theorem different_parts_of_penance_may_be_appropriated_to_different_attributes
    (E F : Type)
    (contrition confession satisfaction : E)
    (goodness wisdom power : F)
    (appropriatedTo : E → F → Prop)
    (faultRegretted : appropriatedTo contrition goodness)
    (truthShown : appropriatedTo confession wisdom)
    (labor : appropriatedTo satisfaction power)
    : ∃ x y z, appropriatedTo x goodness ∧ appropriatedTo y wisdom ∧ appropriatedTo z power := ⟨contrition, confession, satisfaction, faultRegretted, truthShown, labor⟩

/-- ST Suppl. 7.3. Hope and fear by part (reply 4). -/
theorem the_primary_motive_of_a_part_can_differ_from_the_motive_named_for_the_whole_through_another_part
    (E : Type)
    (confession contrition : E)
    (chieflyMovesByHope : E → Prop)
    (confessionsMotive : chieflyMovesByHope confession)
    (contrastOfBeginnings : ¬ chieflyMovesByHope contrition)
    : confession ≠ contrition := fun h => contrastOfBeginnings (h ▸ confessionsMotive)

end Aquinas.Supplement
