import Scholasticism.Aquinas.TheMeanInGreatThingsAndTheConnectionOfVirtuousHabitsDisputed

namespace Aquinas.ConfidenceSecurityAndTheExternalMeansOfGreatWorksDisputed

/-- II-II.129.5, arg. 1. The objection takes Seneca’s and Cicero’s identification of the two names literally. If they name one virtue and no virtue is its own proper part, their proposed proper-part relation fails. Its premise of strict identity is what the reply qualifies. -/
theorem the_identification_of_magnanimity_with_fortitude_would_exclude_only_a_proper_part_relation
    {V : Type}
    (properPart : V → V → Prop)
    (magnanimity fortitude : V)
    (identityOfHabits : magnanimity = fortitude)
    (irreflexive : ∀ v, ¬ properPart v v) :
    ¬ properPart magnanimity fortitude := fun h => irreflexive fortitude (identityOfHabits ▸ h)

/-- II-II.129.5, arg. 2. The objection cites Aristotle’s denial that the magnanimous person loves danger. It would establish incompatibility only if every act related to fortitude required such an indiscriminate desire. -/
theorem the_objection_from_dislike_of_danger_requires_fortitude_to_be_an_indiscriminate_desire_for_it
    {P : Type}
    (indiscriminatelyLovesDanger akinToFortitude : P → Prop)
    (person : P)
    (aristotle : ¬ indiscriminatelyLovesDanger person)
    (necessity : ∀ p, akinToFortitude p → indiscriminatelyLovesDanger p) :
    ¬ akinToFortitude person := fun h => aristotle (necessity person h)

/-- II-II.129.5, arg. 3. The objection compares hope for a great good with fear of a great evil. Its ranking requires transferring the priority of good to the virtues without considering the good preserved by fortitude. -/
theorem the_priority_of_good_over_evil_determines_the_rank_of_the_virtues_only_if_rank_follows_their_immediate_objects
    {V G : Type}
    (immediateObject : V → G)
    (higherObject : G → G → Prop)
    (higherVirtue : V → V → Prop)
    (magnanimity fortitude : V)
    (comparison : higherObject (immediateObject magnanimity) (immediateObject fortitude))
    (transfer : ∀ v w, higherObject (immediateObject v) (immediateObject w) → higherVirtue v w) :
    higherVirtue magnanimity fortitude := transfer magnanimity fortitude comparison

/-- II-II.129.5, s. c.. The contrary reports two lists of parts. Aquinas explains magnanimity’s annexation by firmness in pursuit of an arduous good with a lesser degree of difficulty than the principal matter of courage. -/
theorem the_classification_in_macrobius_and_andronicus_uses_the_shared_firmness_of_habits_with_different_matters
    {V : Type}
    (steadyAboutArduous treatsMortalDanger alliedToFortitude : V → Prop)
    (magnanimity : V)
    (steady : steadyAboutArduous magnanimity)
    (differentMatter : ¬ treatsMortalDanger magnanimity)
    (alliance : ∀ v, steadyAboutArduous v → (¬ treatsMortalDanger v) → alliedToFortitude v) :
    alliedToFortitude magnanimity := Aquinas.MagnanimityAndHonor.firmness_in_a_lesser_difficulty_explains_the_alliance_with_fortitude steadyAboutArduous treatsMortalDanger alliedToFortitude magnanimity steady differentMatter alliance

/-- II-II.129.5, ad 1. Aquinas grants a loose identification through good accomplished in withstanding an evil. The differing formal difficulties preserve a distinction between the habits, as already established for cardinal virtues sharing firmness. -/
theorem the_good_of_remaining_unconquered_and_the_good_of_attaining_a_great_object_can_be_named_together_under_different_descriptions
    {V G : Type}
    (firm : V → Prop)
    (kindOfDifficulty : V → G)
    (courage magnanimity : V)
    (first : firm courage)
    (second : firm magnanimity)
    (comparison : kindOfDifficulty courage ≠ kindOfDifficulty magnanimity) :
    firm courage ∧ firm magnanimity ∧ courage ≠ magnanimity := Aquinas.MoralCardinalVirtues.special_matter_distinguishes_cardinal_habits firm kindOfDifficulty courage magnanimity first second comparison

/-- II-II.129.5, ad 2. Aquinas distinguishes undertaking a grave difficulty for a worthy good from treating every occasion as important. A preference directed to what is genuinely weighty counterexamples indiscriminate eagerness. -/
theorem readiness_for_a_great_good_does_not_entail_equal_readiness_for_every_trifling_object
    {G : Type}
    (readyFor : G → Prop)
    (worthy trifling : G)
    (serious : readyFor worthy)
    (limit : ¬ readyFor trifling) :
    readyFor worthy ∧ ¬ (∀ g, readyFor g) := ⟨serious,fun h => limit (h trifling)⟩

/-- II-II.129.5, ad 3. Aquinas treats pursuit of good as direct, and endurance of evil as for the preservation of a good. Greater difficulty of remaining firm can therefore lie with the feared evil while the good remains prior as an end. -/
theorem the_priority_of_good_among_objects_and_the_difficulty_of_firmness_in_the_face_of_evil_are_different_comparisons
    {G : Type}
    (higherAsEnd harderToWithstand : G → G → Prop)
    (good evil : G)
    (objectOrder : higherAsEnd good evil)
    (difficulty : harderToWithstand evil good)
    (asymmetry : ∀ a b, harderToWithstand a b → ¬ harderToWithstand b a) :
    higherAsEnd good evil ∧ ¬ harderToWithstand good evil := ⟨objectOrder,asymmetry evil good difficulty⟩

/-- II-II.129.6, arg. 1. The objection reads 2 Corinthians 3 as assigning confidence to another’s help. It excludes that case from magnanimity only under the premise that magnanimity precludes relying on another. -/
theorem pauls_confidence_through_christ_challenges_a_definition_of_magnanimity_by_complete_self_sufficiency
    {P : Type}
    (trustsAnother magnanimous : P → Prop)
    (person : P)
    (paul : trustsAnother person)
    (selfSufficiency : ∀ p, magnanimous p → ¬ trustsAnother p) :
    ¬ magnanimous person := fun h => selfSufficiency person h paul

/-- II-II.129.6, arg. 2. The objector interprets Isaiah 12 as connecting confidence with absence of fear. It needs an exclusive classification by that contrast to assign confidence solely to fortitude. -/
theorem the_opposition_to_fear_in_isaiah_determines_an_exclusive_affiliation_only_under_a_further_rule
    {A : Type}
    (displacesFear belongsOnlyToFortitude : A → Prop)
    (confidence : A)
    (isaiah : displacesFear confidence)
    (exclusivity : ∀ a, displacesFear a → belongsOnlyToFortitude a) :
    belongsOnlyToFortitude confidence := exclusivity confidence isaiah

/-- II-II.129.6, arg. 3. The objector cites Hebrews 3 and Macrobius’s list. To derive a separate virtue from a reward one must suppose that every meritorious condition is itself a separate habit, rather than a way of exercising an existing habit. -/
theorem the_promised_reward_for_confidence_in_hebrews_does_not_by_itself_identify_a_distinct_habit
    {A : Type}
    (promisedReward distinctVirtue : A → Prop)
    (confidence : A)
    (hebrews : promisedReward confidence)
    (exclusivity : ∀ a, promisedReward a → distinctVirtue a) :
    distinctVirtue confidence := exclusivity confidence hebrews

/-- II-II.129.6, s. c. The earlier division provides the component called confidence. -/
theorem the_integral_work_called_confidence_has_a_place_in_ciceros_division_of_fortitude :
    ∃ mode stage, Aquinas.PartsOfFortitude.component mode stage = .confidence :=
  Aquinas.PartsOfFortitude.each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude.1 .confidence

/-- II-II.129.6, ad 1. Aquinas reads Aristotle’s qualification as allowing the ordinary need for human assistance and, in his theological account, divine help. The argument about credible promised help applies to the social case in which a capable friend offers support. -/
theorem the_help_of_a_friend_can_ground_confidence_without_claiming_that_a_human_person_needs_no_assistance
    {P : Type}
    (trustsPromisedHelp firmlyHopes confident : P → Prop)
    (person : P)
    (trust : trustsPromisedHelp person)
    (expectation : ∀ p, trustsPromisedHelp p → firmlyHopes p)
    (confidence : ∀ p, firmlyHopes p → confident p) :
    confident person := Aquinas.MagnanimityAndHonor.credible_promised_assistance_can_strengthen_hope trustsPromisedHelp firmlyHopes confident person trust expectation confidence

/-- II-II.129.6, ad 2. Aquinas compares contrary movements toward one good with the opposition of hope and fear by the aspect of their respective objects. The earlier proof identifies exactly the difference in the formal object needed for the second comparison. -/
theorem the_relation_of_strengthened_hope_to_fear_differs_from_its_relation_to_despair_about_the_same_good
    {A G : Type}
    (object : A → G)
    (apprehendedGood apprehendedEvil : G → Prop)
    (fear hope : A)
    (evil : apprehendedEvil (object fear))
    (good : apprehendedGood (object hope))
    (contrast : ∀ g, apprehendedGood g → ¬ apprehendedEvil g) :
    object fear ≠ object hope := Aquinas.MoralFear.fear_and_hope_distinguished_by_object object apprehendedGood apprehendedEvil fear hope evil good contrast

/-- II-II.129.6, ad 3. Aquinas calls confidence a mode of hope strengthened by settled judgment. The formal comparison distinguishes the varying mode from the common matter that fixes the species. This explains the reference to an integral condition in the terminology of parts. -/
theorem a_variation_in_the_firmness_of_hope_need_not_introduce_a_new_species_of_virtue
    {A M S : Type}
    (matter : A → M)
    (kind : A → S)
    (confident ordinary : A)
    (shared : matter confident = matter ordinary)
    (differentiation : ∀ a b, matter a = matter b → kind a = kind b) :
    kind confident = kind ordinary := differentiation confident ordinary shared

/-- II-II.129.7, arg. 1. The objector takes freedom from disturbance as the work of fortitude, then identifies it with fortitude itself. A necessary premise is that sharing that condition settles identity of the two descriptions. -/
theorem equating_security_with_fortitude_requires_every_quiet_condition_to_constitute_the_whole_virtue
    {P : Type}
    (quietInFear hasFortitude : P → Prop)
    (person : P)
    (security : quietInFear person)
    (identification : ∀ p, quietInFear p → hasFortitude p) :
    hasFortitude person := identification person security

/-- II-II.129.7, arg. 2. The objector combines Isidore’s etymology with Paul’s exhortation to concern oneself with worthy action. The conflict arises if absence of care means absence of every fitting concern. -/
theorem deriving_security_from_absence_of_care_conflicts_with_second_timothy_only_under_an_unrestricted_reading
    {P : Type}
    (secure caresForWorthyWork : P → Prop)
    (person : P)
    (worthyConcern : caresForWorthyWork person)
    (unrestricted : ∀ p, secure p → ¬ caresForWorthyWork p) :
    ¬ secure person := fun h => unrestricted person h worthyConcern

/-- II-II.129.7, arg. 3. The objector cites Job 11 and distinguishes virtue from reward. Exclusion of security from every present virtuous condition further requires that nothing promised as reward can be participated in already. -/
theorem jobs_description_of_security_as_reward_excludes_its_present_role_only_if_reward_has_no_earlier_participation
    {G : Type}
    (promisedReward presentCondition : G → Prop)
    (security : G)
    (job : promisedReward security)
    (exclusive : ∀ g, promisedReward g → ¬ presentCondition g) :
    ¬ presentCondition security := exclusive security job

/-- II-II.129.7, s. c.. The contrary invokes Cicero on composure under disturbance and fortune. Aquinas explains security’s relation to magnanimity indirectly, since disabling fear can impede hope and calm can remove that impediment. -/
theorem the_quiet_cicero_attributes_to_the_great_souled_person_can_remove_an_obstacle_to_hope
    {P : Type}
    (secure freeOfParalyzingFear facesHopeObstacle : P → Prop)
    (person : P)
    (security : secure person)
    (quiet : ∀ p, secure p → freeOfParalyzingFear p)
    (condition : ∀ p, facesHopeObstacle p → ¬ freeOfParalyzingFear p) :
    ¬ facesHopeObstacle person := Aquinas.MagnanimityAndHonor.removing_fear_can_assist_magnanimity_by_removing_an_impediment_to_hope secure freeOfParalyzingFear facesHopeObstacle person security quiet condition

/-- II-II.129.7, ad 1. Aquinas locates the praise of fortitude in firmness under passions rather than an absence of fear as such. The earlier case of deficient appreciation gives a witness against an unrestricted equation of quiet with virtuous fearlessness. -/
theorem mere_quiet_cannot_supply_firmness_of_character_when_a_person_has_failed_to_appreciate_a_good
    {A : Type}
    (disregardsGood lacksDueFear virtuousFearlessness : A → Prop)
    (attitude : A)
    (neglect : disregardsGood attitude)
    (relation : ∀ a, disregardsGood a → lacksDueFear a)
    (measure : ∀ a, virtuousFearlessness a → ¬ lacksDueFear a) :
    ¬ virtuousFearlessness attitude := Aquinas.FearlessnessAndMeasure.absence_of_fear_can_reflect_a_defective_appreciation_of_a_good disregardsGood lacksDueFear virtuousFearlessness attitude neglect relation measure

/-- II-II.129.7, ad 2. Aquinas limits the praise of security to cases where the thing need not be feared. This qualification preserves the apostolic commendation of fitting care alongside freedom from unreasonable perturbation. -/
theorem an_appropriate_cessation_of_worry_can_coexist_with_attention_to_the_good_one_ought_to_do
    {P : Type}
    (freeOfUndueWorry caresForWorthyWork : P → Prop)
    (person : P)
    (security : freeOfUndueWorry person)
    (attention : caresForWorthyWork person) :
    ¬ (∀ p, freeOfUndueWorry p → ¬ caresForWorthyWork p) := fun h => h person security attention

/-- II-II.129.7, ad 3. The reply compares virtue’s present participation in future beatitude with the fullness of its reward. The earlier distinction between inception and completion of a reward applies to security in the two states. -/
theorem incipient_security_as_a_condition_of_virtue_is_compatible_with_perfect_security_as_reward
    {R S : Type}
    (begins complete : R → S → Prop)
    (present future : S)
    (security : R)
    (participation : begins security present ∧ ¬ complete security present)
    (fulfillment : complete security future) :
    begins security present ∧ complete security future ∧ present ≠ future := Aquinas.MoralBeatitudes.a_reward_can_begin_before_its_completion begins complete present future security participation fulfillment

/-- II-II.129.8, arg. 1. The objector uses Seneca’s account of the sufficiency of virtue. Excluding the usefulness of material means requires treating sufficiency for possessing the habit as sufficiency for acting under every external circumstance. -/
theorem senecas_sufficiency_claim_excludes_external_help_only_if_sufficiency_to_exist_is_sufficiency_for_every_exercise
    {V : Type}
    (selfSufficient canUseExternalHelp : V → Prop)
    (magnanimity : V)
    (seneca : selfSufficient magnanimity)
    (strongReading : ∀ v, selfSufficient v → ¬ canUseExternalHelp v) :
    ¬ canUseExternalHelp magnanimity := strongReading magnanimity seneca

/-- II-II.129.8, arg. 2. The objection reads Cicero as praising disregard of fortune. This can deny all assistance from external resources only if declining to esteem them highly rules out using them for the sake of a good deed. -/
theorem ciceros_contempt_for_fortune_excludes_usefulness_only_if_the_evaluations_are_incompatible
    {G : Type}
    (heldLightly usefulForAction : G → Prop)
    (wealth : G)
    (cicero : heldLightly wealth)
    (exclusive : ∀ g, heldLightly g → ¬ usefulForAction g) :
    ¬ usefulForAction wealth := exclusive wealth cicero

/-- II-II.129.8, arg. 3. The objection contrasts Aristotle’s composure under misfortune with the assertion that everyone grieves over what had been useful. Its conclusion requires the stronger premise that any useful instrument would be deeply grieved over if lost. -/
theorem absence_of_great_sorrow_at_a_loss_implies_no_usefulness_only_given_a_rule_about_emotional_response
    {G : Type}
    (helpful deeplyGrievedIfLost : G → Prop)
    (resource : G)
    (composure : ¬ deeplyGrievedIfLost resource)
    (response : ∀ g, helpful g → deeplyGrievedIfLost g) :
    ¬ helpful resource := fun h => composure (response resource h)

/-- II-II.129.8, s. c.. The contrary cites Aristotle on goods of fortune. The answer distinguishes their influence on reputation from the advantage they provide for actually accomplishing a virtuous undertaking. The proof concerns the latter. -/
theorem resources_can_assist_a_great_work_by_enabling_its_execution
    {P A : Type}
    (hasMeans canExecute : P → A → Prop)
    (goodWork : A → Prop)
    (person : P)
    (work : A)
    (resources : hasMeans person work)
    (worthy : goodWork work)
    (practicalAid : ∀ p a, hasMeans p a → goodWork a → canExecute p a) :
    canExecute person work := Aquinas.MagnanimityAndHonor.external_goods_can_aid_execution_without_constituting_the_virtue hasMeans canExecute goodWork person work resources worthy practicalAid

/-- II-II.129.8, ad 1. Aquinas interprets sufficiency as applying to the being of virtue and resources as aids to its more ready exercise. A person possessing the disposition but lacking the materials for a particular work distinguishes the two claims. -/
theorem a_person_can_have_the_habit_without_the_external_means_for_a_particular_large_work
    {P : Type}
    (hasHabit hasMeans canDoThisWork : P → Prop)
    (person : P)
    (virtue : hasHabit person)
    (limitation : ¬ hasMeans person)
    (task : ∀ p, canDoThisWork p → hasMeans p) :
    hasHabit person ∧ ¬ canDoThisWork person := ⟨virtue,fun h => limitation (task person h)⟩

/-- II-II.129.8, ad 2. The reply interprets contempt of externals as refusing any unworthy act for their sake, and retains their instrumental use. A case where the resource helps but its acquisition cannot justify wrong defuses the alleged incompatibility. -/
theorem treating_wealth_as_an_instrument_need_not_commit_an_agent_to_doing_wrong_for_it
    {G : Type}
    (useful justifiesWrong : G → Prop)
    (means : G)
    (instrument : useful means)
    (bound : ¬ justifiesWrong means) :
    ¬ (∀ g, useful g → justifiesWrong g) := fun h => bound (h means instrument)

/-- II-II.129.8, ad 3. The reply relates intensity of reaction to the magnitude ascribed to a good. Helpful goods can be held below the rank that would account for extreme elation or distress. The proof treats Aquinas’s comparison as a condition on appraisals. -/
theorem valuing_an_external_good_as_useful_does_not_entail_distress_proportionate_to_the_loss_of_a_final_good
    {G : Type}
    (useful rankedGreat deeplyGrievedIfLost : G → Prop)
    (resource : G)
    (instrument : useful resource)
    (lower : ¬ rankedGreat resource)
    (estimate : ∀ g, deeplyGrievedIfLost g → rankedGreat g) :
    useful resource ∧ ¬ deeplyGrievedIfLost resource := ⟨instrument,fun h => lower (estimate resource h)⟩

end Aquinas.ConfidenceSecurityAndTheExternalMeansOfGreatWorksDisputed
