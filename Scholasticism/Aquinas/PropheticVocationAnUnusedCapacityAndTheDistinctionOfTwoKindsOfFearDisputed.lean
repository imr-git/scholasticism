import Scholasticism.Aquinas.MoralVenialEffects
import Scholasticism.Aquinas.TheEndsOfCapitalVicesAndGregorysSevenDaughtersOfVaingloryDisputed

namespace Aquinas.PropheticVocationAnUnusedCapacityAndTheDistinctionOfTwoKindsOfFearDisputed

/-- II-II.133.1, arg. 1. The objection infers innocence from Aristotle’s reported denial that the small-souled person is bad. Aquinas answers by identifying a narrower sense concerned with harming others. The argument depends on the wider sense having the very same extension. -/
theorem aristotles_denial_of_badness_would_exclude_fault_only_if_both_claims_used_the_same_sense_of_bad
    {P : Type}
    (underAristotlesSense blameworthy sinful : P → Prop)
    (person : P)
    (aristotle : ¬ underAristotlesSense person)
    (equivocationRemoved : ∀ p, blameworthy p → underAristotlesSense p)
    (norm : ∀ p, sinful p → blameworthy p) :
    ¬ sinful person := fun h => aristotle (equivocationRemoved person (norm person h))

/-- II-II.133.1, arg. 2. The objector moves from worthiness of great things to virtue and then to absence of fault. Aquinas specifically disputes the last move by distinguishing possessing a habit from using it in this choice. -/
theorem worthiness_of_great_goods_would_exclude_every_fault_only_under_a_rule_that_possessing_virtue_excludes_every_sin
    {P : Type}
    (worthy virtuous freeOfFault : P → Prop)
    (person : P)
    (desert : worthy person)
    (honor : ∀ p, worthy p → virtuous p)
    (impeccability : ∀ p, virtuous p → freeOfFault p) :
    freeOfFault person := impeccability person (honor person desert)

/-- II-II.133.1, arg. 3. The objector cites Sirach 10 on pride as a beginning of sin and contrasts the low appraisal of one’s capacity. The inference needs pride’s exaltation and the low appraisal to concern the same respect. -/
theorem a_low_estimate_of_one_capacity_excludes_pride_only_if_pride_must_exalt_that_very_capacity
    {A : Type}
    (underestimatesOwnCapacity sourcedInPride sinful : A → Prop)
    (withdrawal : A)
    (lowEstimate : underestimatesOwnCapacity withdrawal)
    (restrictedGround : ∀ a, underestimatesOwnCapacity a → ¬ sourcedInPride a)
    (sirachAsUniversal : ∀ a, sinful a → sourcedInPride a) :
    ¬ sinful withdrawal := fun h => restrictedGround withdrawal lowEstimate (sirachAsUniversal withdrawal h)

/-- II-II.133.1, arg. 4. The objection appeals to Exodus 3 and Jeremiah 1. A prophet’s humble first refusal, accepted as blameless in the example, defeats the unrestricted rule; it leaves the case of obstinate refusal open. -/
theorem the_humble_hesitation_of_moses_or_jeremiah_challenges_a_rule_calling_every_initial_refusal_sinful
    {P : Type}
    (initiallyDeclines culpable : P → Prop)
    (prophet : P)
    (narrative : initiallyDeclines prophet)
    (reverence : ¬ culpable prophet) :
    ¬ (∀ p, initiallyDeclines p → culpable p) := fun h => reverence (h prophet narrative)

/-- II-II.133.1, s. c.. The contrary cites Colossians 3 on parents and the danger of discouragement. It reads the condition to be avoided in the moral life through the premise that a moral defect of this kind is a fault. -/
theorem pauls_warning_against_discouraging_children_identifies_a_defect_in_the_moral_life_under_the_contrarys_norm
    {D : Type}
    (toBeAvoidedInMorals fault : D → Prop)
    (smallnessOfSoul : D)
    (paul : toBeAvoidedInMorals smallnessOfSoul)
    (norm : ∀ d, toBeAvoidedInMorals d → fault d) :
    fault smallnessOfSoul := norm smallnessOfSoul paul

/-- II-II.133.1, ad 1. Aquinas restricts Aristotle’s description to directly harming others. Gregory’s example of a person who could help by preaching gives a possible loss by omission. The two descriptions can hold of one case. -/
theorem an_omission_can_deprive_a_neighbor_of_help_without_being_a_direct_injury
    {A : Type}
    (omitsAvailableHelp neighborMissesBenefit directlyInjures : A → Prop)
    (refusal : A)
    (omission : omitsAvailableHelp refusal)
    (lostOpportunity : ∀ a, omitsAvailableHelp a → neighborMissesBenefit a)
    (mode : ¬ directlyInjures refusal) :
    ∃ a, neighborMissesBenefit a ∧ ¬ directlyInjures a := ⟨refusal,lostOpportunity refusal omission,mode⟩

/-- II-II.133.1, ad 2. The reply distinguishes venial nonuse of a habit from mortal sin’s destruction of an infused habit. An alternative ground of worthiness is an aptitude furnished by nature, knowledge or circumstances. The selected proof applies the earlier account of impeded use to the venial case. -/
theorem an_omission_can_impede_the_exercise_of_a_habit_while_its_venial_character_allows_the_habit_to_remain
    {A : Type}
    (venial impedesUse preservesHabit properStain : A → Prop)
    (omission : A)
    (lesserFault : venial omission)
    (retained : ∀ a, venial a → impedesUse a ∧ preservesHabit a)
    (loss : ∀ a, properStain a → ¬ preservesHabit a) :
    impedesUse omission ∧ ¬ properStain omission := Aquinas.MoralVenialEffects.venial_disorder_impedes_use_while_preserving_habitual_splendor venial impedesUse preservesHabit properStain omission lesserFault retained loss

theorem a_person_may_underrate_a_real_ability_while_overrating_the_authority_of_their_judgment_about_it : ∃ estimate capacity claimedAuthority dueAuthority : Nat, estimate < capacity ∧ dueAuthority < claimedAuthority := ⟨1,4,3,1,by decide⟩

/-- II-II.133.1, ad 4. The reply distinguishes the weakness Moses and Jeremiah considered from the grace under which God called them. Applying the earlier assistance result to the specifically supported vocation reconciles the two judgments. Their hesitation is described as free from obstinate refusal. -/
theorem the_prophets_sense_of_personal_insufficiency_is_consistent_with_fitness_for_an_office_received_with_divine_assistance
    {G : Type}
    (unassisted aided called fitting : G → Prop)
    (office : G)
    (weakness : ¬ unassisted office)
    (grace : aided office)
    (vocation : called office)
    (theologicalGround : ∀ g, aided g → called g → fitting g) :
    ∃ g, fitting g ∧ ¬ unassisted g := Aquinas.PresentCapacityAssistanceAndTheMeasureOfPresumptionDisputed.a_work_unattainable_by_unaided_power_can_be_a_fitting_object_when_fitting_help_is_available unassisted aided called fitting office weakness grace vocation theologicalGround

/-- II-II.133.2, arg. 1. Aristotle’s statement supplies an erroneous self-assessment. An attribution to practical judgment follows under the objector’s rule, but excludes a distinct direct opposition only under an additional exclusivity premise. -/
theorem ignorance_of_oneself_identifies_an_intellectual_feature_without_settling_the_proper_object_of_the_withdrawal
    {A : Type}
    (ignorantOfCapacity defectiveJudgment opposedToMagnanimity : A → Prop)
    (withdrawal : A)
    (aristotle : ignorantOfCapacity withdrawal)
    (inference : ∀ a, ignorantOfCapacity a → defectiveJudgment a)
    (exclusive : ∀ a, defectiveJudgment a → ¬ opposedToMagnanimity a) :
    ¬ opposedToMagnanimity withdrawal := exclusive withdrawal (inference withdrawal aristotle)

/-- II-II.133.2, arg. 2. The objection calls the servant slothful, comparing Matthew 25 with Aristotle. The theorem uses the interpretation of the entrusted resource to establish the omitted fitting work; identifying the proper opposition of the vice is a further question. -/
theorem the_unused_talent_gives_an_omission_of_work_for_which_the_servant_received_a_capacity
    {A : Type}
    (suited fearfullyAbandoned realizesDue : A → Prop)
    (task : A)
    (gift : suited task)
    (refusal : fearfullyAbandoned task)
    (omission : ∀ a, fearfullyAbandoned a → ¬ realizesDue a) :
    ∃ a, suited a ∧ ¬ realizesDue a := Aquinas.FaintheartednessAndCapacity.refusing_a_fitting_work_can_fall_short_of_ones_capacity suited fearfullyAbandoned realizesDue task gift refusal omission

/-- II-II.133.2, arg. 3. The objection cites Isaiah 35 on fear and Colossians 3 on provocation. The earlier cause-versus-matter distinction allows fear to be a cause of withdrawal while withdrawal from a proportionate undertaking remains the direct issue. -/
theorem the_reference_to_fear_in_isaiah_does_not_exclude_a_distinct_formal_opposition_to_magnanimity
    {V : Type}
    (declinesFittingWork fearfulOrigin againstMagnanimity relatedToFear : V → Prop)
    (disposition : V)
    (formalMatter : declinesFittingWork disposition)
    (fear : fearfulOrigin disposition)
    (directGround : ∀ v, declinesFittingWork v → againstMagnanimity v)
    (indirectGround : ∀ v, fearfulOrigin v → relatedToFear v) :
    againstMagnanimity disposition ∧ relatedToFear disposition := Aquinas.AJustPersonsFearAndTheTwoMeasuresOfFortitudeDisputed.a_direct_defect_in_a_virtues_matter_is_compatible_with_another_defect_in_its_causes declinesFittingWork fearfulOrigin againstMagnanimity relatedToFear disposition formalMatter fear directGround indirectGround

/-- II-II.133.2, arg. 4. The objection compares distance from magnanimity with the severe description of presumption in Sirach 37. The apparent contradiction requires identifying the relative severity of vice as such with every evaluation of the vice together with its causes. -/
theorem sirachs_severe_description_of_presumption_conflicts_with_a_comparison_of_species_only_if_the_two_measures_coincide
    {V : Type}
    (greaterBySpecies greaterOverall : V → V → Prop)
    (withdrawal presumption : V)
    (distance : greaterBySpecies withdrawal presumption)
    (restriction : ∀ a b, greaterBySpecies a b → greaterOverall a b)
    (readingOfSirach : ¬ greaterOverall withdrawal presumption) :
    False := readingOfSirach (restriction withdrawal presumption distance)

/-- II-II.133.2, s. c.. The contrary appeals to the opposed names. The answer fixes the common object, a fitting great work, so that willingness for it and withdrawal from it conflict. -/
theorem smallness_and_greatness_of_soul_yield_an_opposition_when_they_concern_the_same_due_undertaking
    {A : Type}
    (withdraws willing magnanimous : A → Prop)
    (response : A)
    (smallness : withdraws response)
    (opposition : ∀ a, withdraws a → ¬ willing a)
    (greatness : ∀ a, magnanimous a → willing a) :
    ¬ magnanimous response := Aquinas.FaintheartednessAndCapacity.withdrawal_from_a_deserved_great_act_opposes_magnanimity_by_object withdraws willing magnanimous response smallness opposition greatness

/-- II-II.133.2, ad 1. Aquinas grants the intellectual aspect of the cause and distinguishes ignorance from failure to attend to or exercise a capacity. Such a case undercuts a universal classification as want of intelligence. -/
theorem ignorance_from_reluctance_to_examine_one_capacity_can_occur_without_a_general_defect_of_intelligence
    {A : Type}
    (neglectsToConsider mistakenAboutCapacity lacksIntelligence : A → Prop)
    (response : A)
    (reluctance : neglectsToConsider response)
    (effect : ∀ a, neglectsToConsider a → mistakenAboutCapacity a)
    (qualifiedCase : ¬ lacksIntelligence response) :
    ¬ (∀ a, mistakenAboutCapacity a → lacksIntelligence a) := fun h => qualifiedCase (h response (effect response reluctance))

/-- II-II.133.2, ad 2. The short reply identifies the second objection as reasoning from the effect. Applying the previous distinction concerning rash action permits both the omitted work and its distinct direct opposition to magnanimity. -/
theorem the_slothful_effect_of_withdrawal_can_coexist_with_its_direct_opposition_by_object
    {A : Type}
    (declinesFittingWork leavesWorkUndone againstMagnanimity : A → Prop)
    (refusal : A)
    (recoil : declinesFittingWork refusal)
    (consequence : leavesWorkUndone refusal)
    (ground : ∀ a, declinesFittingWork a → againstMagnanimity a) :
    againstMagnanimity refusal ∧ leavesWorkUndone refusal := Aquinas.DaringAfterCounselAndTheDirectOppositionOfAViceDisputed.an_injurious_effect_can_coexist_with_a_distinct_formal_defect_in_daring_itself declinesFittingWork leavesWorkUndone againstMagnanimity refusal recoil consequence ground

/-- II-II.133.2, ad 3. Aquinas distinguishes fear of failure from the specific danger proper to fortitude and anger’s own movement from the injury that can occasion discouragement. The witness model separates the fears while allowing the two effects to have the same prior occasion. -/
theorem fear_of_failing_at_an_undertaking_need_not_be_fear_of_death_and_an_injury_can_precede_both_anger_and_discouragement
    {A : Type}
    (fearsFailure fearsDeath precedesAnger precedesDiscouragement : A → Prop)
    (response injury : A)
    (failure : fearsFailure response)
    (kind : ¬ fearsDeath response)
    (firstEffect : precedesAnger injury)
    (secondEffect : precedesDiscouragement injury) :
    ¬ (∀ a, fearsFailure a → fearsDeath a) ∧ (∃ a, precedesAnger a ∧ precedesDiscouragement a) := ⟨fun h => kind (h response failure),⟨injury,firstEffect,secondEffect⟩⟩

theorem a_comparison_by_withdrawal_from_good_can_reverse_a_comparison_by_the_pride_of_the_faults_origin : ∃ withdrawalKind presumptionKind withdrawalCause presumptionCause : Nat, presumptionKind < withdrawalKind ∧ withdrawalCause < presumptionCause := ⟨2,1,1,2,by decide⟩

end Aquinas.PropheticVocationAnUnusedCapacityAndTheDistinctionOfTwoKindsOfFearDisputed
