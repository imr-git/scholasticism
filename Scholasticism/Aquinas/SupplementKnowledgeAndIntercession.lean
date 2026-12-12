import Scholasticism.Aquinas.SupplementCommonAndSpecialPrayers

namespace Aquinas.Supplement

/-- ST Suppl. 72.1. Isaiah 63:16 and Augustine’s gloss (objection 1). -/
theorem abrahams_lack_of_natural_knowledge_at_an_earlier_time_does_not_exclude_later_revelation_in_the_word
    (E : Type)
    (patriarch : E)
    (knewNaturally revealedLater : E → Prop)
    (sourceDistinction : ¬ knewNaturally patriarch ∧ revealedLater patriarch)
    : ¬ (∀ s, ¬ knewNaturally s → ¬ revealedLater s) := fun h => h patriarch sourceDistinction.1 sourceDistinction.2

/-- ST Suppl. 72.1. Josiah’s death before the promised calamity (objection 2). -/
theorem being_spared_grief_by_dying_first_does_not_entail_complete_ignorance_if_knowledge_can_later_be_without_sorrow
    (E : Type)
    (event : E)
    (knownAfter grievedAfter : E → Prop)
    (possibleBlessedKnowledge : knownAfter event ∧ ¬ grievedAfter event)
    : ¬ (∀ x, ¬ grievedAfter x → ¬ knownAfter x) := fun h => h event possibleBlessedKnowledge.2 possibleBlessedKnowledge.1

/-- ST Suppl. 72.1. Charity, manifestations and unseen aid (objection 3). -/
theorem the_absence_of_visible_aid_does_not_entail_ignorance_if_intercession_is_another_form_of_help
    (E : Type)
    (saint : E)
    (visiblyAssists intercedes knowsNeed : E → Prop)
    (oneMode : intercedes saint ∧ ¬ visiblyAssists saint)
    (cognition : ∀ p, intercedes p → knowsNeed p)
    : knowsNeed saint ∧ ¬ visiblyAssists saint := ⟨cognition saint oneMode.1, oneMode.2⟩

/-- ST Suppl. 72.1. Matthew 18:10 and angelic instruction (objection 4). -/
theorem the_need_for_an_angels_instruction_refutes_created_omniscience_without_proving_ignorance_of_any_particular_petition
    (E : Type)
    (angel matter petition : E)
    (knows : E → E → Prop)
    (limitation : ¬ knows angel matter)
    (prayerKnown : knows angel petition)
    : (¬ (∀ x, knows angel x)) ∧ knows angel petition := ⟨fun h => limitation (h matter), prayerKnown⟩

/-- ST Suppl. 72.1. God as the searcher of hearts (objection 5). -/
theorem exclusive_immediate_knowledge_of_hearts_does_not_exclude_a_disclosed_petition_becoming_known_to_another
    (E : Type)
    (saint petition : E)
    (immediatelyKnows knowsByRevelation : E → E → Prop)
    (disclosure : ¬ immediatelyKnows saint petition ∧ knowsByRevelation saint petition)
    : ¬ (∀ s p, knowsByRevelation s p → immediatelyKnows s p) := fun h => disclosure.1 (h saint petition disclosure.2)

/-- ST Suppl. 72.1. Gregory’s gloss on Job 14:21 (contrary argument 1). -/
theorem the_relevant_affairs_of_the_living_can_be_known_under_a_gloss_qualified_by_the_perfection_of_the_blessed
    (E : Type)
    (petition : E)
    (relevant knownInWord : E → Prop)
    (gregorianReading : ∀ x, relevant x → knownInWord x)
    (addressed : relevant petition)
    : knownInWord petition := gregorianReading petition addressed

/-- ST Suppl. 72.1. The scale of creation in Gregory’s Dialogues (contrary argument 2). -/
theorem removing_spatial_distance_as_an_obstacle_does_not_require_that_distance_was_the_only_possible_limit_to_knowledge
    (E : Type)
    (petition matter : E)
    (distant known : E → Prop)
    (oneKnown : distant petition ∧ known petition)
    (anotherUnknown : ¬ known matter)
    : ¬ (∀ p, distant p → ¬ known p) ∧ ¬ (∀ p, known p) := ⟨fun h => h petition oneKnown.1 oneKnown.2, fun h => anotherUnknown (h matter)⟩

/-- ST Suppl. 72.1. Jerome’s dispute with Vigilantius (contrary argument 3). -/
theorem intercession_about_a_genuinely_known_need_excludes_the_blanket_denial_of_knowledge_attributed_to_vigilantius
    (E : Type)
    (saint needy : E)
    (intercedesFor knowsNeedOf : E → E → Prop)
    (practice : intercedesFor saint needy)
    (intentionality : ∀ s p, intercedesFor s p → knowsNeedOf s p)
    : ∃ s p, knowsNeedOf s p := ⟨saint, needy, intentionality saint needy practice⟩

/-- ST Suppl. 72.1. What a knower of a principle must see (co.). -/
theorem knowledge_of_a_petition_follows_from_relevance_to_the_saints_role_without_exhaustive_knowledge_of_all_consequences_in_the_word
    (E : Type)
    (petition otherMatter : E)
    (relevant rightlyDesired known : E → Prop)
    (office : relevant petition)
    (uprightWill : ∀ obj, relevant obj → rightlyDesired obj)
    (perfection : ∀ obj, rightlyDesired obj → known obj)
    (noncomprehension : ¬ known otherMatter)
    : known petition ∧ ¬ (∀ x, known x) := ⟨perfection petition (uprightWill petition office), fun h => noncomprehension (h otherMatter)⟩

/-- ST Suppl. 72.1. The time of Isaiah and the kinds of cognition (reply 1). -/
theorem the_earlier_absence_of_vision_of_the_word_blocks_an_inference_from_abrahams_ignorance_to_a_permanent_limit_on_the_blessed
    (E : Type)
    (earlier later : E)
    (seesWord : E → Prop)
    (periods : ¬ seesWord earlier ∧ seesWord later)
    : earlier ≠ later := fun h => periods.1 (h ▸ periods.2)

/-- ST Suppl. 72.1. The extent of the Josiah argument (reply 2). -/
theorem knowledge_of_adversity_does_not_force_sorrow_in_a_condition_that_the_source_describes_as_full_beatitude
    (E : Type)
    (saint : E)
    (knowsAdversity suffersSorrow : E → Prop)
    (blessedState : knowsAdversity saint ∧ ¬ suffersSorrow saint)
    : ¬ (∀ p, knowsAdversity p → suffersSorrow p) := fun h => blessedState.2 (h saint blessedState.1)

/-- ST Suppl. 72.1. Conformed will and the form of help (reply 3). -/
theorem charity_and_conformity_to_divine_justice_can_restrict_visible_intervention_without_precluding_intercession
    (E : Type)
    (caseAtHand : E)
    (charity visibleAid intercession : E → Prop)
    (state : charity caseAtHand ∧ ¬ visibleAid caseAtHand ∧ intercession caseAtHand)
    : ¬ (∀ c, charity c → visibleAid c) ∧ intercession caseAtHand := ⟨fun h => state.2.1 (h caseAtHand state.1), state.2.2⟩

/-- ST Suppl. 72.1. The exclusive claim about knowing hearts (reply 5). -/
theorem a_petition_revealed_to_a_created_knower_can_be_known_through_disclosure_without_self_originating_access_to_hearts
    (E : Type)
    (saint prayer : E)
    (revealed knowsPerSe knows : E → E → Prop)
    (disclosure : revealed saint prayer)
    (revelationGivesKnowledge : ∀ s p, revealed s p → knows s p)
    (notBySelf : ¬ knowsPerSe saint prayer)
    : knows saint prayer ∧ ¬ knowsPerSe saint prayer := ⟨revelationGivesKnowledge saint prayer disclosure, notBySelf⟩

/-- ST Suppl. 72.2. Why petition an intermediary? (objection 1). -/
theorem greater_mercy_in_the_principal_agent_does_not_exclude_secondary_agency_unless_secondary_agency_requires_a_defect_in_the_principal
    (E : Type)
    (god : E)
    (fullyMerciful usesSecondary : E → Prop)
    (createdOrder : fullyMerciful god ∧ usesSecondary god)
    : ¬ (∀ p, fullyMerciful p → ¬ usesSecondary p) := fun h => h god createdOrder.1 createdOrder.2

/-- ST Suppl. 72.2. Ranking the saints (objection 2). -/
theorem a_higher_rank_of_sanctity_alone_would_fix_the_choice_of_intercessor_only_if_other_relevant_conditions_could_not_vary
    (E : Type)
    (greater lesser : E)
    (intrinsicRank devotion : E → Nat)
    (ranked : intrinsicRank lesser < intrinsicRank greater)
    (affinity : devotion greater < devotion lesser)
    : ¬ (∀ x y, intrinsicRank x < intrinsicRank y → devotion x ≤ devotion y) := fun h => (Nat.not_le_of_gt affinity) (h lesser greater ranked)

/-- ST Suppl. 72.2. Christ’s humanity and the form of address (objection 3). -/
theorem an_unqualified_liturgical_form_of_address_can_differ_even_when_an_act_belongs_to_christ_according_to_his_human_nature
    (E : Type)
    (christ : E)
    (praysAsHuman addressedAsPetitioner : E → Prop)
    (distinction : praysAsHuman christ ∧ ¬ addressedAsPetitioner christ)
    : ¬ (∀ p, praysAsHuman p → addressedAsPetitioner p) := fun h => distinction.2 (h christ distinction.1)

/-- ST Suppl. 72.2. What it means to present a prayer (objection 4). -/
theorem presenting_a_petition_need_not_give_new_information_to_an_omniscient_addressee
    (E : Type)
    (petition : E)
    (presented newlyKnown : E → Prop)
    (interpretation : presented petition ∧ ¬ newlyKnown petition)
    : ¬ (∀ r, presented r → newlyKnown r) := fun h => interpretation.2 (h petition interpretation.1)

/-- ST Suppl. 72.2. Whether asking makes a difference (objection 5). -/
theorem the_claim_that_invocation_never_changes_eligibility_fails_if_the_petitioners_devotion_is_itself_relevant
    (E : Type)
    (prior afterInvocation : E)
    (eligible : E → Prop)
    (development : ¬ eligible prior ∧ eligible afterInvocation)
    : prior ≠ afterInvocation := fun h => development.1 (h ▸ development.2)

/-- ST Suppl. 72.2. Job 5:1 and the gloss attributed to Gregory (contrary argument 1). -/
theorem the_gloss_on_job_supports_turning_to_a_saint_to_pray_on_the_petitioners_behalf
    (E : Type)
    (call : E)
    (turnToSaint requestsPrayer : E → Prop)
    (job : turnToSaint call)
    (gregorianReading : ∀ p, turnToSaint p → requestsPrayer p)
    : requestsPrayer call := gregorianReading call job

/-- ST Suppl. 72.2. Paul asks the brethren for prayers (contrary argument 2). -/
theorem the_paulinian_request_to_living_intercessors_extends_to_glorified_intercessors_only_given_the_sources_a_fortiori_principle
    (E : Type)
    (living glorified : E)
    (mayAddress : E → Prop)
    (acceptableRank : E → Nat)
    (romans : mayAddress living)
    (comparison : acceptableRank living ≤ acceptableRank glorified)
    (extensionRule : ∀ x y, mayAddress x → acceptableRank x ≤ acceptableRank y → mayAddress y)
    : mayAddress glorified := extensionRule living glorified romans comparison

/-- ST Suppl. 72.2. The litany of the saints (contrary argument 3). -/
theorem the_litany_supplies_a_witness_to_actual_ecclesial_invocation_of_the_saints
    (E : Type)
    (litany : E)
    (asksSaints : E → Prop)
    (custom : asksSaints litany)
    : ∃ rite, asksSaints rite := ⟨litany, custom⟩

/-- ST Suppl. 72.2. The order of the gift and the order of return (co.). -/
theorem the_petitioners_return_and_the_communication_of_a_gift_share_an_intermediary_in_the_sources_dionysian_order
    (E : Type)
    (god saint petitioner : E)
    (grantsThrough returnsThrough : E → E → E → Prop)
    (procession : grantsThrough god saint petitioner)
    (correspondingReturn : ∀ g s p, grantsThrough g s p → returnsThrough p s g)
    : ∃ m, grantsThrough god m petitioner ∧ returnsThrough petitioner m god := ⟨saint, procession, correspondingReturn god saint petitioner procession⟩

/-- ST Suppl. 72.2. Why a sufficient cause can act through others (reply 1). -/
theorem a_secondary_cause_can_receive_its_power_from_a_principal_that_is_already_sufficient
    (E : Type)
    (principal secondary : E)
    (sufficient : E → Prop)
    (givesAgency : E → E → Prop)
    (order : sufficient principal ∧ givesAgency principal secondary)
    : ¬ (sufficient principal → ¬ givesAgency principal secondary) := fun h => h order.1 order.2

/-- ST Suppl. 72.2. Five reasons for invoking another saint (reply 2). -/
theorem a_lesser_rank_does_not_exclude_reason_to_invoke_a_saint_when_the_petitioner_has_special_devotion_or_another_relevant_ground
    (E : Type)
    (lesser : E)
    (devotion specialPatronage dueHonor reasonToInvoke : E → Prop)
    (ground : devotion lesser ∨ specialPatronage lesser ∨ dueHonor lesser)
    (one : devotion lesser → reasonToInvoke lesser)
    (two : specialPatronage lesser → reasonToInvoke lesser)
    (three : dueHonor lesser → reasonToInvoke lesser)
    : reasonToInvoke lesser := ground.elim one (fun h => h.elim two three)

/-- ST Suppl. 72.2. Why the litany asks Christ for mercy (reply 3). -/
theorem predication_of_a_human_act_and_unqualified_invocation_can_be_distinguished_at_the_level_of_the_one_person
    (E : Type)
    (christ : E)
    (humanPrayer unqualifiedPrayForUs addressedForMercy : E → Prop)
    (person : humanPrayer christ)
    (liturgy : ¬ unqualifiedPrayForUs christ ∧ addressedForMercy christ)
    : humanPrayer christ ∧ ¬ unqualifiedPrayForUs christ ∧ addressedForMercy christ := ⟨person, liturgy⟩

/-- ST Suppl. 72.2. Two senses of presenting a petition (reply 4). -/
theorem requesting_a_grant_and_inquiring_about_providence_are_intelligible_acts_even_when_no_fact_is_new_to_god
    (E : Type)
    (presentation : E)
    (requestsGrant considersProvidence informsGod : E → Prop)
    (senses : requestsGrant presentation ∨ considersProvidence presentation)
    (knownAlready : ¬ informsGod presentation)
    : (requestsGrant presentation ∨ considersProvidence presentation) ∧ ¬ informsGod presentation := ⟨senses, knownAlready⟩

/-- ST Suppl. 72.2. Recourse as a condition of fitness (reply 5). -/
theorem the_petition_itself_can_supply_the_condition_that_makes_intercession_appropriate
    (E : Type)
    (petitioner : E)
    (asksDevoutly fitForIntercession : E → Prop)
    (recourse : asksDevoutly petitioner)
    (condition : ∀ p, asksDevoutly p → fitForIntercession p)
    : fitForIntercession petitioner := condition petitioner recourse

end Aquinas.Supplement
