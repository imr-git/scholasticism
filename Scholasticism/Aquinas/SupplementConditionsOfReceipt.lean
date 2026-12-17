import Scholasticism.Aquinas.SupplementCommonAndParticularGoods

namespace Aquinas.Supplement

/-- ST Suppl. 27.1. A capacity and its present allocation (objection 1). -/
theorem the_possible_use_of_merits_to_obtain_grace_does_not_alone_determine_the_intention_of_the_present_distribution
    (E : Type)
    (work : E)
    (canMeritGrace assignedForGrace : E → Prop)
    (capacity : canMeritGrace work)
    (specifiedEnd : ¬ assignedForGrace work)
    : ¬ (∀ x, canMeritGrace x → assignedForGrace x) := fun h => specifiedEnd (h work capacity)

/-- ST Suppl. 27.1. Greater need and a greater claim on mercy (objection 2). -/
theorem greater_need_transfers_to_greater_receipt_only_under_a_monotonicity_rule_for_this_particular_grant
    (E : Type)
    (reconciled unreconciled : E)
    (need : E → Nat)
    (mayReceive : E → Prop)
    (moreNeed : need reconciled < need unreconciled)
    (recipient : mayReceive reconciled)
    (proposedRule : ∀ x y, need x < need y → mayReceive x → mayReceive y)
    : mayReceive unreconciled := proposedRule reconciled unreconciled moreNeed recipient

/-- ST Suppl. 27.1. The analogy of a dead member (contrary argument 1). -/
theorem a_mortal_fault_that_breaks_living_union_precludes_the_specific_effect_requiring_such_union
    (E : Type)
    (person : E)
    (mortal livingUnion receivesGrant : E → Prop)
    (state : mortal person)
    (deadMember : ∀ x, mortal x → ¬ livingUnion x)
    (connection : ∀ x, receivesGrant x → livingUnion x)
    : ¬ receivesGrant person := unremitted_mortal_guilt_precludes_the_specified_remission_of_penalty E person mortal livingUnion receivesGrant state deadMember connection

/-- ST Suppl. 27.1. The measure of receptivity (reply 2). -/
theorem ordering_by_need_can_reverse_the_ordering_by_capacity_to_receive
    (E : Type)
    (reconciled unreconciled : E)
    (need capacity : E → Nat)
    (greaterNeed : need reconciled < need unreconciled)
    (lessCapacity : capacity unreconciled < capacity reconciled)
    : ¬ (∀ x y, need x < need y → capacity x ≤ capacity y) := fun h => Nat.not_le_of_gt lessCapacity (h reconciled unreconciled greaterNeed)

/-- ST Suppl. 27.2. The surplus of the religious life (objection 1). -/
theorem those_who_supply_others_would_be_ineligible_only_if_giving_and_needing_were_incompatible_across_every_time_and_respect
    (E : Type)
    (religious : E)
    (suppliesOthers mayNeedSupplement : E → Prop)
    (contribution : suppliesOthers religious)
    (exclusivity : ∀ x, suppliesOthers x → ¬ mayNeedSupplement x)
    : ¬ mayNeedSupplement religious := exclusivity religious contribution

/-- ST Suppl. 27.2. The risk of neglecting the rule (objection 2). -/
theorem a_risk_to_regular_observance_would_exclude_the_benefit_only_if_eligibility_itself_entailed_dissolution
    (E : Type)
    (religious : E)
    (eligible necessarilyDisruptsRule : E → Prop)
    (obligation : ¬ necessarilyDisruptsRule religious)
    (proposedLink : ∀ x, eligible x → necessarilyDisruptsRule x)
    : ¬ eligible religious := fun h => obligation (proposedLink religious h)

/-- ST Suppl. 27.2. A good state as such (contrary argument 1). -/
theorem a_good_state_cannot_itself_be_the_ground_of_an_alleged_loss_under_the_contrarys_rule
    (E : Type)
    (religiousLife : E)
    (good causesLossAsSuch : E → Prop)
    (vocation : good religiousLife)
    (criterion : ∀ x, good x → ¬ causesLossAsSuch x)
    : ¬ causesLossAsSuch religiousLife := criterion religiousLife vocation

/-- ST Suppl. 27.2. Bearing one another’s burdens (reply 1). -/
theorem a_surplus_at_one_time_is_consistent_with_a_debt_at_a_later_time
    (earlier laterTime : Nat)
    (surplus debt : Nat → Prop)
    (first : surplus earlier)
    (second : debt laterTime)
    (temporalOrder : earlier < laterTime)
    : ∃ t u, t ≠ u ∧ surplus t ∧ debt u := ⟨earlier, laterTime, Nat.ne_of_lt temporalOrder, first, second⟩

/-- ST Suppl. 27.2. Regular observance and a penalty in chapter (reply 2). -/
theorem a_penitential_grant_need_not_release_a_distinct_disciplinary_penalty_imposed_in_chapter
    (E : Type)
    (chapterPenalty penitentialPenalty : E)
    (dischargedByGrant : E → Prop)
    (properEffect : dischargedByGrant penitentialPenalty)
    (externalDiscipline : ¬ dischargedByGrant chapterPenalty)
    : chapterPenalty ≠ penitentialPenalty := fun h => externalDiscipline (h ▸ properEffect)

/-- ST Suppl. 27.3. An unable person’s willingness (objection 1). -/
theorem willing_an_act_one_cannot_perform_yields_the_conditioned_grant_only_if_will_counts_as_performance_for_this_reward
    (E F : Type)
    (poor : E)
    (alms : F)
    (wills performs : E → F → Prop)
    (receives : E → Prop)
    (desire : wills poor alms)
    (substitution : ∀ x y, wills x y → performs x y)
    (terms : ∀ x, performs x alms → receives x)
    : receives poor := terms poor (substitution poor alms desire)

/-- ST Suppl. 27.3. Directing a work to another person (objection 2). -/
theorem the_transferability_of_ones_own_work_entails_transferability_of_a_grant_only_if_the_recipient_controls_both_intentions
    (E : Type)
    (donor neighbor : E)
    (canApplyOwnWork canRedirectGrant : E → E → Prop)
    (satisfaction : canApplyOwnWork donor neighbor)
    (supposedParallel : ∀ x y, canApplyOwnWork x y → canRedirectGrant x y)
    : canRedirectGrant donor neighbor := supposedParallel donor neighbor satisfaction

/-- ST Suppl. 27.3. The absence of the stipulated condition (contrary argument 1). -/
theorem failure_of_the_specified_act_blocks_a_grant_conditioned_on_that_very_act
    (E F : Type)
    (recipient : E)
    (requiredWork : F)
    (performs : E → F → Prop)
    (receives : E → Prop)
    (terms : ∀ x, receives x → performs x requiredWork)
    (absent : ¬ performs recipient requiredWork)
    : ¬ receives recipient := nonperformance_defeats_a_conditioned_grant E F recipient requiredWork performs receives terms absent

/-- ST Suppl. 27.3. Essential reward and a conditioned benefit (reply 1). -/
theorem willingness_can_count_for_essential_reward_without_meeting_a_separate_performance_condition
    (E : Type)
    (person : E)
    (willing earnsEssential actuallyPerforms receivesSpecific : E → Prop)
    (goodWill : willing person)
    (essential : ∀ x, willing x → earnsEssential x)
    (unable : ¬ actuallyPerforms person)
    (specific : ∀ x, receivesSpecific x → actuallyPerforms x)
    : earnsEssential person ∧ ¬ receivesSpecific person := ⟨essential person goodWill, fun h => unable (specific person h)⟩

/-- ST Suppl. 27.3. The intention that identifies the beneficiary (reply 2). -/
theorem an_explicit_beneficiary_clause_can_extend_the_distribution_to_the_named_other_person
    (E : Type)
    (worker neighbor : E)
    (performsFor : E → E → Prop)
    (coveredByTerms receives : E → Prop)
    (workForOther : performsFor worker neighbor)
    (expressed : ∀ x y, performsFor x y → coveredByTerms y)
    (distribution : ∀ y, coveredByTerms y → receives y)
    : receives neighbor := distribution neighbor (expressed worker neighbor workForOther)

/-- ST Suppl. 27.4. Self-jurisdiction and personal receipt (objection 1). -/
theorem a_ban_on_self_jurisdiction_would_exclude_receipt_only_if_receiving_a_general_grant_were_a_judgment_on_oneself
    (E : Type)
    (prelate : E)
    (exercisesSelfJurisdiction receivesGeneralGrant : E → Prop)
    (selfLimit : ¬ exercisesSelfJurisdiction prelate)
    (identification : ∀ x, receivesGeneralGrant x → exercisesSelfJurisdiction x)
    : ¬ receivesGeneralGrant prelate := fun h => selfLimit (identification prelate h)

/-- ST Suppl. 27.4. The feared consequence of personal impunity (objection 2). -/
theorem the_personal_impunity_objection_requires_an_undirected_power_to_make_ones_own_benefit_the_sole_reason_for_a_grant
    (E : Type)
    (prelate : E)
    (eligibleUnderGeneralGrant canGrantForSelfAlone : E → Prop)
    (participation : eligibleUnderGeneralGrant prelate)
    (disputedTransfer : ∀ x, eligibleUnderGeneralGrant x → canGrantForSelfAlone x)
    : canGrantForSelfAlone prelate := disputedTransfer prelate participation

/-- ST Suppl. 27.4. A comparison with excommunication (objection 3). -/
theorem the_inability_to_excommunicate_oneself_reaches_indulgences_only_if_distribution_is_a_sentence
    (E : Type)
    (prelate : E)
    (canPassSelfSentence canReceiveOwnGeneralGrant : E → Prop)
    (externalLimit : ¬ canPassSelfSentence prelate)
    (proposedEquivalence : ∀ x, canReceiveOwnGeneralGrant x → canPassSelfSentence x)
    : ¬ canReceiveOwnGeneralGrant prelate := fun h => externalLimit (proposedEquivalence prelate h)

/-- ST Suppl. 27.4. A distributor’s standing in a common grant (contrary argument 1). -/
theorem exclusion_only_by_reason_of_being_the_distributor_would_deny_one_otherwise_qualifying_participant
    (E : Type)
    (prelate other : E)
    (qualifies receives : E → Prop)
    (equalTerms : qualifies prelate ∧ qualifies other)
    (otherBenefits : receives other)
    (assumedExclusion : ¬ receives prelate)
    : (qualifies other ∧ receives other) ∧ ¬ (∀ x, qualifies x → receives x) := ⟨⟨equalTerms.2, otherBenefits⟩, fun universal => assumedExclusion (universal prelate equalTerms.1)⟩

/-- ST Suppl. 27.4. Using what one distributes to others (reply 1). -/
theorem benefiting_from_a_general_allocation_does_not_require_a_personally_directed_exercise_of_jurisdiction
    (E : Type)
    (prelate : E)
    (included meetsConditions receives solePersonalInducement : E → Prop)
    (general : included prelate)
    (work : meetsConditions prelate)
    (terms : ∀ x, included x → meetsConditions x → receives x)
    (publicCause : ¬ solePersonalInducement prelate)
    : receives prelate ∧ ¬ solePersonalInducement prelate := a_prelate_can_share_a_general_grant_without_being_its_sole_inducement E prelate included meetsConditions receives solePersonalInducement general work terms publicCause

/-- ST Suppl. 27.4. A sentence and a distribution (reply 3). -/
theorem a_general_distribution_can_include_its_agent_without_making_that_agent_judge_and_accused_in_one_case
    (E : Type)
    (prelate : E)
    (underGeneralDistribution canJudgeOwnCase : E → Prop)
    (participation : underGeneralDistribution prelate)
    (distinctJudicialRoles : ¬ canJudgeOwnCase prelate)
    : ¬ (∀ x, underGeneralDistribution x → canJudgeOwnCase x) := fun h => distinctJudicialRoles (h prelate participation)

end Aquinas.Supplement
