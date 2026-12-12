import Scholasticism.Aquinas.GiftsProportionAndProvisionDisputed

namespace Aquinas.ClaimsStewardshipAndDistributionDisputed

/-- II-II.32.7, arg. 1. The objection construes Luke 16 as speaking of a title acquired through injustice and takes the instruction as permission to give such goods. -/
theorem using_lukes_mammon_of_inequity_as_permission_to_give_stolen_goods_requires_a_particular_reading_of_the_phrase
    {G : Type}
    (unjustlyAcquired namedMammon mayGive : G → Prop)
    (wealth : G)
    (origin : unjustlyAcquired wealth)
    (interpretation : ∀ g, unjustlyAcquired g → namedMammon g)
    (lukeReading : ∀ g, namedMammon g → mayGive g) :
    ∃ g, unjustlyAcquired g ∧ mayGive g := ⟨wealth, origin, lukeReading wealth (interpretation wealth origin)⟩

/-- II-II.32.7, arg. 2. The objection moves among disreputable income, gambling and simony. The proof isolates the disputed move from the moral description of an activity to the title to the resulting payment. -/
theorem the_objection_treats_every_shameful_source_of_income_as_an_injustice_of_acquisition
    {G : Type}
    (shamefulSource unjustTitle mayGive : G → Prop)
    (payment : G)
    (activity : shamefulSource payment)
    (inference : ∀ g, shamefulSource g → unjustTitle g)
    (permittedCase : mayGive payment) :
    ∃ g, unjustTitle g ∧ mayGive g := ⟨payment, inference payment activity, permittedCase⟩

/-- II-II.32.7, arg. 3. The objection invokes Ambrose on a person dying of hunger and weighs two prospective failures. The proof isolates the existence of an emergency obligation to assist. -/
theorem ambroses_case_of_urgent_subsistence_questions_an_unrestricted_priority_of_retention
    {P : Type}
    (inExtremeNeed lacksOtherHelp aidOwed : P → Prop)
    (person : P)
    (emergency : inExtremeNeed person)
    (noRelief : lacksOtherHelp person)
    (ambrose : ∀ p, inExtremeNeed p → lacksOtherHelp p → aidOwed p) :
    aidOwed person := ambrose person emergency noRelief

/-- II-II.32.7, s. c.. Augustine rejects giving away what is taken from the poor. The article’s result on restitution identifies the prior claim in that case. -/
theorem a_gift_from_goods_due_back_to_the_injured_person_cannot_be_justified_as_the_givers_own_alms
    {G : Type}
    (owed disposable ownAlms : G → Prop)
    (goods : G)
    (claim : owed goods)
    (title : ∀ g, owed g → ¬ disposable g)
    (ordinaryGift : ∀ g, ownAlms g → disposable g) :
    ¬ ownAlms goods := Aquinas.CharityAndAlms.a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms owed disposable ownAlms goods claim title ordinaryGift

/-- II-II.32.7, ad 1. Aquinas supplies several interpretations of Luke. The proof isolates the account on which unequal distribution can explain the epithet independently of the present possessor’s title. -/
theorem augustines_reading_of_mammon_permits_the_name_to_apply_to_wealth_without_a_defect_in_the_current_title
    {G : Type}
    (unequallyDistributed namedMammon unjustTitle : G → Prop)
    (goods : G)
    (inequality : unequallyDistributed goods)
    (interpretation : ∀ g, unequallyDistributed g → namedMammon g)
    (justTitle : ¬ unjustTitle goods) :
    ¬ (∀ g, namedMammon g → unjustTitle g) := fun h => justTitle (h goods (interpretation goods inequality))

/-- II-II.32.7, ad 2. One part of the reply concerns a receipt obtained by fraud or from one unable to alienate the property. The proof traces the first case to restitution. The text also distinguishes simony, other disreputable income, and the reach of positive law. -/
theorem a_gaming_receipt_subject_to_restitution_cannot_be_disposed_of_as_the_winners_own_alms
    {G : Type}
    (fraudulent owed disposable ownAlms : G → Prop)
    (stake : G)
    (fraud : fraudulent stake)
    (restitution : ∀ g, fraudulent g → owed g)
    (title : ∀ g, owed g → ¬ disposable g)
    (ordinaryGift : ∀ g, ownAlms g → disposable g) :
    ¬ ownAlms stake := Aquinas.CharityAndAlms.a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms owed disposable ownAlms stake (restitution stake fraud) title ordinaryGift

/-- II-II.32.7, ad 3. Aquinas invokes the common use of goods in extreme need and adds the condition that the owner’s wishes be sought when this can be done safely. -/
theorem where_consent_can_be_sought_without_exposing_the_person_in_need_to_danger_the_reply_requires_consulting_the_owner
    {S : Type}
    (subsistenceEmergency consentReachableWithoutDanger shouldConsultOwner : S → Prop)
    (caseAtHand : S)
    (emergency : subsistenceEmergency caseAtHand)
    (available : consentReachableWithoutDanger caseAtHand)
    (order : ∀ s, subsistenceEmergency s → consentReachableWithoutDanger s → shouldConsultOwner s) :
    shouldConsultOwner caseAtHand := order caseAtHand emergency available

/-- II-II.32.8, arg. 1. The objection takes sharing goods as a mark of piety and argues that religious profession should not leave a person worse off in that respect. -/
theorem the_objection_from_religious_vocation_assumes_that_piety_requires_personal_disposal_of_monastic_property
    {P : Type}
    (professed canPracticePiety mayDispose : P → Prop)
    (religious : P)
    (profession : professed religious)
    (vocation : ∀ p, professed p → canPracticePiety p)
    (proposedMeans : ∀ p, canPracticePiety p → mayDispose p) :
    mayDispose religious := proposedMeans religious (vocation religious profession)

/-- II-II.32.8, arg. 2. The objection invokes the example of Lucy’s gifts without her betrothed’s knowledge. The reply will dispute the classification of her status. -/
theorem lucys_gift_challenges_a_blanket_prohibition_only_if_her_relation_falls_under_its_condition
    {P : Type}
    (withinClaimedRestriction givesWithoutPartnersConsent : P → Prop)
    (lucy : P)
    (classification : withinClaimedRestriction lucy)
    (reportedGift : givesWithoutPartnersConsent lucy) :
    ¬ (∀ p, withinClaimedRestriction p → ¬ givesWithoutPartnersConsent p) := fun h => h lucy classification reportedGift

/-- II-II.32.8, arg. 3. The objection reasons from anticipated inheritance and personal use to giving for spiritual benefit. The proof makes the required transfer of permission explicit. -/
theorem a_childs_permission_to_use_a_good_for_bodily_support_does_not_itself_supply_permission_to_give_it
    {G : Type}
    (mayUse mayGive : G → Prop)
    (familyGoods : G)
    (use : mayUse familyGoods)
    (proposedTransfer : ∀ g, mayUse g → mayGive g) :
    mayGive familyGoods := proposedTransfer familyGoods use

/-- II-II.32.8, arg. 4. The objection appeals to Titus 2 and treats giving on the householder’s behalf as an authorized benefit. The proof separates the scope of authorization from benefit itself. -/
theorem the_servants_permission_to_act_for_the_householders_advantage_gives_the_objections_conclusion_if_the_act_counts_as_entrusted
    {A : Type}
    (benefitsHouseholder withinCommission permitted : A → Prop)
    (gift : A)
    (advantage : benefitsHouseholder gift)
    (interpretation : ∀ a, benefitsHouseholder a → withinCommission a)
    (authorization : ∀ a, withinCommission a → permitted a) :
    permitted gift := authorization gift (interpretation gift advantage)

/-- II-II.32.8, s. c.. The opposing argument restricts the case to a dependent attempting to give goods that belong to another without a title to dispose of them. -/
theorem augustines_restriction_to_ones_own_goods_applies_when_an_uncommissioned_disposition_would_be_of_anothers_property
    {G : Type}
    (belongsToAnother uncommissioned mayGiveAsOwn : G → Prop)
    (goods : G)
    (otherOwner : belongsToAnother goods)
    (lackOfTitle : uncommissioned goods)
    (augustine : ∀ g, belongsToAnother g → uncommissioned g → ¬ mayGiveAsOwn g) :
    ¬ mayGiveAsOwn goods := augustine goods otherOwner lackOfTitle

/-- II-II.32.8, ad 1. The reply distinguishes delegated administration, express permission and reasonably presumed permission. The proof isolates the delegated case. -/
theorem an_abbots_commission_permits_a_monastic_steward_to_distribute_goods_within_the_scope_of_the_commission
    {P G : Type}
    (commissionedFor mayDistribute : P → G → Prop)
    (steward : P)
    (goods : G)
    (commission : commissionedFor steward goods)
    (administration : ∀ p g, commissionedFor p g → mayDistribute p g) :
    ∃ g, commissionedFor steward g ∧ mayDistribute steward g := ⟨goods, commission, administration steward goods commission⟩

/-- II-II.32.8, ad 2. Aquinas distinguishes a dowry supporting marriage from a wife’s separate goods under the legal arrangements he presupposes. The proof applies his general distinction of powers over goods. -/
theorem property_reserved_to_household_maintenance_and_disposable_personal_goods_can_have_different_conditions
    {G : Type}
    (entrusted freelyDisposable mayGive : G → Prop)
    (household personal : G)
    (maintenance : entrusted household)
    (title : freelyDisposable personal)
    (disposal : ∀ g, freelyDisposable g → mayGive g)
    (boundary : ∀ g, entrusted g → ¬ freelyDisposable g) :
    household ≠ personal ∧ mayGive personal := Aquinas.CharityAndAlms.authority_over_some_goods_need_not_extend_to_every_good entrusted freelyDisposable mayGive household personal maintenance title disposal boundary

/-- II-II.32.8, ad 3. The reply considers minor gifts which the child may reasonably presume acceptable and property affirmatively entrusted for administration. -/
theorem a_small_gift_with_reasonably_presumed_assent_can_be_distinguished_from_the_general_administration_of_a_household
    {G : Type}
    (small presumedAssent permission : G → Prop)
    (gift : G)
    (magnitude : small gift)
    (consent : presumedAssent gift)
    (limitedCase : ∀ g, small g → presumedAssent g → permission g) :
    permission gift := limitedCase gift magnitude consent

/-- II-II.32.8, ad 4. The final reply refers to the preceding comparison. The permission for a subordinate depends on the goods and the authority entrusted. -/
theorem the_collective_reply_extends_the_condition_of_commission_or_permission_to_a_household_servant
    {G : Type}
    (commissioned permitted otherGoods : G → Prop)
    (one other : G)
    (authority : commissioned one)
    (scope : ∀ g, commissioned g → permitted g)
    (separate : otherGoods other ∧ ¬ permitted other) :
    permitted one ∧ ¬ (∀ g, otherGoods g → permitted g) := ⟨scope one authority, fun h => separate.2 (h other separate.1)⟩

/-- II-II.32.9, arg. 1. The objection applies a reading of Sirach 12 to the case of a relative who is a sinner and tests the unqualified priority of kin. -/
theorem the_objection_from_a_relative_who_does_wrong_takes_sirach_as_an_exclusion_of_the_person_under_every_description
    {P : Type}
    (relative contraryToGood owedPriority : P → Prop)
    (kin : P)
    (family : relative kin)
    (fault : contraryToGood kin)
    (reading : ∀ p, contraryToGood p → ¬ owedPriority p) :
    ¬ (∀ p, relative p → owedPriority p) := fun h => reading kin fault (h kin family)

/-- II-II.32.9, arg. 2. The objection joins Matthew 6 on reward to Augustine’s interpretation of Luke 16 and transfers the merit of the recipient to the ordering of the gift. -/
theorem the_argument_for_a_saintly_recipient_treats_the_recipients_intercession_as_the_single_measure
    {P : Type}
    (greaterIntercession higherPriority : P → P → Prop)
    (saint relative : P)
    (reading : greaterIntercession saint relative)
    (soleMeasure : ∀ x y, greaterIntercession x y → higherPriority x y) :
    higherPriority saint relative := soleMeasure saint relative reading

/-- II-II.32.9, arg. 3. The objection treats giving to oneself as the limiting case of the priority of proximity and invokes the ordinary interpersonal meaning of alms. -/
theorem including_the_giver_as_a_possible_recipient_of_their_own_alms_would_make_self_nearness_a_counterexample
    {P : Type}
    (nearestToSelf canGiveSelfAlms : P → Prop)
    (giver : P)
    (proximity : nearestToSelf giver)
    (ordinarySense : ¬ canGiveSelfAlms giver) :
    ¬ (∀ p, nearestToSelf p → canGiveSelfAlms p) := fun h => ordinarySense (h giver proximity)

/-- II-II.32.9, s. c.. The opposing authority appeals to First Timothy 5 on neglecting one’s household. -/
theorem first_timothys_obligation_toward_members_of_ones_household_gives_an_instance_of_a_special_duty
    {P : Type}
    (dependent owedSpecialCare : P → Prop)
    (relative : P)
    (household : dependent relative)
    (paul : ∀ p, dependent p → owedSpecialCare p) :
    ∃ p, dependent p ∧ owedSpecialCare p := ⟨relative, household, paul relative household⟩

/-- II-II.32.9, ad 1. Aquinas repeats the interpretation of Sirach given in the preceding question. The distinction between two objects of assistance applies directly. -/
theorem helping_a_relative_sustain_life_is_distinct_from_furthering_a_fault
    {A : Type}
    (supportsNature fostersFault fittingHelp : A → Prop)
    (food inducement : A)
    (relief : supportsNature food)
    (encouragement : fostersFault inducement)
    (duty : ∀ a, supportsNature a → fittingHelp a)
    (wrong : ∀ a, fostersFault a → ¬ fittingHelp a) :
    fittingHelp food ∧ ¬ fittingHelp inducement := Aquinas.BeneficenceAndItsCircumstancesDisputed.preserving_a_persons_nature_and_fostering_a_fault_present_different_objects_for_assistance supportsNature fostersFault fittingHelp food inducement relief encouragement duty wrong

/-- II-II.32.9, ad 2. The reply attributes one result to the donor’s ordered charity and another to the recipient’s intercession. Augustine’s statement concerns the latter ground. -/
theorem the_merit_of_charitable_order_and_the_benefit_of_a_recipients_prayer_are_distinct_grounds
    {P G : Type}
    (observesOrder : G → Prop)
    (receivedBy praysForDonor : G → P → Prop)
    (recipient : P)
    (gift : G)
    (donor : observesOrder gift)
    (receipt : receivedBy gift recipient)
    (intercession : ∀ g p, receivedBy g p → praysForDonor g p) :
    observesOrder gift ∧ praysForDonor gift recipient := ⟨donor, intercession gift recipient receipt⟩

/-- II-II.32.9, ad 3. Aquinas distinguishes alms given from one’s own goods to oneself from the case of administering another person’s goods under a rule to serve all eligible recipients. -/
theorem a_needy_administrator_can_be_a_recipient_of_anothers_distribution_on_the_same_terms_as_others
    {P : Type}
    (eligible authorizedToReceive administrator : P → Prop)
    (steward : P)
    (office : administrator steward)
    (need : eligible steward)
    (policy : ∀ p, eligible p → authorizedToReceive p) :
    administrator steward ∧ authorizedToReceive steward := ⟨office, policy steward need⟩

/-- II-II.32.10, arg. 1. The objector reads Ambrose against enriching relatives and transfers this test to gifts described as abundant. -/
theorem the_objection_from_ambrose_construes_abundance_as_a_gift_that_exceeds_what_the_recipient_needs
    {G : Type}
    (abundant enrichesBeyondNeed advisable : G → Prop)
    (gift : G)
    (amount : abundant gift)
    (reading : ∀ g, abundant g → enrichesBeyondNeed g)
    (ambrose : ∀ g, enrichesBeyondNeed g → ¬ advisable g) :
    ¬ advisable gift := ambrose gift (reading gift amount)

/-- II-II.32.10, arg. 2. The objection identifies giving abundantly with exhausting resources at once and invokes the contrast with dispensing them. -/
theorem ambroses_caution_against_pouring_out_resources_applies_to_abundance_only_under_the_objections_classification
    {G : Type}
    (abundant indiscriminateExhaustion prudent : G → Prop)
    (gift : G)
    (size : abundant gift)
    (identification : ∀ g, abundant g → indiscriminateExhaustion g)
    (stewardship : ∀ g, indiscriminateExhaustion g → ¬ prudent g) :
    ¬ prudent gift := stewardship gift (identification gift size)

/-- II-II.32.10, arg. 3. The objection reads Second Corinthians 8 as opposing the receiver’s ease bought at the cost of the giver’s distress and then applies that condition to abundance. -/
theorem the_objection_from_second_corinthians_assumes_an_abundant_gift_would_put_the_giver_in_distress_for_anothers_ease
    {G : Type}
    (abundant givesEaseAtDonorsExpense advisable : G → Prop)
    (gift : G)
    (size : abundant gift)
    (risk : ∀ g, abundant g → givesEaseAtDonorsExpense g)
    (paul : ∀ g, givesEaseAtDonorsExpense g → ¬ advisable g) :
    ¬ advisable gift := paul gift (risk gift size)

/-- II-II.32.10, s. c.. Tobit 4 names the condition of the person to whom the counsel applies. -/
theorem tobits_counsel_to_give_abundantly_is_conditioned_on_having_abundant_resources
    {P : Type}
    (hasMuch shouldGiveAbundantly : P → Prop)
    (donor : P)
    (resources : hasMuch donor)
    (tobit : ∀ p, hasMuch p → shouldGiveAbundantly p) :
    shouldGiveAbundantly donor := tobit donor resources

/-- II-II.32.10, ad 1. The reply restricts the objection to excess beyond the recipient’s need. Applying the distribution theorem from the body gives two equal-cost allocations whose effects on the households differ. -/
theorem with_two_needy_households_one_can_preserve_total_giving_and_end_the_superfluity_of_a_single_allocation
    (needA needB : Nat) (secondNeed : 0 < needB) :
    ∃ (shared concentrated : Aquinas.CharityAndAlms.Distribution),
      Aquinas.CharityAndAlms.Total shared = Aquinas.CharityAndAlms.Total concentrated ∧
      Aquinas.CharityAndAlms.MeetsBoth needA needB shared ∧
      ¬ Aquinas.CharityAndAlms.MeetsBoth needA needB concentrated :=
  ⟨⟨needA, needB⟩, ⟨needA + needB, 0⟩,
    Aquinas.CharityAndAlms.sharing_after_sufficiency_can_relieve_a_second_need needA needB secondNeed⟩

/-- II-II.32.10, ad 2. The reply cites Elisha on changing the condition of life and interprets Ambrose’s ordinary principle with this exception. -/
theorem a_change_of_station_can_make_a_comprehensive_gift_different_from_exhausting_resources_under_continuing_obligations
    {P : Type}
    (changesStation hasContinuingPriorObligations givesAll : P → Prop)
    (elisha : P)
    (departure : changesStation elisha)
    (provision : givesAll elisha)
    (released : ∀ p, changesStation p → ¬ hasContinuingPriorObligations p) :
    ∃ p, givesAll p ∧ ¬ hasContinuingPriorObligations p := ⟨elisha, provision, released elisha departure⟩

/-- II-II.32.10, ad 3. Aquinas distinguishes a recipient’s actual needs, including age and frailty, from a giver’s vulnerability to poverty. The two clauses in Second Corinthians 8 address the two sides. -/
theorem moderation_on_the_recipient_side_and_subsistence_on_the_donor_side_are_two_conditions_of_pauls_comparison
    {G : Type}
    (meetsAssessedNeed leavesSubsistence recipientFitting donorFitting : G → Prop)
    (gift : G)
    (need : meetsAssessedNeed gift)
    (resources : leavesSubsistence gift)
    (oneSide : ∀ g, meetsAssessedNeed g → recipientFitting g)
    (otherSide : ∀ g, leavesSubsistence g → donorFitting g) :
    recipientFitting gift ∧ donorFitting gift := ⟨oneSide gift need, otherSide gift resources⟩

end Aquinas.ClaimsStewardshipAndDistributionDisputed
