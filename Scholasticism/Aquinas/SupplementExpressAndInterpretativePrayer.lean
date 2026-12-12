import Scholasticism.Aquinas.SupplementKnowledgeAndIntercession

namespace Aquinas.Supplement

/-- ST Suppl. 72.3. The martyrs in Revelation 6:10–11 (objection 1). -/
theorem delay_until_the_company_is_complete_does_not_imply_final_refusal_of_the_martyrs_petition
    (petition fulfillment : Nat)
    (deferred : petition < fulfillment)
    : petition ≠ fulfillment ∧ petition ≤ fulfillment := ⟨Nat.ne_of_lt deferred, Nat.le_of_lt deferred⟩

/-- ST Suppl. 72.3. Moses and Samuel in Jeremiah 15:1 (objection 2). -/
theorem a_conditional_denial_concerning_moses_and_samuel_in_their_earthly_state_does_not_cover_every_glorified_petition
    (E : Type)
    (earthly glorified : E)
    (petitionGranted : E → Prop)
    (states : ¬ petitionGranted earthly ∧ petitionGranted glorified)
    : earthly ≠ glorified := fun h => states.1 (h ▸ states.2)

/-- ST Suppl. 72.3. Daniel and the prince of Persia (objection 3). -/
theorem opposed_national_claims_submitted_for_judgment_need_not_be_opposed_personal_petitions_of_the_angels
    (E : Type)
    (first second : E)
    (opposedClaims conflictingWills : E → E → Prop)
    (gregorianReading : opposedClaims first second ∧ ¬ conflictingWills first second)
    : ¬ (∀ x y, opposedClaims x y → conflictingWills x y) := fun h => gregorianReading.2 (h first second gregorianReading.1)

/-- ST Suppl. 72.3. The distinction already made between merit and petition (objection 4). -/
theorem the_end_of_meriting_for_oneself_excludes_successful_petition_only_if_every_grant_is_personally_merited
    (E : Type)
    (grant : E)
    (requestedObtained earnedPersonally : E → Prop)
    (liberality : requestedObtained grant ∧ ¬ earnedPersonally grant)
    : ¬ (∀ x, requestedObtained x → earnedPersonally x) := fun h => liberality.2 (h grant liberality.1)

/-- ST Suppl. 72.3. Why pray for a divinely willed outcome? (objection 5). -/
theorem a_predetermined_end_can_include_a_determined_means_without_that_means_becoming_superfluous
    (E : Type)
    (petition result : E)
    (ordained : E → Prop)
    (meansTo : E → E → Prop)
    (providence : ordained result ∧ ordained petition ∧ meansTo petition result)
    : ∃ m, ordained m ∧ meansTo m result := ⟨petition, providence.2⟩

/-- ST Suppl. 72.3. The celestial court and the Church’s suffrages (objection 6). -/
theorem a_petition_for_relief_does_not_itself_pay_off_the_uncompleted_satisfaction_regardless_of_the_worth_of_the_petitioner
    (E : Type)
    (saint : E)
    (petitions performsSatisfaction : E → Prop)
    (saintInGlory : petitions saint ∧ ¬ performsSatisfaction saint)
    : ¬ (∀ p, petitions p → performsSatisfaction p) := fun h => saintInGlory.2 (h saint saintInGlory.1)

/-- ST Suppl. 72.3. Jeremiah’s gift in 2 Maccabees 15 (contrary argument 1). -/
theorem the_narrative_of_jeremiah_and_judas_furnishes_a_case_of_heard_intercession_under_the_contrarys_reading
    (E : Type)
    (jeremiah : E)
    (intercedes prayerHeard : E → Prop)
    (maccabeanNarrative : intercedes jeremiah ∧ prayerHeard jeremiah)
    : ∃ s, intercedes s ∧ prayerHeard s := ⟨jeremiah, maccabeanNarrative⟩

/-- ST Suppl. 72.3. Jerome against Vigilantius (contrary argument 2). -/
theorem jeromes_a_fortiori_argument_preserves_the_ability_to_intercede_across_the_saints_transition_to_glory
    (E : Type)
    (before after : E)
    (canIntercede : E → Prop)
    (earthly : canIntercede before)
    (gloryRule : canIntercede before → canIntercede after)
    : canIntercede after := gloryRule earthly

/-- ST Suppl. 72.3. The testimony of ecclesial prayer (contrary argument 3). -/
theorem the_churchs_recurring_request_for_the_saints_help_exhibits_reliance_on_intercession
    (E : Type)
    (rite : E)
    (requestsSaints expectsIntercession : E → Prop)
    (custom : requestsSaints rite)
    (construal : ∀ r, requestsSaints r → expectsIntercession r)
    : expectsIntercession rite := construal rite custom

/-- ST Suppl. 72.3. Express prayer and prayer through standing merits (co.). -/
theorem an_express_petition_conformed_to_gods_unqualified_will_is_granted_while_merit_can_fail_to_benefit_an_undisposed_recipient
    (E : Type)
    (petition person : E)
    (requested unqualifiedDivineWill fulfilled disposed benefitsFromMerit : E → Prop)
    (expressRequest : requested petition)
    (conformity : ∀ p, requested p → unqualifiedDivineWill p)
    (efficacy : ∀ p, unqualifiedDivineWill p → fulfilled p)
    (recipientCondition : ∀ p, benefitsFromMerit p → disposed p)
    (defect : ¬ disposed person)
    : fulfilled petition ∧ ¬ benefitsFromMerit person := ⟨efficacy petition (conformity petition expressRequest), fun h => defect (recipientCondition person h)⟩

/-- ST Suppl. 72.3. Revelation’s martyrs and the gloss (reply 1). -/
theorem a_desire_for_fullness_can_coexist_with_consent_to_wait_until_its_appointed_occasion
    (E : Type)
    (martyr : E)
    (desiresFullness consentsToTiming demandsImmediate : E → Prop)
    (gloss : desiresFullness martyr ∧ consentsToTiming martyr)
    (compatibility : ∀ p, consentsToTiming p → ¬ demandsImmediate p)
    : desiresFullness martyr ∧ ¬ demandsImmediate martyr := ⟨gloss.1, compatibility martyr gloss.2⟩

/-- ST Suppl. 72.3. Jeremiah’s conditional addressed to that people (reply 2). -/
theorem a_scriptural_counterfactual_about_petitioners_in_life_has_a_narrower_domain_than_one_about_every_prayer_in_glory
    (E : Type)
    (earthlyCase glorifiedCase : E)
    (underJeremiahCondition : E → Prop)
    (domain : underJeremiahCondition earthlyCase ∧ ¬ underJeremiahCondition glorifiedCase)
    : earthlyCase ≠ glorifiedCase := fun h => domain.2 (h ▸ domain.1)

/-- ST Suppl. 72.3. Gregory’s reading of the angelic conflict (reply 3). -/
theorem two_angels_can_report_opposing_evidence_while_consenting_to_one_judgment_of_the_same_authority
    (E : Type)
    (angelOne angelTwo claimOne claimTwo verdict : E)
    (reports consents : E → E → Prop)
    (varied : reports angelOne claimOne ∧ reports angelTwo claimTwo)
    (common : consents angelOne verdict ∧ consents angelTwo verdict)
    : (reports angelOne claimOne ∧ reports angelTwo claimTwo) ∧ (∃ v, consents angelOne v ∧ consents angelTwo v) := ⟨varied, ⟨verdict, common⟩⟩

/-- ST Suppl. 72.3. Prior merit or the liberality of the person asked (reply 4). -/
theorem receiving_through_liberality_is_compatible_with_the_absence_of_a_new_personal_merit
    (E : Type)
    (benefit : E)
    (obtainedByPetition newlyMerited : E → Prop)
    (distinction : obtainedByPetition benefit ∧ ¬ newlyMerited benefit)
    : ¬ (∀ x, obtainedByPetition x → newlyMerited x) := fun h => distinction.2 (h benefit distinction.1)

/-- ST Suppl. 72.3. Providence includes the means of intercession (reply 5). -/
theorem ordaining_a_petition_as_a_means_and_ordaining_its_end_can_belong_to_one_plan
    (E : Type)
    (plan prayer goal : E)
    (includesMeans includesEnd : E → E → Prop)
    (advances : E → E → Prop)
    (ordination : includesMeans plan prayer ∧ includesEnd plan goal)
    (instrument : advances prayer goal)
    : ∃ m, includesMeans plan m ∧ advances m goal ∧ includesEnd plan goal := ⟨prayer, ordination.1, instrument, ordination.2⟩

/-- ST Suppl. 72.3. The limited comparison with purgatorial suffrages (reply 6). -/
theorem the_livings_substitutionary_satisfaction_and_the_saints_intercession_have_distinct_conditions_of_exercise
    (E : Type)
    (living saint : E)
    (canSatisfy petitions : E → Prop)
    (livingWork : canSatisfy living)
    (saintInGlory : petitions saint ∧ ¬ canSatisfy saint)
    : living ≠ saint ∧ petitions saint := ⟨fun h => saintInGlory.2 (h ▸ livingWork), saintInGlory.1⟩

end Aquinas.Supplement
