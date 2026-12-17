import Scholasticism.Aquinas.SupplementMeritAndCommunion

namespace Aquinas.Supplement

/-- ST Suppl. 71.3. The speaker in John 9:31 (objection 1). -/
theorem if_no_petition_from_a_sinner_is_heard_and_every_effective_petition_is_heard_none_can_be_effective
    (E : Type)
    (petition : E)
    (heard effective : E → Prop)
    (johnReadWithoutDistinction : ¬ heard petition)
    (necessary : ∀ p, effective p → heard p)
    : ¬ effective petition := fun h => johnReadWithoutDistinction (necessary petition h)

/-- ST Suppl. 71.3. Gregory’s displeasing envoy (objection 2). -/
theorem a_messenger_who_displeases_principally_in_his_own_person_may_still_act_in_the_name_of_another
    (E : Type)
    (envoy : E)
    (personallyAccepted representsAnother : E → Prop)
    (distinction : ¬ personallyAccepted envoy ∧ representsAnother envoy)
    : ¬ (∀ s, representsAnother s → personallyAccepted s) := fun h => distinction.1 (h envoy distinction.2)

/-- ST Suppl. 71.3. The alleged priority of the agent’s advantage (objection 3). -/
theorem ineligibility_for_a_personal_gain_does_not_rule_out_every_benefit_to_another_beneficiary
    (E : Type)
    (executor recipient : E)
    (eligible : E → Prop)
    (indisposed : ¬ eligible executor)
    (another : eligible recipient)
    : executor ≠ recipient := fun h => indisposed (h ▸ another)

/-- ST Suppl. 71.3. A work called dead in one respect (objection 4). -/
theorem the_need_for_charity_to_inform_a_meritorious_act_implies_no_merit_in_the_sinners_own_right
    (E : Type)
    (act : E)
    (meritsPersonally informedPersonally : E → Prop)
    (rule : ∀ w, meritsPersonally w → informedPersonally w)
    (deadWork : ¬ informedPersonally act)
    : ¬ meritsPersonally act := fun h => deadWork (rule act h)

/-- ST Suppl. 71.3. The difficulty of selecting an agent (contrary argument 1). -/
theorem uncertainty_about_the_executors_interior_state_does_not_entail_that_no_probable_judgment_can_be_made
    (E : Type)
    (servant : E)
    (certainlyKnown reasonablyEstimated : E → Prop)
    (distinction : ¬ certainlyKnown servant ∧ reasonablyEstimated servant)
    : ¬ (∀ p, ¬ certainlyKnown p → ¬ reasonablyEstimated p) := fun h => h servant distinction.1 distinction.2

/-- ST Suppl. 71.3. The Augustinian rule preserved by Lombard (contrary argument 2). -/
theorem the_need_for_the_recipients_prior_capacity_does_not_on_its_own_make_every_offering_equally_effective
    (E : Type)
    (giftOne giftTwo : E)
    (beneficiaryEligible : E → Prop)
    (offeringValue : E → Nat)
    (sameEligibility : beneficiaryEligible giftOne ∧ beneficiaryEligible giftTwo)
    (unequal : offeringValue giftOne ≠ offeringValue giftTwo)
    : ¬ (∀ x y, beneficiaryEligible x → beneficiaryEligible y → offeringValue x = offeringValue y) := fun h => unequal (h giftOne giftTwo sameEligibility.1 sameEligibility.2)

inductive StandingOfOffering where | sacramentalAct | privateAct | ecclesialOffice | commissionedAct
structure MeritOfAgents where
  executorInCharity : Prop
  principalInCharity : Prop
def hasGroundOfEfficacy (agents : MeritOfAgents) : StandingOfOffering → Prop
  | .sacramentalAct => True
  | .privateAct => agents.executorInCharity
  | .ecclesialOffice => True
  | .commissionedAct => agents.principalInCharity ∨ agents.executorInCharity
theorem the_churchs_representative_and_a_commissioned_executor_supply_distinct_grounds_independent_of_the_executors_personal_merit
    (agents : MeritOfAgents) (personal : ¬ agents.executorInCharity)
    (principal : agents.principalInCharity) :
    ¬ hasGroundOfEfficacy agents .privateAct ∧
    hasGroundOfEfficacy agents .sacramentalAct ∧
    hasGroundOfEfficacy agents .ecclesialOffice ∧ hasGroundOfEfficacy agents .commissionedAct :=
  ⟨personal, True.intro, True.intro, Or.inl principal⟩

/-- ST Suppl. 71.3. John 9 and the liberality in Matthew 5:45 (reply 1). -/
theorem a_petition_granted_out_of_mercy_is_a_counterexample_to_equating_every_grant_with_the_petitioners_merit
    (E : Type)
    (petition : E)
    (granted personallyMerited : E → Prop)
    (mercy : granted petition ∧ ¬ personallyMerited petition)
    : ¬ (∀ p, granted p → personallyMerited p) := fun h => mercy.2 (h petition mercy.1)

/-- ST Suppl. 71.3. The relevant person in the envoy analogy (reply 2). -/
theorem the_one_represented_can_be_the_ground_of_acceptability_even_when_the_executor_lacks_it_personally
    (E : Type)
    (executor principal act : E)
    (actsFor : E → E → Prop)
    (acceptsOnAccountOf : E → E → Prop)
    (representation : actsFor executor principal)
    (judgedByPrincipal : acceptsOnAccountOf act principal)
    (personal : ¬ acceptsOnAccountOf act executor)
    : actsFor executor principal ∧ principal ≠ executor := ⟨representation, fun h => personal (h ▸ judgedByPrincipal)⟩

/-- ST Suppl. 71.3. Capacity differs between two subjects (reply 3). -/
theorem the_executors_personal_incapacity_blocks_their_gain_without_blocking_the_eligible_recipients_gain
    (E : Type)
    (executor recipient : E)
    (eligible gains : E → Prop)
    (executorCase : ¬ eligible executor)
    (eligibilityNecessary : ∀ p, gains p → eligible p)
    (recipientCase : gains recipient)
    : ¬ gains executor ∧ gains recipient := ⟨fun h => executorCase (eligibilityNecessary executor h), recipientCase⟩

/-- ST Suppl. 71.3. The work of the performer and the work of another (reply 4). -/
theorem the_same_commissioned_work_can_have_distinct_attributions_of_charity
    (E : Type)
    (act executor principal : E)
    (informedThrough : E → E → Prop)
    (executorCase : ¬ informedThrough act executor)
    (principalCase : informedThrough act principal)
    : ∃ p q, p ≠ q ∧ informedThrough act p ∧ ¬ informedThrough act q := ⟨principal, executor, fun h => executorCase (h ▸ principalCase), principalCase, executorCase⟩

/-- ST Suppl. 71.3. The first reply to the contraries (reply 5). -/
theorem judgment_from_fruits_can_be_probable_without_being_certain
    (E : Type)
    (executor : E)
    (credibleForService knownWithCertainty : E → Prop)
    (observed : credibleForService executor ∧ ¬ knownWithCertainty executor)
    : ¬ (∀ p, credibleForService p → knownWithCertainty p) := fun h => observed.2 (h executor observed.1)

/-- ST Suppl. 71.3. The second reply to the contraries (reply 6). -/
theorem eligibility_and_quality_of_the_offering_are_separate_conditions_of_assistance
    (E : Type)
    (recipient work : E)
    (eligible : E → Prop)
    (adequate : E → Prop)
    (helps : E → E → Prop)
    (conditions : ∀ w p, helps w p → eligible p ∧ adequate w)
    (granted : helps work recipient)
    : eligible recipient ∧ adequate work := conditions work recipient granted

/-- ST Suppl. 71.4. The legal analogy of repayment (objection 1). -/
theorem an_amount_exhausted_by_anothers_debt_cannot_also_cover_a_positive_personal_debt
    (offering recipientDebt personalDebt : Nat)
    (exact : offering = recipientDebt)
    (personalPositive : 0 < personalDebt)
    : offering < recipientDebt + personalDebt := by omega

/-- ST Suppl. 71.4. The proposal always to satisfy for another (objection 2). -/
theorem the_dominance_of_an_action_that_helped_two_equally_depends_on_its_actually_covering_both_debts
    (capacity one other : Nat)
    (coversOne : capacity = one)
    (otherPositive : 0 < other)
    : ¬ one + other ≤ capacity := by omega

/-- ST Suppl. 71.4. A third and fourth beneficiary (objection 3). -/
theorem indefinite_extension_to_more_beneficiaries_fails_as_soon_as_total_positive_debts_exceed_the_offering
    (available first second third : Nat)
    (exhausted : available = first + second)
    (further : 0 < third)
    : available < first + second + third := by omega

/-- ST Suppl. 71.4. The prayer that returns to the speaker’s bosom (contrary argument 1). -/
theorem a_prayer_intended_for_another_can_have_a_distinct_benefit_for_its_author
    (E : Type)
    (work actor recipient : E)
    (offeredBy offeredFor benefits : E → E → Prop)
    (psalmReading : offeredBy work actor ∧ offeredFor work recipient ∧ benefits work actor)
    : ∃ w, offeredFor w recipient ∧ benefits w actor := ⟨work, psalmReading.2⟩

/-- ST Suppl. 71.4. The anointing analogy in the sermon (contrary argument 2). -/
theorem the_anointing_analogy_supports_shared_participation_without_equal_amounts_of_debt_discharge
    (E : Type)
    (anointer sickPerson : E)
    (sharesAnointing : E → Prop)
    (damascene : sharesAnointing anointer ∧ sharesAnointing sickPerson)
    : sharesAnointing sickPerson ∧ sharesAnointing anointer := ⟨damascene.2, damascene.1⟩

/-- ST Suppl. 71.4. Compensation and the root of merit (co.). -/
theorem a_single_finite_satisfaction_cannot_pay_two_positive_debts_while_charitys_meritorious_effect_can_benefit_the_agent
    (payment recipientDebt personalDebt : Nat)
    (charityMerit : Prop)
    (assigned : payment = recipientDebt)
    (positive : 0 < personalDebt)
    (charitableAct : charityMerit)
    : ¬ recipientDebt + personalDebt ≤ payment ∧ charityMerit := by
  constructor
  · omega
  · exact charitableAct

end Aquinas.Supplement
