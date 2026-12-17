import Scholasticism.Aquinas.SupplementGroundsAndCorrection

namespace Aquinas.Supplement

/-- ST Suppl. 62.3. The alleged judgment already given (objection 1). -/
theorem a_general_rule_could_be_executed_without_another_judgment_only_if_it_were_already_a_sentence_on_the_particular_facts
    (E : Type)
    (gospelRule : E)
    (individualSentence directlyExecutable : E → Prop)
    (allegedJudgment : individualSentence gospelRule)
    (judicialRule : ∀ x, individualSentence x → directlyExecutable x)
    : directlyExecutable gospelRule := judicialRule gospelRule allegedJudgment

/-- ST Suppl. 62.3. The narrative of Joseph in Matthew (objection 2). -/
theorem josephs_intention_is_a_counterexample_only_if_it_concerns_the_same_ground_as_the_proposed_divorce
    (E : Type)
    (joseph : E)
    (intendedPrivateDeparture basedOnAdultery : E → Prop)
    (matthew : intendedPrivateDeparture joseph)
    (interpretation : ¬ basedOnAdultery joseph)
    : ¬ (∀ x, intendedPrivateDeparture x → basedOnAdultery x) := fun h => interpretation (h joseph matthew)

/-- ST Suppl. 62.3. Preserving a claim pending judgment (objection 3). -/
theorem loss_of_a_claim_by_voluntary_reconciliation_makes_interim_abstention_intelligible_before_a_public_sentence
    (E : Type)
    (beforeJudgment : E)
    (voluntaryReconciliation claimPreserved : E → Prop)
    (claimStillWanted : claimPreserved beforeJudgment)
    (forfeiture : ∀ x, voluntaryReconciliation x → ¬ claimPreserved x)
    : ¬ voluntaryReconciliation beforeJudgment := fun h => forfeiture beforeJudgment h claimStillWanted

/-- ST Suppl. 62.3. Job on concealment (objection 4). -/
theorem secrecy_supports_the_objection_only_if_every_covert_offense_is_legally_unprovable
    (E : Type)
    (offense : E)
    (covert provable broughtToCourt : E → Prop)
    (hiddenCase : covert offense)
    (claimedImpossibility : ∀ x, covert x → ¬ provable x)
    (evidentialLimit : ∀ x, broughtToCourt x → provable x)
    : ¬ broughtToCourt offense := fun h => claimedImpossibility offense hiddenCase (evidentialLimit offense h)

/-- ST Suppl. 62.3. The proposed counterpenalty (objection 5). -/
theorem an_accuser_who_desires_separation_would_gain_the_same_outcome_from_a_reversed_separation_order
    (E : Type)
    (separationInAccusersFavor reversedSeparation : E)
    (achievesSeparation : E → Prop)
    (firstResult : achievesSeparation separationInAccusersFavor)
    (reversedResult : achievesSeparation reversedSeparation)
    : ¬ (∀ x, achievesSeparation x → x ≠ reversedSeparation) ∧ achievesSeparation separationInAccusersFavor := ⟨fun h => h reversedSeparation reversedResult rfl, firstResult⟩

/-- ST Suppl. 62.3. The scope of Matthew 18 (objection 6). -/
theorem an_unqualified_requirement_of_prior_private_admonition_would_apply_to_a_spouse_as_well_as_a_stranger
    (E : Type)
    (spouse : E)
    (formalReport admonition : E → Prop)
    (allegedGeneralRule : ∀ x, formalReport x → admonition x)
    (reported : formalReport spouse)
    : admonition spouse := allegedGeneralRule spouse reported

/-- ST Suppl. 62.3. A private sentence in one’s own cause (contrary argument 1). -/
theorem a_private_decree_cannot_be_justified_if_it_would_be_an_act_of_self_vindication
    (E : Type)
    (decree : E)
    (selfVindication admissible : E → Prop)
    (selfInterest : selfVindication decree)
    (restriction : ∀ x, selfVindication x → ¬ admissible x)
    : ¬ admissible decree := restriction decree selfInterest

/-- ST Suppl. 62.3. Two procedural roles in the same cause (contrary argument 2). -/
theorem the_accusing_spouse_is_excluded_as_judge_in_the_same_case
    (E : Type)
    (husband proceeding : E)
    (accuses judges : E → E → Prop)
    (claimant : accuses husband proceeding)
    (allocation : ∀ x c, accuses x c → ¬ judges x c)
    : ¬ judges husband proceeding := allocation husband proceeding claimant

/-- ST Suppl. 62.3. Legislation and adjudication (reply 1). -/
theorem deriving_a_particular_sentence_requires_a_rule_a_found_fact_and_an_application_of_that_rule_to_that_fact
    (E : Type)
    (law fact : E)
    (promulgated foundFact canApply : E → Prop)
    (sentenceAvailable : E → E → Prop)
    (rulePublished : promulgated law)
    (factFound : foundFact fact)
    (relevantRule : promulgated law → canApply law)
    (adjudication : ∀ x y, canApply x → foundFact y → sentenceAvailable x y)
    : sentenceAvailable law fact := adjudication law fact (relevantRule rulePublished) factFound

/-- ST Suppl. 62.3. Joseph’s intention and a change of jurisdiction (reply 2). -/
theorem the_reverence_reading_and_the_difference_between_the_two_proceedings_supply_independent_limits_to_the_analogy
    (E : Type)
    (joseph earlier later : E)
    (motivesOfReverence suspectsAdultery permitsCapitalSentence : E → Prop)
    (motive : motivesOfReverence joseph ∧ ¬ suspectsAdultery joseph)
    (jurisdictions : permitsCapitalSentence earlier ∧ ¬ permitsCapitalSentence later)
    : (∃ x, motivesOfReverence x ∧ ¬ suspectsAdultery x) ∧ earlier ≠ later := ⟨⟨joseph, motive⟩, fun h => jurisdictions.2 (h ▸ jurisdictions.1)⟩

/-- ST Suppl. 62.3. What the cross-reference answers (reply 3). -/
theorem performance_compelled_by_the_tribunal_is_compatible_with_retaining_the_claim_that_voluntary_reconciliation_would_waive
    (E : Type)
    (ordered voluntary : E)
    (retainsClaim : E → Prop)
    (orderedCase : retainsClaim ordered)
    (voluntaryCase : ¬ retainsClaim voluntary)
    : ordered ≠ voluntary := fun h => voluntaryCase (h ▸ orderedCase)

/-- ST Suppl. 62.3. Two historical means of proof (reply 4). -/
theorem the_sources_two_accepted_kinds_of_evidence_defeat_an_absolute_claim_that_no_case_can_be_proved
    (E : Type)
    (witnessed circumstantial : E)
    (directWitness strongPresumption accepted : E → Prop)
    (witnesses : directWitness witnessed)
    (circumstances : strongPresumption circumstantial)
    (directRule : ∀ x, directWitness x → accepted x)
    (presumptionRule : ∀ x, strongPresumption x → accepted x)
    : accepted witnessed ∧ accepted circumstantial := ⟨directRule witnessed witnesses, presumptionRule circumstantial circumstances⟩

/-- ST Suppl. 62.3. Registration in an ecclesial and a secular proceeding (reply 5). -/
theorem formal_registration_is_common_to_both_proceedings_while_the_counterpenalty_belongs_only_to_the_secular_punitive_case
    (E : Type)
    (ecclesial secular : E)
    (registration counterpenalty : E → Prop)
    (spiritualCourt : registration ecclesial ∧ ¬ counterpenalty ecclesial)
    (secularCourt : registration secular ∧ counterpenalty secular)
    : (registration ecclesial ∧ registration secular) ∧ ecclesial ≠ secular := ⟨⟨spiritualCourt.1, secularCourt.1⟩, fun h => spiritualCourt.2 (h ▸ secularCourt.2)⟩

inductive EcclesialProceeding where | inquiry | accusation | denunciation
inductive ProceduralRequirement where | publicOutcry | formalRegistration | fraternalCorrection
def initialRequirement : EcclesialProceeding → ProceduralRequirement
  | .inquiry => .publicOutcry
  | .accusation => .formalRegistration
  | .denunciation => .fraternalCorrection
theorem inquiry_accusation_and_denunciation_have_three_different_procedural_prerequisites
    (left right : EcclesialProceeding) :
    initialRequirement left = initialRequirement right ↔ left = right := by
  cases left <;> cases right <;> simp [initialRequirement]

/-- ST Suppl. 62.4. Repudiation in the older law (objection 1). -/
theorem an_asymmetry_in_ancient_repudiation_entails_the_same_asymmetry_in_later_separation_only_if_the_entitlements_transfer
    (E : Type)
    (wife : E)
    (earlierPower laterPower : E → Prop)
    (oldRule : ¬ earlierPower wife)
    (assumedContinuity : ∀ x, laterPower x → earlierPower x)
    : ¬ laterPower wife := fun h => oldRule (assumedContinuity wife h)

/-- ST Suppl. 62.4. The objection from plural marriages (objection 2). -/
theorem a_historical_asymmetry_in_plural_marriages_does_not_by_itself_determine_eligibility_for_judicial_separation
    (E : Type)
    (husband wife : E)
    (pluralUnionEverAllowed maySeekSeparation : E → Prop)
    (historicalDistinction : pluralUnionEverAllowed husband ∧ ¬ pluralUnionEverAllowed wife)
    (sharedEntitlement : maySeekSeparation husband ∧ maySeekSeparation wife)
    : ¬ (∀ x, maySeekSeparation x → pluralUnionEverAllowed x) ∧ maySeekSeparation husband := ⟨fun h => historicalDistinction.2 (h wife sharedEntitlement.2), sharedEntitlement.1⟩

/-- ST Suppl. 62.4. Harm to descent and harm to fidelity (objection 3). -/
theorem a_difference_in_harm_to_one_good_can_coexist_with_an_equal_breach_of_fidelity
    (E : Type)
    (husband wife : E)
    (harmToDescent harmToFidelity : E → Nat)
    (firstComparison : harmToDescent husband < harmToDescent wife)
    (commonWrong : harmToFidelity husband = harmToFidelity wife)
    : ¬ (∀ x y, harmToDescent x < harmToDescent y → harmToFidelity x < harmToFidelity y) := fun h => Nat.ne_of_lt (h husband wife firstComparison) commonWrong

/-- ST Suppl. 62.4. Headship and authority to judge (objection 4). -/
theorem greater_household_responsibility_could_give_greater_judicial_power_only_if_governance_entails_jurisdiction
    (E : Type)
    (husband : E)
    (householdGovernor judgeOfSpouse : E → Prop)
    (assignedGovernment : householdGovernor husband)
    (noJurisdiction : ¬ judgeOfSpouse husband)
    : ¬ (∀ x, householdGovernor x → judgeOfSpouse x) := fun h => noJurisdiction (h husband assignedGovernment)

/-- ST Suppl. 62.4. The assumptions about sex in the first contrary (contrary argument 1). -/
theorem the_first_contrary_depends_on_an_independent_premise_comparing_fragility_before_it_can_infer_an_unequal_penalty
    (E : Type)
    (husband wife : E)
    (presumedFragility groundsForLeniency : E → Nat)
    (claimedDifference : presumedFragility husband < presumedFragility wife)
    (proposedMitigation : ∀ x y, presumedFragility x < presumedFragility y → groundsForLeniency x < groundsForLeniency y)
    : groundsForLeniency husband < groundsForLeniency wife := proposedMitigation husband wife claimedDifference

/-- ST Suppl. 62.4. The opposite argument from household office (contrary argument 2). -/
theorem a_heightened_duty_to_correct_is_an_aggravating_circumstance_only_under_the_contrarys_principle_relating_office_to_blame
    (E : Type)
    (husband wife : E)
    (dutyToCorrect aggravation : E → Nat)
    (assignedOffice : dutyToCorrect wife < dutyToCorrect husband)
    (officeRule : ∀ x y, dutyToCorrect x < dutyToCorrect y → aggravation x < aggravation y)
    : aggravation wife < aggravation husband := officeRule wife husband assignedOffice

/-- ST Suppl. 62.4. The historical purpose attributed to repudiation (reply 1). -/
theorem the_earlier_permission_described_as_a_response_to_danger_does_not_determine_which_spouse_may_later_bring_a_judicial_claim
    (E : Type)
    (oldRule newRule : E)
    (meansOfPreventingHomicide reciprocityInJudgment : E → Prop)
    (historicalPurpose : meansOfPreventingHomicide oldRule)
    (earlierAsymmetry : ¬ reciprocityInJudgment oldRule)
    (laterEquality : reciprocityInJudgment newRule)
    : (∃ x, meansOfPreventingHomicide x ∧ ¬ reciprocityInJudgment x) ∧ oldRule ≠ newRule := ⟨⟨oldRule, historicalPurpose, earlierAsymmetry⟩, fun h => earlierAsymmetry (h ▸ laterEquality)⟩

/-- ST Suppl. 62.4. The joint reply to objections two and three (reply 2). -/
theorem two_different_grades_of_wrong_can_both_meet_the_same_sufficient_threshold
    (threshold husband wife : Nat)
    (sufficientBreach : threshold ≤ husband)
    (greaterUnderSecondGood : husband < wife)
    : threshold ≤ husband ∧ threshold ≤ wife ∧ husband ≠ wife := ⟨sufficientBreach, Nat.le_trans sufficientBreach (Nat.le_of_lt greaterUnderSecondGood), Nat.ne_of_lt greaterUnderSecondGood⟩

/-- ST Suppl. 62.4. The fourth printed answer and the third electronic reply (reply 3). -/
theorem household_governance_does_not_make_either_spouse_the_judge_of_the_other
    (E : Type)
    (husband wife : E)
    (mayJudge : E → E → Prop)
    (firstLimit : ¬ mayJudge husband wife)
    (secondLimit : ¬ mayJudge wife husband)
    : ¬ (mayJudge husband wife ∨ mayJudge wife husband) := fun h => h.elim firstLimit secondLimit

/-- ST Suppl. 62.4. The fifth printed answer and the first contrary (reply 4). -/
theorem opposed_comparisons_of_simple_fornication_and_injury_to_marriage_are_logically_consistent_when_the_respects_differ
    (E : Type)
    (husband wife : E)
    (assessedSimpleWrong assessedMaritalInjury : E → Nat)
    (authorFirstScale : assessedSimpleWrong wife < assessedSimpleWrong husband)
    (authorSecondScale : assessedMaritalInjury husband < assessedMaritalInjury wife)
    : ¬ (∀ x y, assessedSimpleWrong x < assessedSimpleWrong y → assessedMaritalInjury x ≤ assessedMaritalInjury y) := fun h => (Nat.not_le_of_gt authorSecondScale) (h wife husband authorFirstScale)

/-- ST Suppl. 62.4. The sixth printed answer and the second contrary (reply 5). -/
theorem adding_a_circumstance_that_changes_the_moral_species_can_outweigh_the_aggravation_attributed_to_household_office
    (officeAggravation injuryAsInjustice : Nat)
    (relativeGravity : officeAggravation < injuryAsInjustice)
    : ¬ injuryAsInjustice ≤ officeAggravation := Nat.not_le_of_gt relativeGravity

end Aquinas.Supplement
