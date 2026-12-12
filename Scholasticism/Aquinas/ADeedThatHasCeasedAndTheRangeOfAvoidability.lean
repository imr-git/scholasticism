import Scholasticism.Lombard.RepentanceAndUndividedConversionArguments
import Scholasticism.Aquinas.TheGiftThatRewardsAndTheTurningThatPrepares

namespace Aquinas.ADeedThatHasCeasedAndTheRangeOfAvoidability

/-- I-II.109.7, arg. 1. The objection reads sequence of address and promise as a complete temporal priority of restoration over grace. -/
theorem the_summons_to_rise_before_illumination_in_ephesians_would_exclude_help_only_if_the_entire_restoration_were_already_complete
    {P : Type}
    (hearer : P)
    (rises respondsBeforeLight whollyRestoredBeforeLight : P → Prop)
    (summons : respondsBeforeLight hearer)
    (reading : ∀ p, respondsBeforeLight p → whollyRestoredBeforeLight p)
    (identification : ∀ p, whollyRestoredBeforeLight p → rises p) :
    whollyRestoredBeforeLight hearer ∧ rises hearer := by
  have h := reading hearer summons
  exact ⟨h,identification hearer h⟩

/-- I-II.109.7, ad 1. The Ephesians imperative concerns the person’s endeavor. Aquinas takes the willing attempt as already moved, while receiving the justifying light is part of the rising. -/
theorem a_person_may_begin_to_rise_by_a_moved_free_choice_without_already_possessing_complete_restoration
    {P : Type}
    (hearer : P)
    (tries freelyActs moved completeBeforeGift : P → Prop)
    (response : tries hearer)
    (agency : ∀ p, tries p → freelyActs p)
    (initiative : ∀ p, tries p → moved p)
    (outstanding : ¬ completeBeforeGift hearer) :
    (freelyActs hearer ∧ moved hearer) ∧ ¬ (∀ p, tries p → completeBeforeGift p) := ⟨⟨agency hearer response,initiative hearer response⟩,fun all => outstanding (all hearer response)⟩

/-- I-II.109.7, arg. 2. The comparison assumes the living body’s internal principle and the principle of spiritual health survive in the same way. -/
theorem bodily_recovery_without_external_medicine_proves_spiritual_self_recovery_only_if_the_relevant_principle_remains_in_both
    {S : Type}
    (sickBody sinner : S)
    (internalPrinciple recoversUnaided : S → Prop)
    (body : internalPrinciple sickBody)
    (analogy : internalPrinciple sickBody → internalPrinciple sinner)
    (adequacy : ∀ s, internalPrinciple s → recoversUnaided s) :
    recoversUnaided sinner := adequacy sinner (analogy body)

/-- I-II.109.7, ad 2. The analogy of revival after death marks the failure of the original analogy. Retention of reason alone does not establish retention of the principle which restores justification. -/
theorem surviving_natural_reason_is_distinct_from_the_lost_principle_of_justifying_health
    {P : Type}
    (agent : P)
    (retainsReason retainsGrace canRestoreWithPresentPrinciples : P → Prop)
    (loss : retainsReason agent ∧ ¬ retainsGrace agent)
    (requirement : ∀ p, canRestoreWithPresentPrinciples p → retainsGrace p) :
    (retainsReason agent ∧ ¬ canRestoreWithPresentPrinciples agent) ∧ ¬ (∀ p, retainsReason p → retainsGrace p) := ⟨⟨loss.1,fun h => loss.2 (requirement agent h)⟩,fun all => loss.2 (all agent loss.1)⟩

/-- I-II.109.7, arg. 3. The argument about water and a stone is part of Aquinas’s inherited natural philosophy. The objector transfers a pattern of return to an agent whose moral condition has changed. -/
theorem the_cooling_of_water_and_the_return_of_a_thrown_stone_support_the_analogy_only_if_the_subjects_natural_principle_is_intact
    {S : Type}
    (water agent : S)
    (naturalReturn damaged : S → Prop)
    (exampleOfWater : naturalReturn water)
    (impairment : damaged agent)
    (generalized : ∀ x y, naturalReturn x → damaged y → naturalReturn y) :
    naturalReturn agent := generalized water agent exampleOfWater impairment

/-- I-II.109.7, ad 3. The reply restricts the analogy by both the condition of the agent and the proportion of the term sought. -/
theorem a_return_proportionate_to_intact_nature_does_not_entail_unaided_return_to_supernatural_justice_by_wounded_nature
    {S E : Type}
    (nature : S)
    (justice : E)
    (intact : S → Prop)
    (connatural : E → Prop)
    (selfRestores : S → E → Prop)
    (wound : ¬ intact nature)
    (elevated : ¬ connatural justice)
    (scope : ∀ s e, selfRestores s e → intact s ∧ connatural e) :
    (¬ selfRestores nature justice ∧ ¬ connatural justice) ∧ ¬ intact nature := ⟨⟨fun h => wound (scope nature justice h).1,elevated⟩,wound⟩

/-- I-II.109.7, s. c.. The contrary combines Galatians 2:21 and language about a life-giving law in 3:21. The step about self-justifying nature is made by analogy. -/
theorem extending_pauls_argument_from_legal_to_natural_sufficiency_requires_a_parity_principle_and_the_exclusion_of_a_vain_passion
    {S : Type}
    (law nature : S)
    (sufficient : S → Prop)
    (passionVain : Prop)
    (galatians : sufficient law → passionVain)
    (parity : sufficient nature → sufficient law)
    (purpose : ¬ passionVain) :
    ¬ sufficient law ∧ ¬ sufficient nature := ⟨fun h => purpose (galatians h),fun h => purpose (galatians (parity h))⟩

/-- I-II.109.7, co.. The act can have ceased while liability remains. The three losses are a stain, disordered nature and a debt. Restoration of light and movement of will use the earlier two-aspect result, with pardon as a third aspect. -/
theorem restoration_of_the_souls_light_the_order_of_the_will_and_remission_by_the_judge_have_separate_conditions
    {P : Type}
    (penitent : P)
    (rises restoredLight turns gift moved debtRemitted pardonByJudge : P → Prop)
    (recovery : rises penitent)
    (aspects : ∀ p, rises p → restoredLight p ∧ turns p)
    (illumination : ∀ p, restoredLight p → gift p)
    (motion : ∀ p, turns p → moved p)
    (debt : ∀ p, rises p → debtRemitted p)
    (authority : ∀ p, debtRemitted p → pardonByJudge p) :
    (gift penitent ∧ moved penitent) ∧ pardonByJudge penitent := by
  have firstTwo := Aquinas.MoralNeedForGrace.recovery_from_sin_requires_both_renewal_and_motion rises restoredLight turns gift moved penitent recovery aspects illumination motion
  exact ⟨firstTwo,authority penitent (debt penitent recovery)⟩

/-- I-II.109.7, co.. Lombard IV.15 c.3 distinguishes restraint from absolution in someone retaining hatred. The witness is applied to Aquinas’s separate distinction between a passing deed and its remaining liability. -/
theorem a_restrained_deed_in_lombards_example_of_retained_hatred_gives_a_witness_to_aquinass_distinction_between_cessation_and_recovery
    {F : Type}
    (stoppedFault hatred : F)
    (formerly stillPractises pardoned receivesRestraint recovered : F → Prop)
    (integral : Prop)
    (past : formerly stoppedFault)
    (stopped : ¬ stillPractises stoppedFault)
    (retained : stillPractises hatred)
    (integrity : integral → ¬ stillPractises hatred)
    (condition : ∀ f, pardoned f → integral)
    (gift : ∀ f, formerly f → ¬ stillPractises f → receivesRestraint f)
    (remission : ∀ f, recovered f → pardoned f) :
    (receivesRestraint stoppedFault ∧ ¬ recovered stoppedFault) ∧ ¬ (∀ f, formerly f → ¬ stillPractises f → recovered f) := by
  have caseOfHatred := Lombard.ceasing_one_act_while_hatred_is_retained_can_count_as_a_gift_of_restraint_without_being_partial_absolution stoppedFault hatred formerly stillPractises pardoned receivesRestraint integral past stopped retained integrity condition gift
  have n := fun (h : recovered stoppedFault) => caseOfHatred.1.2 (remission stoppedFault h)
  exact ⟨⟨caseOfHatred.1.1,n⟩,fun all => n (all stoppedFault past stopped)⟩

/-- I-II.109.8, arg. 1. The objection invokes Augustine on avoidability and argues that imputing sin would be contradictory. Its inference depends on the single-act premise. -/
theorem the_principle_that_a_fault_must_be_avoidable_exempts_a_particular_act_only_if_that_very_act_is_unavoidable
    {A : Type}
    (particular : A)
    (culpable avoidable : A → Prop)
    (augustine : ∀ a, culpable a → avoidable a)
    (alleged : ¬ avoidable particular) :
    ¬ culpable particular := fun h => alleged (augustine particular h)

/-- I-II.109.8, ad 1. The two-case countermodel checks the quantifiers. Aquinas additionally grounds culpability in the agent’s defect concerning preparation for grace, an independent moral premise. -/
theorem the_absence_of_one_course_avoiding_all_faults_is_consistent_with_each_single_fault_being_avoidable
    {P : Type}
    (agent : P)
    (deficientInPreparation excused : P → Prop)
    (defect : deficientInPreparation agent)
    (responsibility : ∀ p, deficientInPreparation p → ¬ excused p) :
    ((∀ event : Bool, ∃ course : Bool, course = event) ∧ ¬ (∃ course : Bool, ∀ event : Bool, course = event)) ∧ ¬ excused agent := ⟨Aquinas.MoralNeedForGrace.particular_avoidability_is_not_joint_avoidability,responsibility agent defect⟩

/-- I-II.109.8, arg. 2. The objection treats incapacity in the unassisted state as eliminating the point of correction. It assumes successful correction must act alone. -/
theorem corrective_address_would_be_futile_only_if_no_help_could_render_the_corrected_will_effective
    {P : Type}
    (hearer : P)
    (corrected usefulByItself anyBenefit : P → Prop)
    (address : corrected hearer)
    (limitation : ¬ usefulByItself hearer)
    (criterion : ∀ p, corrected p → anyBenefit p → usefulByItself p) :
    ¬ anyBenefit hearer := fun h => limitation (criterion hearer address h)

/-- I-II.109.8, ad 2. Augustine On Rebuke and Grace links audible correction and an interior inspiration in a child of promise. The reply distinguishes usefulness from sufficiency of the outward act. -/
theorem an_outward_rebuke_can_be_an_occasion_of_a_new_will_when_divine_inspiration_acts_inwardly
    {P : Type}
    (helped resistant : P)
    (corrected inwardlyMoved willsAmendment : P → Prop)
    (casesOfCorrection : corrected helped ∧ corrected resistant)
    (inspiration : inwardlyMoved helped)
    (cooperation : ∀ p, corrected p → inwardlyMoved p → willsAmendment p)
    (failure : ¬ willsAmendment resistant) :
    willsAmendment helped ∧ ¬ (∀ p, corrected p → willsAmendment p) := ⟨cooperation helped casesOfCorrection.1 inspiration,fun all => failure (all resistant casesOfCorrection.2)⟩

/-- I-II.109.8, arg. 3. The objection argues from continuing humanity after sin and the offer of life and death in Sirach 15. The source distinguishes the object granted from how the will comes to choose it. -/
theorem sirachs_promise_of_the_chosen_thing_establishes_personal_choice_without_by_itself_proving_an_unaided_choice_of_good
    {P O : Type}
    (agent : P)
    (life : O)
    (human : P → Prop)
    (chooses granted : P → O → Prop)
    (standing : human agent)
    (choice : chooses agent life)
    (sirach : ∀ p v, human p → chooses p v → granted p v) :
    granted agent life := sirach agent life standing choice

/-- I-II.109.8, ad 3. The Hypomnesticon first reads Sirach 15 of intact humanity and then grants the present applicability of receiving what is willed with a qualification concerning the source of good willing. -/
theorem the_gift_of_what_is_chosen_can_hold_while_the_good_choice_itself_is_aided
    {P : Type}
    (hearer : P)
    (willsGood obtains aided : P → Prop)
    (response : willsGood hearer)
    (giftOfObject : ∀ p, willsGood p → obtains p)
    (giftOfWill : ∀ p, willsGood p → aided p) :
    (obtains hearer ∧ aided hearer) ∧ ¬ (∀ p, obtains p → ¬ aided p) := by
  have o := giftOfObject hearer response
  have a := giftOfWill hearer response
  exact ⟨⟨o,a⟩,fun all => all hearer o a⟩

/-- I-II.109.8, s. c.. Augustine On Perfection in Righteousness 21.44 appeals to Christian prayer in rejecting sufficiency of instruction alone. The prayer’s relevant interpretation is an explicit premise. -/
theorem the_petition_against_temptation_presupposes_a_help_beyond_receiving_the_law_and_having_a_will
    {P : Type}
    (disciple : P)
    (praysAgainstTemptation needsAid unaidedSufficient : P → Prop)
    (petition : praysAgainstTemptation disciple)
    (meaning : ∀ p, praysAgainstTemptation p → needsAid p)
    (opposed : ∀ p, needsAid p → ¬ unaidedSufficient p) :
    needsAid disciple ∧ ¬ unaidedSufficient disciple := by
  have n := meaning disciple petition
  exact ⟨n,opposed disciple n⟩

/-- I-II.109.8, co.. The argument from an entrenched habit concerns what happens in an unconsidered case over time. A loss of deliberation at some time is an explicit psychological premise, not a consequence of a mere change of quantifiers. -/
theorem a_person_can_resist_a_particular_impulse_deliberately_while_a_surprise_follows_an_unreformed_practical_end
    {O : Type}
    (considered : O)
    (deliberates resists followsHabit fault : O → Prop)
    (reflects : deliberates considered ∧ resists considered)
    (surprise : ∃ t, ¬ deliberates t)
    (tendency : ∀ t, ¬ deliberates t → followsHabit t)
    (badEnd : ∀ t, followsHabit t → fault t) :
    (deliberates considered ∧ resists considered) ∧ (∃ t, ¬ deliberates t ∧ fault t) ∧ ¬ (∀ t, ¬ fault t) := by
  obtain ⟨t,n⟩ := surprise
  have failure := badEnd t (tendency t n)
  exact ⟨reflects,⟨t,n,failure⟩,fun all => all t failure⟩

end Aquinas.ADeedThatHasCeasedAndTheRangeOfAvoidability
