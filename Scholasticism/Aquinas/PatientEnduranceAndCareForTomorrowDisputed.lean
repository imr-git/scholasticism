import Scholasticism.Aquinas.ApparentPrudenceEndsAndTruthfulnessDisputed

namespace Aquinas.PatientEnduranceAndCareForTomorrowDisputed

/-- II-II.55.5, arg. 1. The objector distinguishes patient endurance praised by Paul from being deceived, then uses that contrast to exclude an association between fraud and deception. -/
theorem the_objection_from_first_corinthians_assumes_enduring_the_effect_of_an_injury_is_the_same_as_assenting_to_error
    {A : Type}
    (praised assentToError : A → Prop)
    (patientEndurance : A)
    (paul : praised patientEndurance)
    (disapproval : ∀ a, assentToError a → ¬ praised a) :
    ¬ assentToError patientEndurance := fun h => disapproval patientEndurance h paul

/-- II-II.55.5, arg. 2. The objector reads Acts 5 as describing a property wrong and supposes its classification under injustice excludes a fault in practical judgment. -/
theorem acts_classifies_an_improper_retention_under_injustice_but_exclusivity_is_needed_to_exclude_another_moral_description
    {A : Type}
    (unjust defectInPracticalJudgment : A → Prop)
    (retention : A)
    (acts : unjust retention)
    (exclusivity : ∀ a, unjust a → ¬ defectInPracticalJudgment a) :
    ¬ defectInPracticalJudgment retention := exclusivity retention acts

/-- II-II.55.5, arg. 3. The objection reads Proverbs 1 as making the eventual harm to one’s own soul an instance of intentional self-directed cunning. -/
theorem the_objection_from_self_injury_treats_harm_to_the_agent_as_the_intended_object
    {A : Type}
    (harmsSelf intendsSelfHarm cunning : A → Prop)
    (wrong : A)
    (proverbs : harmsSelf wrong)
    (intentionReading : ∀ a, harmsSelf a → intendsSelfHarm a)
    (exclusion : ∀ a, cunning a → ¬ intendsSelfHarm a) :
    ¬ cunning wrong := fun h => exclusion wrong h (intentionReading wrong proverbs)

/-- II-II.55.5, s. c.. The contrary identifies the end common to fraud and cunning, taking Job 13 as the witness for the first term. -/
theorem jobs_question_connects_fraud_with_deception_as_an_intended_end
    {A E : Type}
    (aimsAt : A → E → Prop)
    (fraud cunning : A)
    (deception : E)
    (job : aimsAt fraud deception)
    (description : aimsAt cunning deception) :
    ∃ e, aimsAt fraud e ∧ aimsAt cunning e := ⟨deception, job, description⟩

/-- II-II.55.5, ad 1. Aquinas reads Paul as commending the injured person’s response. Recognizing the injury while enduring it supplies a case where patience coexists with sound cognition. -/
theorem enduring_a_wrong_patiently_can_coexist_with_recognizing_the_truth_about_it
    {P : Type}
    (enduresPatiently recognizesWrong deceivedInJudgment : P → Prop)
    (person : P)
    (endurance : enduresPatiently person)
    (awareness : recognizesWrong person)
    (exclusion : ∀ p, recognizesWrong p → ¬ deceivedInJudgment p) :
    enduresPatiently person ∧ ¬ deceivedInJudgment person := ⟨endurance, exclusion person awareness⟩

/-- II-II.55.5, ad 2. The reply permits another vice to execute a rational fault. The same act can have the two corresponding moral relations. -/
theorem an_unjust_property_act_can_fall_under_avarice_by_its_object_and_under_cunning_by_its_rational_direction
    {A : Type}
    (unjustAcquisition expressesCunning : A → Prop)
    (act : A)
    (propertyWrong : unjustAcquisition act)
    (practicalFault : expressesCunning act) :
    ¬ (∀ a, unjustAcquisition a → ¬ expressesCunning a) := fun h => h act propertyWrong practicalFault

/-- II-II.55.5, ad 3. Aquinas interprets Proverbs and the Psalm through the difference between intention and the consequence attributed to divine judgment. -/
theorem a_consequence_detrimental_to_the_wrongdoer_can_be_distinguished_from_the_intended_injury_to_another
    {P : Type}
    (intendsInjury : P → P → Prop)
    (suffersConsequence : P → Prop)
    (agent neighbor : P)
    (intention : intendsInjury agent neighbor)
    (selfIntentionAbsent : ¬ intendsInjury agent agent)
    (consequence : suffersConsequence agent) :
    suffersConsequence agent ∧ neighbor ≠ agent := ⟨consequence, fun h => selfIntentionAbsent (h ▸ intention)⟩

/-- II-II.55.6, arg. 1. The argument joins the Psalm’s attribution of temporal responsibilities to human beings with Paul’s direction to the one who presides. -/
theorem the_psalm_on_stewardship_and_romans_on_diligence_support_due_care_for_what_is_entrusted
    {P G : Type}
    (entrusted caresDue : P → G → Prop)
    (person : P)
    (temporal : G)
    (psalm : entrusted person temporal)
    (romans : ∀ p g, entrusted p g → caresDue p g) :
    caresDue person temporal := romans person temporal psalm

/-- II-II.55.6, arg. 2. Second Thessalonians is cited for the legitimacy of working to secure sustenance, introducing a temporal concern with a fitting proximate end. -/
theorem pauls_precept_about_working_for_food_supplies_a_case_of_temporal_concern_ordered_to_sustaining_life
    {A : Type}
    (earnsBread lawfulCare : A → Prop)
    (work : A)
    (thessalonians : earnsBread work)
    (necessarySupport : ∀ a, earnsBread a → lawfulCare a) :
    ∃ a, earnsBread a ∧ lawfulCare a := ⟨work, thessalonians, necessarySupport work thessalonians⟩

/-- II-II.55.6, arg. 3. The argument cites Second Timothy and supplies the example of managing the affairs of the poor or of orphans, where care for earthly things serves mercy. -/
theorem attending_to_the_affairs_of_the_poor_can_be_temporal_care_under_the_description_of_a_work_of_mercy
    {A : Type}
    (temporal merciful praiseworthy : A → Prop)
    (assistance : A)
    (exampleOfCare : temporal assistance ∧ merciful assistance)
    (witness : ∀ a, merciful a → praiseworthy a) :
    ∃ a, temporal a ∧ praiseworthy a := ⟨assistance, exampleOfCare.1, witness assistance exampleOfCare.2⟩

/-- II-II.55.6, s. c.. The contrary cites food, drink and clothing in Matthew 6. A necessity can be an object of the anxiety under prohibition. -/
theorem matthews_injunction_reaches_anxious_preoccupation_even_where_the_object_is_necessary
    {G : Type}
    (necessary anxiousCareForbidden : G → Prop)
    (food : G)
    (materialNeed : necessary food)
    (matthew : anxiousCareForbidden food) :
    ¬ (∀ g, necessary g → ¬ anxiousCareForbidden g) := fun h => h food materialNeed matthew

/-- II-II.55.6, ad 1. Aquinas construes dominion as authorization for needed use. It does not identify the entrusted good with the ultimate object of desire. -/
theorem entrusted_temporal_goods_can_be_used_for_need_without_becoming_the_end_of_life
    {G : Type}
    (entrusted usedForNeed ultimate : G → Prop)
    (provision : G)
    (stewardship : entrusted provision)
    (genuineUse : usedForNeed provision)
    (orderOfUse : ∀ g, usedForNeed g → ¬ ultimate g) :
    entrusted provision ∧ ¬ ultimate provision := ⟨stewardship, orderOfUse provision genuineUse⟩

/-- II-II.55.6, ad 2. Jerome’s distinction between performing work and laying aside excessive anxiety applies the article’s proof about concern that does not displace spiritual goods. -/
theorem the_laborers_moderate_concern_for_bread_fits_the_earlier_example_of_due_temporal_care
    {A : Type}
    (caresForTemporal displacesSpiritual : A → Prop)
    (labor : A)
    (bread : caresForTemporal labor)
    (proportion : ¬ displacesSpiritual labor) :
    ¬ (∀ a, caresForTemporal a → displacesSpiritual a) := Aquinas.PrudenceAndItsCounterfeits.trust_in_providence_is_compatible_with_due_temporal_care caresForTemporal displacesSpiritual labor bread proportion

/-- II-II.55.6, ad 3. The reply allows due temporal solicitude for works of mercy and retains the qualification about excess. -/
theorem the_presence_of_a_charitable_end_does_not_by_itself_dispose_of_the_question_of_excess
    {A : Type}
    (orderedToCharity excessive fittingCare : A → Prop)
    (assistance : A)
    (endGood : orderedToCharity assistance)
    (measure : ¬ excessive assistance)
    (criterion : ∀ a, orderedToCharity a → ¬ excessive a → fittingCare a) :
    fittingCare assistance := criterion assistance endGood measure

/-- II-II.55.7, arg. 1. The ant prepares in summer, showing at least one future-directed concern under the text’s commendation. -/
theorem the_ant_in_proverbs_provides_an_instance_of_present_preparation_for_a_future_need
    {A : Type}
    (preparesForFuture commended : A → Prop)
    (gathering : A)
    (proverbs : preparesForFuture gathering ∧ commended gathering) :
    ¬ (∀ a, preparesForFuture a → ¬ commended a) := fun h => h gathering proverbs.1 proverbs.2

/-- II-II.55.7, arg. 2. The objection appeals to foresight as a principal part of prudence and identifies a suitable instance involving the future. -/
theorem prudential_foresight_has_a_future_object_and_can_therefore_supply_a_case_of_fitting_future_concern
    {A : Type}
    (prudentialForesight concernsFuture fitting : A → Prop)
    (act : A)
    (exampleGiven : prudentialForesight act)
    (time : ∀ a, prudentialForesight a → concernsFuture a)
    (virtue : ∀ a, prudentialForesight a → fitting a) :
    ∃ a, concernsFuture a ∧ fitting a := ⟨act, time act exampleGiven, virtue act exampleGiven⟩

/-- II-II.55.7, arg. 3. The objection invokes John 12 and Acts 4 for holding funds for needs yet to arise. -/
theorem the_common_purse_and_the_apostolic_provision_supply_counterexamples_to_an_absolute_ban_on_reserving_goods
    {A : Type}
    (reservesForLater permissible : A → Prop)
    (commonPurse : A)
    (reportedPractice : reservesForLater commonPurse)
    (normativeReading : permissible commonPurse) :
    ¬ (∀ a, reservesForLater a → ¬ permissible a) := fun h => h commonPurse reportedPractice normativeReading

/-- II-II.55.7, s. c.. Given Jerome’s interpretation of tomorrow and the Lord’s injunction concerning anxious care, the prohibition applies to that future concern under the same description. -/
theorem jeromes_gloss_reads_tomorrow_in_matthew_as_a_term_for_the_future
    {T : Type}
    (anxiousCareProhibited : T → Prop)
    (tomorrow future : T)
    (matthew : anxiousCareProhibited tomorrow)
    (jerome : tomorrow = future) :
    anxiousCareProhibited future := jerome ▸ matthew

/-- II-II.55.7, ad 1. A genuinely future object leaves open the question of when preparing for it is due. -/
theorem a_present_preparation_for_later_use_can_take_place_in_its_own_due_season
    (preparationDue delay : Nat) :
    ∃ useTime, preparationDue < useTime ∧ useTime = preparationDue + (delay + 1) := by
  refine ⟨preparationDue + (delay + 1), ?_, rfl⟩
  omega

/-- II-II.55.7, ad 2. Aquinas includes mistiming as one of three disorders, along with treating temporal goods as final or pursuing excess. The earlier theorem supplies the temporal distinction. -/
theorem the_ordinary_need_of_the_future_leaves_open_whether_the_present_concern_is_premature
    {A T : Type}
    (concern : A → Prop)
    (fittingAt : A → T → Prop)
    (futureBusiness : A)
    (today tomorrow : T)
    (realNeed : concern futureBusiness)
    (dueTime : fittingAt futureBusiness tomorrow)
    (premature : ¬ fittingAt futureBusiness today) :
    concern futureBusiness ∧ today ≠ tomorrow := Aquinas.PrudenceAndItsCounterfeits.a_real_future_need_may_still_be_attended_to_at_the_wrong_time concern fittingAt futureBusiness today tomorrow realNeed dueTime premature

/-- II-II.55.7, ad 3. Augustine uses the purse and the Acts narrative to distinguish keeping necessary provisions from making them the end for which one serves God. -/
theorem reserving_supplies_for_a_foreseeable_famine_does_not_of_itself_make_temporal_reward_the_purpose_of_divine_service
    {A : Type}
    (reservesProvision seeksTemporalAsUltimate : A → Prop)
    (commonStore : A)
    (acts : reservesProvision commonStore)
    (charitableEnd : ¬ seeksTemporalAsUltimate commonStore) :
    ¬ (∀ a, reservesProvision a → seeksTemporalAsUltimate a) := fun h => charitableEnd (h commonStore acts)

/-- II-II.55.8, arg. 1. The objector draws on the previous discussion of lust impairing judgment and transfers that causal role to a different form of prudential defect. -/
theorem the_argument_from_the_disruptive_force_of_desire_assumes_one_cause_for_practical_failure_and_for_a_disordered_use_of_reason
    {V : Type}
    (impedesPracticalReason sourceOfCounterfeits : V → Prop)
    (lust : V)
    (previous : impedesPracticalReason lust)
    (transfer : ∀ v, impedesPracticalReason v → sourceOfCounterfeits v) :
    sourceOfCounterfeits lust := transfer lust previous

/-- II-II.55.8, arg. 2. The objection compares spiritual pride with greed and assumes their proximity to rational activity determines which is the more direct source. -/
theorem the_objection_from_pride_treats_closeness_to_reason_as_the_decisive_mark_of_a_principal_cause
    {V : Type}
    (closerToReason greaterSource : V → V → Prop)
    (pride greed : V)
    (comparison : closerToReason pride greed)
    (criterion : ∀ x y, closerToReason x y → greaterSource x y) :
    greaterSource pride greed := criterion pride greed comparison

/-- II-II.55.8, arg. 3. The objection claims an additional motive in anger. The formal argument concerns the exclusivity of a moral motive, leaving the wrong described at the level of its moral classification. -/
theorem a_reported_wrong_motivated_by_anger_would_refute_an_exclusively_avaricious_motive_for_every_fault_in_this_group
    {A : Type}
    (wrongOfThisKind fromAvarice fromAnger : A → Prop)
    (lapse : A)
    (caseAsRead : wrongOfThisKind lapse ∧ fromAnger lapse)
    (distinctMotive : ¬ fromAvarice lapse) :
    ∃ a, fromAnger a ∧ wrongOfThisKind a ∧ ¬ fromAvarice a := ⟨lapse, caseAsRead.2, caseAsRead.1, distinctMotive⟩

/-- II-II.55.8, s. c.. Gregory supplies the attribution of originating motive. The classification makes at least one such connection between misconduct involving reason and avarice. -/
theorem gregorys_genealogy_lists_fraud_among_the_faults_arising_from_avarice
    {V : Type}
    (derivativeOfAvarice involvesMisusedReason : V → Prop)
    (fraud : V)
    (gregory : derivativeOfAvarice fraud)
    (moralKind : involvesMisusedReason fraud) :
    ∃ v, derivativeOfAvarice v ∧ involvesMisusedReason v := ⟨fraud, gregory, moralKind⟩

/-- II-II.55.8, ad 1. Aquinas contrasts impeded reasoning with a fault involving an actual, disordered exercise of reason. The earlier attention argument supplies the impediment in the stated case. -/
theorem an_episode_in_which_deliberative_reason_is_not_exercised_cannot_at_that_time_be_a_disordered_use_of_deliberation
    {A : Type}
    (absorbed availableAttention deliberates misusesDeliberation : A → Prop)
    (episode : A)
    (passion : absorbed episode)
    (capture : ∀ a, absorbed a → ¬ availableAttention a)
    (comparison : ∀ a, deliberates a → availableAttention a)
    (use : ∀ a, misusesDeliberation a → deliberates a) :
    ¬ misusesDeliberation episode := fun h => Aquinas.PrudenceAndImprudence.capture_by_sensible_pleasure_can_impede_practical_judgment absorbed availableAttention deliberates episode passion capture comparison (use episode h)

/-- II-II.55.8, ad 2. Aquinas explains the proposed priority of avarice by distinguishing the gain sought from the display of excellence ascribed to pride. -/
theorem seeking_private_gain_and_seeking_the_appearance_of_excellence_supply_different_formal_descriptions_of_motive
    {A : Type}
    (seeksUtility seeksDisplay : A → Prop)
    (greedyCase : A)
    (gain : seeksUtility greedyCase)
    (disregard : ¬ seeksDisplay greedyCase) :
    ¬ (∀ a, seeksUtility a → seeksDisplay a) := fun h => disregard (h greedyCase gain)

/-- II-II.55.8, ad 3. The reply examines the attributed passion and distinguishes an immediate impulse from a case involving settled deliberation. The model concerns the ground for attributing a motive. -/
theorem a_fault_presupposing_deliberation_is_distinguishable_from_the_sudden_impulse_of_anger_described_in_the_reply
    {A : Type}
    (immediateAnger usesDeliberation deliberativeFault : A → Prop)
    (episode : A)
    (impulse : immediateAnger episode)
    (caseDescription : ∀ a, immediateAnger a → ¬ usesDeliberation a)
    (requirement : ∀ a, deliberativeFault a → usesDeliberation a) :
    ¬ deliberativeFault episode := fun h => caseDescription episode impulse (requirement episode h)

end Aquinas.PatientEnduranceAndCareForTomorrowDisputed
