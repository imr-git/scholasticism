import Scholasticism.Aquinas.FreeCommitmentAndTheGoodPromisedDisputed

namespace Aquinas.PublicityConsecrationAndTheExtentOfPersonalAuthorityDisputed

/-- II-II.88.7, arg. 1. The objection treats exterior solemnities as wholly directed to human witnesses. Its negative conclusion requires this exclusion even for an act of consecration. -/
theorem the_public_ceremony_objection_requires_a_gesture_seen_by_people_to_have_no_divine_reference
    {A : Type}
    (publiclyWitnessed directedToGod solemnizesVow : A → Prop)
    (rite : A)
    (visible : publiclyWitnessed rite)
    (opposition : ∀ a, publiclyWitnessed a → ¬ directedToGod a)
    (divinePromise : ∀ a, solemnizesVow a → directedToGod a) :
    ¬ solemnizesVow rite := fun h => opposition rite visible (divinePromise rite h)

/-- II-II.88.7, arg. 2. The objection cites a particular pilgrimage promise outside ordination or profession. It challenges a universal necessary condition of every vow. -/
theorem a_pilgrimage_vow_shows_why_solemnization_cannot_be_necessary_for_every_valid_vow
    {A : Type}
    (vow entersState : A → Prop)
    (pilgrimage : A)
    (commitment : vow pilgrimage)
    (particularWork : ¬ entersState pilgrimage) :
    ¬ (∀ a, vow a → entersState a) := fun h => particularWork (h pilgrimage commitment)

/-- II-II.88.7, arg. 3. The objector notes that vows beyond ordination and profession may be witnessed openly. This supplies a case of publicity beyond the proposed restriction. -/
theorem a_publicly_made_particular_vow_tests_the_proposed_identity_of_publicity_and_solemnity
    {A : Type}
    (publicVow ordinationOrProfession : A → Prop)
    (particularVow : A)
    (publicity : publicVow particularVow)
    (ordinary : ¬ ordinationOrProfession particularVow) :
    ¬ (∀ a, publicVow a → ordinationOrProfession a) := fun h => ordinary (h particularVow publicity)

/-- II-II.88.7, s. c.. The contrary appeals to the matrimonial effect ascribed to the named vows under the ecclesiastical rule in question. Its inference depends on that effect being characteristic of solemnity. -/
theorem the_contrary_uses_a_specific_historical_effect_on_marriage_as_a_mark_of_solemn_vows
    {A : Type}
    (hasSpecifiedMaritalEffect solemn : A → Prop)
    (profession : A)
    (historicalRule : hasSpecifiedMaritalEffect profession)
    (criterion : ∀ a, hasSpecifiedMaritalEffect a → solemn a) :
    solemn profession := criterion profession historicalRule

/-- II-II.88.7, ad 1. Aquinas cites Numbers 6 in distinguishing the author of blessing and its minister. Their distinction allows a humanly performed rite to have a divine reference. -/
theorem numbers_can_ascribe_a_blessing_to_god_while_assigning_its_ministration_to_a_human_being
    {A P : Type}
    (minister authorOfBlessing : A → P)
    (rite : A)
    (officiant god : P)
    (service : minister rite = officiant)
    (numbers : authorOfBlessing rite = god)
    (distinction : officiant ≠ god) :
    minister rite ≠ authorOfBlessing rite := fun h => distinction (service.symm.trans (h.trans numbers))

/-- II-II.88.7, ad 2. The reply distinguishes undertaking a whole state from a single pilgrimage or fast. A particular work can belong to the state without conferring the solemn consecration associated with entering it. -/
theorem particular_works_can_be_included_in_a_state_of_life_without_each_work_itself_installing_a_new_state
    {A : Type}
    (includedInState assumesWholeState solemnUnderThisRite : A → Prop)
    (pilgrimage : A)
    (included : includedInState pilgrimage)
    (singleAct : ¬ assumesWholeState pilgrimage)
    (rite : ∀ a, solemnUnderThisRite a → assumesWholeState a) :
    includedInState pilgrimage ∧ ¬ solemnUnderThisRite pilgrimage := ⟨included, fun h => singleAct (rite pilgrimage h)⟩

/-- II-II.88.7, ad 3. Aquinas distinguishes human publicity from spiritual solemnity. Publicity need not amount to consecration, and a consecrated profession may be made before few witnesses. -/
theorem an_open_promise_and_a_consecration_before_few_witnesses_separate_two_kinds_of_solemnity
    {A : Type}
    (widelyWitnessed spirituallySolemn : A → Prop)
    (openPromise quietProfession : A)
    (public : widelyWitnessed openPromise)
    (noConsecration : ¬ spirituallySolemn openPromise)
    (consecrated : spirituallySolemn quietProfession)
    (few : ¬ widelyWitnessed quietProfession) :
    ¬ (∀ a, widelyWitnessed a → spirituallySolemn a) ∧ ¬ (∀ a, spirituallySolemn a → widelyWitnessed a) := ⟨fun h => noConsecration (h openPromise public), fun h => few (h quietProfession consecrated)⟩

/-- II-II.88.8, arg. 1. The objection compares the dignity of different obligations. Its proposed displacement of an earlier claim requires a further rule assigning control of the matter to the one making the vow. -/
theorem ranking_a_divine_promise_above_a_human_claim_does_not_itself_assign_power_over_the_matter_promised
    {A : Type}
    (vowedToGod availableToVower : A → Prop)
    (matter : A)
    (promise : vowedToGod matter)
    (transfer : ∀ a, vowedToGod a → availableToVower a) :
    availableToVower matter := transfer matter promise

/-- II-II.88.8, arg. 2. The objector adduces a child able to undertake profession without parental consent. An instance of that kind would establish that household dependence by itself does not settle every action. -/
theorem a_permitted_personal_profession_challenges_an_unrestricted_rule_from_household_dependency
    {P : Type}
    (underHouseholdAuthority mayProfess : P → Prop)
    (person : P)
    (household : underHouseholdAuthority person)
    (profession : mayProfess person) :
    ¬ (∀ p, underHouseholdAuthority p → ¬ mayProfess p) := fun h => h person household profession

/-- II-II.88.8, arg. 3. The objector appeals to psalmody possible in a free interval. The same agent’s availability at that time does not establish availability at every future occasion. -/
theorem an_action_permitted_when_free_from_another_task_need_not_be_available_for_an_unconditional_future_promise
    {T : Type}
    (freeToPray : T → Prop)
    (freeInterval assignedDuty : T)
    (present : freeToPray freeInterval)
    (laterTask : ¬ freeToPray assignedDuty) :
    (∃ t, freeToPray t) ∧ ¬ (∀ t, freeToPray t) := ⟨⟨freeInterval, present⟩, fun h => laterTask (h assignedDuty)⟩

/-- II-II.88.8, arg. 4. The objection argues from the absence of wrongdoing in vowing to a power to bind oneself. That conclusion requires every permitted promise to be unconditionally effective. -/
theorem the_absence_of_a_prohibition_does_not_by_itself_establish_firm_unconditional_obligation
    {A : Type}
    (permissiblePromise firmlyBinds : A → Prop)
    (undertaking : A)
    (permission : permissiblePromise undertaking)
    (efficacy : ∀ a, permissiblePromise a → firmlyBinds a) :
    firmlyBinds undertaking := efficacy undertaking permission

/-- II-II.88.8, s. c.. Aquinas cites Numbers 30 and generalizes the dependence of a binding promise on consent. The proof records the consequence under the cited historical premise about authority. -/
theorem the_contrary_applies_the_consent_requirement_in_numbers_within_the_household_status_the_text_describes
    {A : Type}
    (withinHistoricalAuthority consentGiven firmlyBinding : A → Prop)
    (proposedVow : A)
    (status : withinHistoricalAuthority proposedVow)
    (withheld : ¬ consentGiven proposedVow)
    (numbers : ∀ a, withinHistoricalAuthority a → firmlyBinding a → consentGiven a) :
    ¬ firmlyBinding proposedVow := fun h => withheld (numbers proposedVow status h)

/-- II-II.88.8, ad 1. The reply appeals to the inadmissibility of offering what is another’s. The prior control theorem gives the conditional limit on firm commitment. -/
theorem a_promise_cannot_firmly_bind_another_persons_goods_or_powers_without_the_requisite_consent
    {A : Type}
    (underAnother hasConsent inOwnPower firmlyBound : A → Prop)
    (act : A)
    (subjection : underAnother act)
    (noConsent : ¬ hasConsent act)
    (authority : ∀ a, underAnother a → inOwnPower a → hasConsent a)
    (promise : ∀ a, firmlyBound a → inOwnPower a) :
    ¬ firmlyBound act := Aquinas.VowsAndPromise.a_vow_requires_control_over_what_it_binds underAnother hasConsent inOwnPower firmlyBound act subjection noConsent authority promise

/-- II-II.88.8, ad 2. The historical reply distinguishes personal profession by a person of free status and disposition of household goods. The two normative domains can give different answers for the same individual. -/
theorem authority_over_personal_choices_and_authority_over_household_property_can_have_different_ranges
    {P : Type}
    (controlsPersonalChoice controlsHouseholdEstate : P → Prop)
    (person : P)
    (personal : controlsPersonalChoice person)
    (household : ¬ controlsHouseholdEstate person) :
    ¬ (∀ p, controlsPersonalChoice p → controlsHouseholdEstate p) := fun h => household (h person personal)

/-- II-II.88.8, ad 3. Aquinas compares a present opportunity for prayer with the continuing responsibilities under the professed rule. Time-indexed availability need not hold without interruption. -/
theorem freedom_from_an_assignment_now_does_not_remove_a_superiors_future_claim_under_a_professed_rule
    {T : Type}
    (availableForPrivateAct mayBeAssignedElsewhere : T → Prop)
    (now later : T)
    (present : availableForPrivateAct now)
    (assignment : mayBeAssignedElsewhere later)
    (incompatibility : ∀ t, mayBeAssignedElsewhere t → ¬ availableForPrivateAct t) :
    availableForPrivateAct now ∧ ¬ (∀ t, availableForPrivateAct t) := ⟨present, fun h => incompatibility later assignment (h later)⟩

/-- II-II.88.8, ad 4. The reply reads the requisite consent as an implicit condition. This distinguishes the act of undertaking something conditionally from a firm obligation already in force. -/
theorem a_promise_made_subject_to_consent_can_be_permissible_before_it_is_firm
    {A : Type}
    (conditionallyPermitted consentGiven firm : A → Prop)
    (promise : A)
    (permitted : conditionallyPermitted promise)
    (pending : ¬ consentGiven promise)
    (condition : ∀ a, firm a → consentGiven a) :
    conditionallyPermitted promise ∧ ¬ firm promise := ⟨permitted, fun h => pending (condition promise h)⟩

/-- II-II.88.9, arg. 1. The objection reasons from the need for deliberation to a capacity requirement. Its argument applies to the case where the person actually lacks that capacity. -/
theorem lack_of_deliberative_capacity_at_the_time_of_a_promise_blocks_the_proposed_obligation
    {P : Type}
    (deliberates canBindByVow : P → Prop)
    (person : P)
    (lack : ¬ deliberates person)
    (condition : ∀ p, canBindByVow p → deliberates p) :
    ¬ canBindByVow person := fun h => lack (condition person h)

/-- II-II.88.9, arg. 2. The objector adduces the historical rule for parental revocation. The inference needs an initial vow to be irrevocable whenever properly made. -/
theorem the_revocation_objection_treats_any_capacity_for_revocation_as_inconsistent_with_initial_validity
    {A : Type}
    (revocable properlyMade : A → Prop)
    (undertaking : A)
    (historicalRule : revocable undertaking)
    (irrevocability : ∀ a, properlyMade a → ¬ revocable a) :
    ¬ properlyMade undertaking := fun h => irrevocability undertaking h historicalRule

/-- II-II.88.9, arg. 3. The objection cites the probationary year associated with the Benedictine rule and Innocent IV. Excluding every earlier simple vow requires the same rule for both undertakings. -/
theorem the_probation_objection_extends_a_condition_of_solemn_profession_to_every_simple_vow
    {A : Type}
    (afterProbation permittedSimpleVow : A → Prop)
    (undertaking : A)
    (earlier : ¬ afterProbation undertaking)
    (assumedScope : ∀ a, permittedSimpleVow a → afterProbation a) :
    ¬ permittedSimpleVow undertaking := fun h => earlier (assumedScope undertaking h)

/-- II-II.88.9, s. c.. Aquinas cites a historical canon in which a particular vow can remain effective if not revoked in the specified interval. This challenges universal invalidity from the outset. -/
theorem a_recognized_unrevoked_vow_limits_the_claim_that_every_such_undertaking_is_void_from_the_outset
    {A : Type}
    (undertakingByMinor effectiveWhenUnrevoked : A → Prop)
    (citedCase : A)
    (status : undertakingByMinor citedCase)
    (canon : effectiveWhenUnrevoked citedCase) :
    ¬ (∀ a, undertakingByMinor a → ¬ effectiveWhenUnrevoked a) := fun h => h citedCase status canon

/-- II-II.88.9, ad 1. The reply expressly restricts the objection to a person still lacking use of reason. The argument does not supply the universal premise that every child lacks it. -/
theorem the_argument_from_incapacity_reaches_those_who_actually_lack_use_of_reason
    {P : Type}
    (child canDeliberate : P → Prop)
    (exceptional : P)
    (age : child exceptional)
    (reason : canDeliberate exceptional) :
    ¬ (∀ p, child p → ¬ canDeliberate p) := fun h => h exceptional age reason

/-- II-II.88.9, ad 2. Aquinas treats absence of revocation as a condition. A properly made conditional promise can ripen into an effective one when the condition holds. -/
theorem the_condition_of_nonrevocation_distinguishes_validity_subject_to_review_from_irrevocability
    {A : Type}
    (conditionallyMade remainsUnrevoked effective : A → Prop)
    (undertaking : A)
    (initial : conditionallyMade undertaking)
    (condition : remainsUnrevoked undertaking)
    (rule : ∀ a, conditionallyMade a → remainsUnrevoked a → effective a) :
    effective undertaking := rule undertaking initial condition

/-- II-II.88.9, ad 3. The reply distinguishes the formal profession from the simple vow. A rule limited to the solemn profession leaves the simple case outside that particular rule. -/
theorem a_probation_rule_for_solemn_profession_does_not_by_itself_govern_a_simple_undertaking
    {A : Type}
    (solemnProfession governedByProbationRule : A → Prop)
    (simpleVow : A)
    (simple : ¬ solemnProfession simpleVow)
    (scope : ∀ a, governedByProbationRule a → solemnProfession a) :
    ¬ governedByProbationRule simpleVow := fun h => simple (scope simpleVow h)

end Aquinas.PublicityConsecrationAndTheExtentOfPersonalAuthorityDisputed
