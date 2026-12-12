import Scholasticism.Aquinas.RespectFaultAndTheEndOfCorrectionDisputed

namespace Aquinas.ScopeAndWitnessInCorrectionDisputed

/-- II-II.33.7, arg. 1. The objection combines Ephesians 5 on imitating divine love with cases it regards as public divine judgment. It treats that pattern as directly transferrable to a human adviser. -/
theorem the_objections_appeal_to_imitating_god_requires_divine_and_human_disclosure_to_have_the_same_conditions
    {A : Type}
    (divinePublicWithoutWarning imitableInThatRespect humanlyPermissible : A → Prop)
    (act : A)
    (exampleOfJudgment : divinePublicWithoutWarning act)
    (imitation : ∀ a, divinePublicWithoutWarning a → imitableInThatRespect a)
    (transfer : ∀ a, imitableInThatRespect a → humanlyPermissible a) :
    humanlyPermissible act := transfer act (imitation act exampleOfJudgment)

/-- II-II.33.7, arg. 2. The objection cites Joseph in Genesis, Peter in Acts, and Christ addressing Judas. To refute the universal sequence it needs a case of actual omission rather than an unreported warning. -/
theorem the_narratives_challenge_a_universal_sequence_only_if_the_prior_private_warning_was_actually_absent
    {E : Type}
    (publicCorrection earlierWarning : E → Prop)
    (episode : E)
    (publicCase : publicCorrection episode)
    (omissionReading : ¬ earlierWarning episode) :
    ¬ (∀ e, publicCorrection e → earlierWarning e) := fun h => omissionReading (h episode publicCase)

/-- II-II.33.7, arg. 3. The objection cites the prescribed first step of an accusation and transfers its omission of a warning to denunciation. -/
theorem an_argument_from_formal_accusation_to_fraternal_disclosure_needs_the_two_procedures_to_share_the_requirement
    {R : Type}
    (requiresPrivateWarning : R → Prop)
    (atLeastAsStrict : R → R → Prop)
    (accusation denunciation : R)
    (comparison : atLeastAsStrict accusation denunciation)
    (decretalReading : ¬ requiresPrivateWarning accusation)
    (transfer : ∀ a b, atLeastAsStrict a b → requiresPrivateWarning b → requiresPrivateWarning a) :
    ¬ requiresPrivateWarning denunciation := fun h => decretalReading (transfer accusation denunciation comparison h)

/-- II-II.33.7, arg. 4. The objection mentions chapter correction of faults without earlier private notice and assumes this common practice accords with the precept. -/
theorem the_objector_uses_monastic_chapter_practice_as_a_counterexample_to_an_unqualified_requirement_of_previous_warning
    {E : Type}
    (legitimate chapterRemark previouslyWarned : E → Prop)
    (episode : E)
    (practice : chapterRemark episode ∧ ¬ previouslyWarned episode)
    (customaryApproval : ∀ e, chapterRemark e → legitimate e) :
    ¬ (∀ e, legitimate e → previouslyWarned e) := fun h => practice.2 (h episode (customaryApproval episode practice.1))

/-- II-II.33.7, arg. 5. The objector applies obedience to a general demand for information by reading it as requiring an immediate report. -/
theorem the_objection_from_superiors_orders_presupposes_that_the_order_governs_disclosure_before_private_correction
    {O : Type}
    (binding requiresImmediateReport mustReportNow : O → Prop)
    (order : O)
    (authority : binding order)
    (interpretation : requiresImmediateReport order)
    (obedience : ∀ o, binding o → requiresImmediateReport o → mustReportNow o) :
    mustReportNow order := obedience order authority interpretation

/-- II-II.33.7, s. c.. The opposing authority warns that a public approach can provoke the person to defend a fault. The proof takes the resulting foreseeable worsening as relevant to the remedial obligation. -/
theorem augustines_reading_of_matthew_treats_avoidable_shame_as_an_obstacle_to_the_neighbors_amendment
    {A : Type}
    (likelyDefensive worsens aptForAmendment requiredAsRemedy : A → Prop)
    (disclosure : A)
    (augustine : likelyDefensive disclosure)
    (consequence : ∀ a, likelyDefensive a → worsens a)
    (contrary : ∀ a, worsens a → ¬ aptForAmendment a)
    (endRule : ∀ a, requiredAsRemedy a → aptForAmendment a) :
    ¬ requiredAsRemedy disclosure := Aquinas.CharityAndCorrection.a_remedy_likely_to_worsen_the_fault_fails_its_own_end worsens aptForAmendment requiredAsRemedy disclosure (consequence disclosure augustine) contrary endRule

/-- II-II.33.7, ad 1. Aquinas answers the analogy by indexing knowledge to the judge and also reads Job 33 on interior admonition. The theorem records the first distinction. -/
theorem what_is_secret_to_human_observers_is_nevertheless_known_under_the_divine_judgment_premise
    {P E : Type}
    (knows : P → E → Prop)
    (god human : P)
    (hidden : E)
    (humanLimit : ¬ knows human hidden)
    (divineScope : ∀ e, knows god e) :
    knows god hidden ∧ ¬ (∀ e, knows god e → knows human e) := ⟨divineScope hidden, fun h => humanLimit (h hidden (divineScope hidden))⟩

/-- II-II.33.7, ad 2. Aquinas considers an unrecorded admonition by Joseph or a fault already known among the brothers. The proof constructs two possible records which coincide on silence while differing about earlier notice. The other narratives also receive separate answers. -/
theorem a_warning_missing_from_the_writing_is_distinct_from_a_warning_omitted_in_the_event
    {E : Type}
    (recordsEarlierWarning receivedEarlierWarning : E → Prop)
    (warned unwarned : E)
    (first : ¬ recordsEarlierWarning warned ∧ receivedEarlierWarning warned)
    (second : ¬ recordsEarlierWarning unwarned ∧ ¬ receivedEarlierWarning unwarned) :
    (recordsEarlierWarning warned ↔ recordsEarlierWarning unwarned) ∧ ¬ (receivedEarlierWarning warned ↔ receivedEarlierWarning unwarned) := ⟨⟨fun h => False.elim (first.1 h), fun h => False.elim (second.1 h)⟩, fun same => second.2 (same.mp first.2)⟩

/-- II-II.33.7, ad 3. The reply interprets the “against you” in Matthew as fixing the scope of the private-first injunction. Danger to others gives a different case. -/
theorem a_public_danger_falls_outside_the_case_in_which_a_fault_affects_only_the_person_addressed
    {E : Type}
    (publicDanger affectsOthers onlyBetweenTwo : E → Prop)
    (caseAtHand : E)
    (danger : publicDanger caseAtHand)
    (others : ∀ e, publicDanger e → affectsOthers e)
    (privateScope : ∀ e, onlyBetweenTwo e → ¬ affectsOthers e) :
    ¬ onlyBetweenTwo caseAtHand := fun h => privateScope caseAtHand h (others caseAtHand danger)

/-- II-II.33.7, ad 4. Aquinas limits the chapter custom to small lapses treated as reminders and distinguishes a case in which a reputation would suffer. -/
theorem a_monastic_reminder_that_costs_no_reputation_is_distinguished_from_disclosure_that_damages_it
    {E : Type}
    (minorReminder damagesReputation : E → Prop)
    (lapse accusation : E)
    (ordinary : minorReminder lapse)
    (custom : ∀ e, minorReminder e → ¬ damagesReputation e)
    (serious : damagesReputation accusation) :
    lapse ≠ accusation := fun e => custom accusation (e ▸ ordinary) serious

/-- II-II.33.7, ad 5. Aquinas cites Acts 5 for the higher obligation and reads a general order subject to the order of correction. The proof considers an order explicitly contrary to that precept. -/
theorem obedience_to_an_order_preserves_the_divine_precept_governing_the_case
    {O : Type}
    (contraryToDivineRule mayObey : O → Prop)
    (order : O)
    (conflict : contraryToDivineRule order)
    (acts : ∀ o, mayObey o → ¬ contraryToDivineRule o) :
    ¬ mayObey order := fun h => acts order h conflict

/-- II-II.33.8, arg. 1. The objector invokes Augustine on the difference between correction and betraying a secret and applies the adverse description to bringing in witnesses. -/
theorem the_objection_from_betrayal_construes_every_disclosure_to_a_witness_as_betrayal
    {E : Type}
    (informsWitness betrays permissible : E → Prop)
    (hearing : E)
    (notification : informsWitness hearing)
    (identification : ∀ e, informsWitness e → betrays e)
    (norm : ∀ e, betrays e → ¬ permissible e) :
    ¬ permissible hearing := norm hearing (identification hearing notification)

/-- II-II.33.8, arg. 2. The objection reasons from the absence of witnesses for one’s own hidden fault to the absence of witnesses in assisting another. -/
theorem the_objection_from_self_love_needs_an_identity_of_procedures_for_ones_own_amendment_and_anothers
    {P : Type}
    (witnessesFor : P → P → Prop)
    (speaker other : P)
    (selfCase : ¬ witnessesFor speaker speaker)
    (proceduralIdentity : witnessesFor speaker other → witnessesFor speaker speaker) :
    ¬ witnessesFor speaker other := fun h => selfCase (proceduralIdentity h)

/-- II-II.33.8, arg. 3. The objector denies access to evidence of a hidden event and supposes proving the original event is the witnesses’ only purpose. -/
theorem the_no_proof_objection_restricts_the_use_of_witnesses_to_proof_of_the_original_hidden_act
    {E : Type}
    (canProveOriginal usefulWitnesses : E → Prop)
    (hidden : E)
    (secrecy : ¬ canProveOriginal hidden)
    (restriction : ∀ e, usefulWitnesses e → canProveOriginal e) :
    ¬ usefulWitnesses hidden := fun h => secrecy (restriction hidden h)

/-- II-II.33.8, arg. 4. The objection treats disclosure to a superior mentioned by Augustine as identical with public notification of the church. -/
theorem the_augustinian_sequence_clashes_with_the_intermediate_stage_only_if_telling_the_superior_already_means_telling_the_church
    {S : Type}
    (before : S → S → Prop)
    (superior witnesses church : S)
    (augustine : before superior witnesses)
    (identification : superior = church) :
    before church witnesses := identification ▸ augustine

/-- II-II.33.8, s. c.. Matthew 18 supplies the two stages between private appeal and the community hearing. The proof uses the transitive order already established in the body. -/
theorem matthews_intermediate_witness_stage_places_private_admonition_before_community_disclosure
    {S : Type}
    (precedes : S → S → Prop)
    (privateAppeal witnesses publicHearing : S)
    (firstStep : precedes privateAppeal witnesses)
    (nextStep : precedes witnesses publicHearing)
    (order : ∀ x y z, precedes x y → precedes y z → precedes x z) :
    precedes privateAppeal publicHearing := Aquinas.CharityAndCorrection.a_limited_hearing_can_form_an_intermediate_stage precedes privateAppeal witnesses publicHearing firstStep nextStep order

/-- II-II.33.8, ad 1. The reply distinguishes continuing private attempts while reasonable hope remains from involving witnesses when they have failed. Its stated exception invokes the prior remedy principle if involving others would worsen the fault. -/
theorem a_forecast_of_worsening_can_defeat_the_witness_stage_after_a_private_attempt_has_failed
    {A : Type}
    (worsens aptForAmendment requiredAsRemedy : A → Prop)
    (witnesses : A)
    (forecast : worsens witnesses)
    (contrary : ∀ a, worsens a → ¬ aptForAmendment a)
    (norm : ∀ a, requiredAsRemedy a → aptForAmendment a) :
    ¬ requiredAsRemedy witnesses := Aquinas.CharityAndCorrection.a_remedy_likely_to_worsen_the_fault_fails_its_own_end worsens aptForAmendment requiredAsRemedy witnesses forecast contrary norm

/-- II-II.33.8, ad 2. The reply disputes the identification of circumstances. The person who can amend their own fault directly need not have that same access to another’s amendment. -/
theorem the_need_for_others_help_can_differ_between_self_correction_and_assisting_a_neighbor
    {P : Type}
    (needsWitnessFor : P → P → Prop)
    (one other : P)
    (selfAmendment : ¬ needsWitnessFor one one)
    (fraternalCase : needsWitnessFor one other) :
    one ≠ other := fun e => selfAmendment (e.symm ▸ fraternalCase)

/-- II-II.33.8, ad 3. Aquinas names three purposes from Jerome, Augustine and Chrysostom. The proof isolates Chrysostom’s case of witnessing that the person who admonished performed their part. -/
theorem witness_to_an_admonition_can_have_a_purpose_even_without_proof_of_the_initial_offense
    {E : Type}
    (canVerifyFirstOffense canVerifyAdmonition legitimateWitnessRole : E → Prop)
    (hearing : E)
    (hidden : ¬ canVerifyFirstOffense hearing)
    (present : canVerifyAdmonition hearing)
    (chrysostom : ∀ e, canVerifyAdmonition e → legitimateWitnessRole e) :
    ∃ e, legitimateWitnessRole e ∧ ¬ canVerifyFirstOffense e := ⟨hearing, chrysostom hearing present, hidden⟩

/-- II-II.33.8, ad 4. The reply reads Augustine by distinguishing the superior as a particular helper from the superior in the public seat of judgment. -/
theorem telling_the_superior_as_an_individual_helper_can_precede_witnesses_without_preempting_a_public_hearing
    {S : Type}
    (precedes : S → S → Prop)
    (helper witnesses judge : S)
    (privateRole : precedes helper witnesses)
    (publicRole : precedes witnesses judge)
    (direction : ∀ a b, precedes a b → ¬ precedes b a) :
    helper ≠ judge := fun e => direction witnesses judge publicRole (e ▸ privateRole)

end Aquinas.ScopeAndWitnessInCorrectionDisputed
