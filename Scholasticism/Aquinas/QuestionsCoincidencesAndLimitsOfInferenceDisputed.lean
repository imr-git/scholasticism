import Scholasticism.Aquinas.WhatEvidenceForAFutureEventCanShowDisputed

namespace Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed

/-- II-II.95.4, arg. 1. The objection combines Mark 5 with 1 Peter 2. Its conclusion requires the question in the Gospel to have the same end as resorting to a source in order to learn what one does not know. -/
theorem marks_report_that_christ_asked_a_question_does_not_by_itself_make_him_a_seeker_of_hidden_guidance
    {A : Type}
    (asksQuestion seeksInformationFromSource : A → Prop)
    (questionInMark : A)
    (mark : asksQuestion questionInMark)
    (distinctPurpose : ¬ seeksInformationFromSource questionInMark) :
    ¬ (∀ a, asksQuestion a → seeksInformationFromSource a) := fun h => distinctPurpose (h questionInMark mark)

/-- II-II.95.4, arg. 2. The objection reads 1 Samuel 28 as a saint’s cooperation with Saul. An appearance described as Samuel’s cannot alone establish divine approval of the means Saul chose. -/
theorem the_narrative_of_sauls_request_would_authorize_it_only_if_the_response_established_approval
    {A : Type}
    (receivesResponse approvedMeans : A → Prop)
    (request : A)
    (narrative : receivesResponse request)
    (approvalNotGiven : ¬ approvedMeans request) :
    ¬ (∀ a, receivesResponse a → approvedMeans a) := fun h => approvalNotGiven (h request narrative)

/-- II-II.95.4, arg. 3. The objection appeals to the value of knowing a hidden fact. The desired end does not of itself establish that every proposed source of the information is authorized. -/
theorem the_usefulness_of_a_truth_leaves_open_whether_the_source_may_be_consulted
    {A : Type}
    (usefulInformation authorizedSource : A → Prop)
    (proposed : A)
    (use : usefulInformation proposed)
    (restriction : ¬ authorizedSource proposed) :
    ¬ (∀ a, usefulInformation a → authorizedSource a) := fun h => restriction (h proposed use)

/-- II-II.95.4, s. c.. The contrary invokes Deuteronomy 18. Prohibiting the specified consultation entails that such an inquiry does not become authorized just because an answer is wanted. -/
theorem the_prohibition_in_deuteronomy_is_a_premise_about_the_kind_of_consultation
    {A : Type}
    (prohibitedConsultation lawful : A → Prop)
    (instanceOfAppeal : A)
    (deuteronomy : prohibitedConsultation instanceOfAppeal)
    (norm : ∀ a, prohibitedConsultation a → ¬ lawful a) :
    ¬ lawful instanceOfAppeal := norm instanceOfAppeal deuteronomy

/-- II-II.95.4, ad 1. Aquinas follows Bede in construing the Gospel question as making the condition known to other people. The question need not signal ignorance in the person asking it. -/
theorem bedes_reading_makes_the_question_disclose_something_to_bystanders_that_the_questioner_already_knows
    {P T : Type}
    (knows learns : P → T → Prop)
    (christ listener : P)
    (fact : T)
    (prior : knows christ fact)
    (instruction : learns listener fact)
    (previouslyUnknown : ∀ p t, learns p t → ¬ knows p t) :
    knows christ fact ∧ listener ≠ christ := ⟨prior, fun h => previouslyUnknown listener fact instruction (h ▸ prior)⟩

/-- II-II.95.4, ad 2. The reply leaves open a genuine apparition by divine permission and an apparent figure called by Samuel’s name. Neither reading grants Saul control over the prophet. -/
theorem augustines_two_readings_of_samuel_both_leave_sauls_chosen_means_without_the_power_claimed_for_them
    {N : Type}
    (byDivinePermission appearanceOnly underSaulsControl : N → Prop)
    (narrative : N)
    (augustinesAlternatives : byDivinePermission narrative ∨ appearanceOnly narrative)
    (permission : ∀ n, byDivinePermission n → ¬ underSaulsControl n)
    (likeness : ∀ n, appearanceOnly n → ¬ underSaulsControl n) :
    ¬ underSaulsControl narrative := augustinesAlternatives.elim (permission narrative) (likeness narrative)

/-- II-II.95.4, ad 3. Aquinas supplies a ranking of spiritual over temporal good. His normative conclusion requires both that ranking and his premise that seeking the information in that way puts the higher good at risk. -/
theorem in_aquinass_ordering_a_temporal_gain_cannot_justify_the_spiritual_harm_the_proposed_means_would_involve
    {A : Type}
    (temporalBenefit spiritualHarm justifiedByGain : A → Prop)
    (appeal : A)
    (useful : temporalBenefit appeal)
    (risk : spiritualHarm appeal)
    (ordering : ∀ a, temporalBenefit a → spiritualHarm a → ¬ justifiedByGain a) :
    temporalBenefit appeal ∧ ¬ justifiedByGain appeal := ⟨useful, ordering appeal useful risk⟩

/-- II-II.95.5, arg. 1. The objector compares astronomical judgment with prediction from a natural condition. The causal analogy works only if the proposed outcome lies in the relevant range of this cause. -/
theorem permission_to_infer_effects_from_causes_requires_the_predicted_effect_to_lie_within_the_cause_in_question
    {E : Type}
    (inRangeOfCause canInferFromCause : E → Prop)
    (proposedOutcome : E)
    (assumedScope : inRangeOfCause proposedOutcome)
    (inference : ∀ e, inRangeOfCause e → canInferFromCause e) :
    canInferFromCause proposedOutcome := inference proposedOutcome assumedScope

/-- II-II.95.5, arg. 2. The first three observations do not establish universal success. -/
def finiteForecastMatches (trial : Nat) : Prop := trial < 3

theorem several_successful_predictions_do_not_entail_accuracy_in_every_case :
    finiteForecastMatches 0 ∧ finiteForecastMatches 1 ∧ finiteForecastMatches 2 ∧
      ¬ (∀ trial, finiteForecastMatches trial) := by
  unfold finiteForecastMatches
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  have fourth := h 3
  exact (Nat.lt_irrefl 3) fourth

/-- II-II.95.5, arg. 3. The objector cites attention only to created things. Even an entirely ordinary observation cannot determine opposite possible choices when the observed configuration is identical. -/
theorem absence_of_an_express_invocation_does_not_establish_that_a_celestial_observation_determines_the_outcome
    {W S : Type}
    (sky : W → S)
    (choice : W → Bool)
    (first second : W)
    (sameSky : sky first = sky second)
    (alternatives : choice first ≠ choice second) :
    ¬ Aquinas.SignsAndForeknowledge.determinedBy sky choice := Aquinas.SignsAndForeknowledge.the_same_heavens_do_not_determine_opposite_free_choices sky choice first second sameSky alternatives

/-- II-II.95.5, s. c.. In Confessions 4 Augustine recalls consulting astrologers despite the absence of prayer or sacrifice to a spirit, and reports a Christian condemnation. An external oblation is therefore not necessary to the cited objection to the consultation. -/
theorem augustines_recollection_distinguishes_consultation_of_astrologers_from_the_presence_of_a_sacrifice
    {A : Type}
    (censuredInConfessions involvedSacrifice : A → Prop)
    (consultation : A)
    (judgment : censuredInConfessions consultation)
    (noRite : ¬ involvedSacrifice consultation) :
    ¬ (∀ a, censuredInConfessions a → involvedSacrifice a) := fun h => noRite (h consultation judgment)

/-- II-II.95.5, ad 2. Aquinas attributes many apparent successes to people acting upon bodily inclinations and contrasts a person who moderates one by reason. Even within this historical account uniform individual prediction does not follow. -/
theorem an_inclination_followed_by_many_can_fail_to_determine_the_particular_person_who_moderates_it
    {P : Type}
    (sharesInclination followsInclination : P → Prop)
    (reflectivePerson : P)
    (condition : sharesInclination reflectivePerson)
    (selfGovernment : ¬ followsInclination reflectivePerson) :
    ¬ (∀ p, sharesInclination p → followsInclination p) := fun h => selfGovernment (h reflectivePerson condition)

/-- II-II.95.6, arg. 1. The objection cites Job 33 on God instructing a sleeper. The authority of that example concerns a dream under the stated ground of divine instruction. -/
theorem jobs_account_of_instruction_in_a_dream_can_supply_a_limited_authorized_instance
    {D : Type}
    (divineInstruction mayAttend : D → Prop)
    (vision : D)
    (job : divineInstruction vision)
    (gift : ∀ d, divineInstruction d → mayAttend d) :
    ∃ d, divineInstruction d ∧ mayAttend d := ⟨vision, job, gift vision job⟩

/-- II-II.95.6, arg. 2. Genesis and Daniel supply particular interpretations. The argument reaches only as far as the demonstrated grounds in those examples, leaving open a different judgment about other dreams. -/
theorem the_examples_of_joseph_and_daniel_witness_particular_dream_interpretations
    {D : Type}
    (interpreted receivedAsAuthorized : D → Prop)
    (pharaohsDream : D)
    (genesis : interpreted pharaohsDream)
    (theologicalReading : receivedAsAuthorized pharaohsDream) :
    ¬ (∀ d, interpreted d → ¬ receivedAsAuthorized d) := fun h => h pharaohsDream genesis theologicalReading

/-- II-II.95.6, arg. 3. The objector invokes experience of agreement between a dream and a later event. The earlier article-level argument shows one causal explanation for such an agreement without a prior certain forecast. -/
theorem a_dream_may_contribute_to_its_own_apparent_fulfillment_through_a_later_choice
    {D A : Type}
    (prompts influences undertakenBecause : D → A → Prop)
    (dream : D)
    (act : A)
    (motive : prompts dream act)
    (reflection : ∀ d a, prompts d a → influences d a)
    (promptedAction : ∀ d a, influences d a → undertakenBecause d a) :
    undertakenBecause dream act := Aquinas.SignsAndForeknowledge.a_dream_can_help_cause_a_later_action prompts influences undertakenBecause dream act motive reflection promptedAction

/-- II-II.95.6, s. c.. The contrary cites Deuteronomy 18. The scope of its prohibition depends on which form of attention to dreams the injunction names. -/
theorem the_prohibition_of_dream_observance_requires_identifying_the_observance_at_issue
    {D : Type}
    (forbiddenObservance legitimate : D → Prop)
    (caseInDeuteronomy : D)
    (injunction : forbiddenObservance caseInDeuteronomy)
    (law : ∀ d, forbiddenObservance d → ¬ legitimate d) :
    ¬ legitimate caseInDeuteronomy := law caseInDeuteronomy injunction

end Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed
