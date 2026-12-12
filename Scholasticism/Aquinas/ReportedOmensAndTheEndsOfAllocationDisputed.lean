import Scholasticism.Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed

namespace Aquinas.ReportedOmensAndTheEndsOfAllocationDisputed

/-- II-II.95.7, arg. 1. The objector appeals to the words of Joseph and his steward in Genesis 44. Moving from a report of what was said to proof of the practice requires the words to have been meant as a literal account. -/
theorem a_report_about_josephs_divining_cup_is_evidence_of_speech_before_it_is_evidence_of_a_practice
    {A : Type}
    (mentionsDivining literallyProfessesPractice establishesPractice : A → Prop)
    (cupSpeech : A)
    (genesis : mentionsDivining cupSpeech)
    (sincerityAssumption : ∀ a, mentionsDivining a → literallyProfessesPractice a)
    (evidential : ∀ a, literallyProfessesPractice a → establishesPractice a) :
    establishesPractice cupSpeech := evidential cupSpeech (sincerityAssumption cupSpeech genesis)

/-- II-II.95.7, arg. 2. Jeremiah 8 refers to birds knowing their seasons. Recognizing a season does not confer a warrant concerning a wholly unrelated event. -/
theorem the_seasonal_behavior_named_in_jeremiah_has_a_limited_object_even_on_the_objectors_reading
    {E : Type}
    (indicatedBySeasonalBehavior : E → Prop)
    (season unrelatedEvent : E)
    (jeremiah : indicatedBySeasonalBehavior season)
    (limit : ¬ indicatedBySeasonalBehavior unrelatedEvent) :
    (∃ e, indicatedBySeasonalBehavior e) ∧ ¬ (∀ e, indicatedBySeasonalBehavior e) := ⟨⟨season, jeremiah⟩, fun h => limit (h unrelatedEvent)⟩

/-- II-II.95.7, arg. 3. The objection compares Judges 7 with the conduct of Eliezer in Genesis 24. A particular example taken as providential is insufficient for a universal rule authorizing every appeal to an omen. -/
theorem gideons_attention_to_a_reported_dream_supplies_a_particular_example_in_the_objection
    {A : Type}
    (attendedToSign readAsProvidential : A → Prop)
    (gideon : A)
    (judges : attendedToSign gideon)
    (interpretation : readAsProvidential gideon) :
    ∃ a, attendedToSign a ∧ readAsProvidential a := ⟨gideon, judges, interpretation⟩

/-- II-II.95.7, s. c.. The contrary adduces Deuteronomy 18. An act must be identified as belonging to the prohibited kind before the prescription can be applied. -/
theorem deuteronomys_prohibition_is_directed_to_the_observance_of_auguries
    {A : Type}
    (prohibitedAugury allowed : A → Prop)
    (practice : A)
    (classification : prohibitedAugury practice)
    (deuteronomy : ∀ a, prohibitedAugury a → ¬ allowed a) :
    ¬ allowed practice := deuteronomy practice classification

/-- II-II.95.7, ad 1. On the reading Aquinas attributes to Augustine, Joseph speaks in jest about a popular opinion. A speaker can mention the reputation without seriously affirming that he has the reputed power. -/
theorem augustines_reading_of_joseph_distinguishes_reference_to_a_public_belief_from_serious_avowal
    {S : Type}
    (mentionsPopularView seriouslyAvows : S → Prop)
    (speech : S)
    (genesis : mentionsPopularView speech)
    (augustine : ¬ seriouslyAvows speech) :
    ¬ (∀ s, mentionsPopularView s → seriouslyAvows s) := fun h => augustine (h speech genesis)

/-- II-II.95.7, ad 2. Aquinas treats the bird’s own conditions as the relevant scope. A natural connection in one case can license an inference restricted to that case without extending it to every possible object. -/
theorem limited_use_of_bird_behavior_as_a_natural_sign_does_not_make_it_a_warrant_for_every_future_event
    {E : Type}
    (naturallyConnected fallsWithinInference : E → Prop)
    (seasonalPhase otherEvent : E)
    (connection : naturallyConnected seasonalPhase)
    (use : ∀ e, naturallyConnected e → fallsWithinInference e)
    (other : ¬ fallsWithinInference otherEvent) :
    fallsWithinInference seasonalPhase ∧ ¬ (∀ e, fallsWithinInference e) := ⟨use seasonalPhase connection, fun h => other (h otherEvent)⟩

/-- II-II.95.7, ad 3. Aquinas reads the reported dream as ordered to Gideon’s instruction and Eliezer’s attention as following prayer. The common permission is conditional on his interpretation of these particular cases. -/
theorem the_reply_reads_gideon_and_eliezer_by_particular_providence_and_prior_prayer
    {A : Type}
    (providentiallyDirected followsPrayer acceptedInReading : A → Prop)
    (gideon eliezer : A)
    (judges : providentiallyDirected gideon)
    (genesis : followsPrayer eliezer)
    (firstRule : ∀ a, providentiallyDirected a → acceptedInReading a)
    (secondRule : ∀ a, followsPrayer a → acceptedInReading a) :
    acceptedInReading gideon ∧ acceptedInReading eliezer := ⟨firstRule gideon judges, secondRule eliezer genesis⟩

/-- II-II.95.8, arg. 1. The gloss on the Psalm treats a lot as indicating the divine will in a case of doubt. Its favorable characterization does not establish approval independently of its occasion and attributed ground. -/
theorem augustines_gloss_supports_a_use_of_a_lot_in_human_doubt_under_the_glosss_stated_interpretation
    {L : Type}
    (underHumanDoubt treatedAsPermitted : L → Prop)
    (citedLot : L)
    (doubt : underHumanDoubt citedLot)
    (augustine : treatedAsPermitted citedLot) :
    ∃ l, underHumanDoubt l ∧ treatedAsPermitted l := ⟨citedLot, doubt, augustine⟩

/-- II-II.95.8, arg. 2. The objector adduces several scriptural instances. The choice of an officeholder and the identification of a person associated with an event are not the same immediate end, even when both texts speak of lots. -/
theorem scriptural_uses_of_lots_witness_more_than_one_possible_end_of_the_practice
    {L E : Type}
    (endOf : L → E)
    (matthias jonah : L)
    (appointment identification : E)
    (acts : endOf matthias = appointment)
    (prophet : endOf jonah = identification)
    (different : appointment ≠ identification) :
    endOf matthias ≠ endOf jonah := fun e => different (acts.symm.trans (e.trans prophet))

/-- II-II.95.8, arg. 3. The objection cites David. The occurrence of a contest for another purpose cannot authorize a human institution to adjudicate a hidden fault without an added premise. -/
theorem a_narrative_of_a_contest_does_not_establish_that_a_contest_is_authorized_to_decide_hidden_guilt
    {A : Type}
    (reportedContest judicialTestForGuilt : A → Prop)
    (davidsEncounter : A)
    (narrative : reportedContest davidsEncounter)
    (otherPurpose : ¬ judicialTestForGuilt davidsEncounter) :
    ¬ (∀ a, reportedContest a → judicialTestForGuilt a) := fun h => otherPurpose (h davidsEncounter narrative)

/-- II-II.95.8, s. c.. The contrary cites a historical canon condemning a practice that referred all matters to lots. A ban on this practice cannot itself show that an equal allocation in a genuine tie has the same object. -/
theorem a_disciplinary_rule_against_using_lots_for_every_decision_has_a_determinate_scope
    {L : Type}
    (indiscriminateDecision allocatedBetweenEquals : L → Prop)
    (tiedAllocation : L)
    (restricted : allocatedBetweenEquals tiedAllocation)
    (limit : ¬ indiscriminateDecision tiedAllocation) :
    ¬ (∀ l, allocatedBetweenEquals l → indiscriminateDecision l) := fun h => limit (h tiedAllocation restricted)

/-- II-II.95.8, ad 3. Aquinas cites Stephen’s decree rejecting coerced confessions and contrasts them with voluntary confession and established testimony. The formal argument excludes a judgment of guilt when neither admitted evidentiary ground is available. -/
theorem an_ordeal_cannot_supply_authorized_judgment_about_hidden_guilt_in_the_absence_of_evidence
    {C : Type}
    (voluntaryConfession establishedTestimony judgeableOnTheseGrounds : C → Prop)
    (concealedCase : C)
    (noConfession : ¬ voluntaryConfession concealedCase)
    (noTestimony : ¬ establishedTestimony concealedCase)
    (limits : ∀ c, judgeableOnTheseGrounds c → voluntaryConfession c ∨ establishedTestimony c) :
    ¬ judgeableOnTheseGrounds concealedCase := fun h => (limits concealedCase h).elim noConfession noTestimony

end Aquinas.ReportedOmensAndTheEndsOfAllocationDisputed
