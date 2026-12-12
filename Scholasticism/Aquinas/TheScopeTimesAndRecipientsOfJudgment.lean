import Scholasticism.Aquinas.TheRuleTheVisibleJudgeAndTheTitlesOfOffice

namespace Aquinas.TheScopeTimesAndRecipientsOfJudgment

/-- III.59.4, arg. 1. The request in Luke 12 receives a refusal. An inference from Christ’s declining to act in this case to his lacking authority over it would require a rule compelling the exercise of every power. -/
theorem the_refusal_to_arbitrate_an_inheritance_would_limit_jurisdiction_if_every_jurisdiction_were_always_exercised
    {E : Type}
    (inheritance : E)
    (authority administers : E → Prop)
    (luke : ¬ administers inheritance)
    (compulsory : ∀ e, authority e → administers e) :
    ¬ authority inheritance := fun h => luke (compulsory _ h)

/-- III.59.4, ad 1. The reply distinguishes holding an office from administering temporal disputes during the earthly mission. Using the article’s rule about what is ordered to the human end, it gives an instance of jurisdiction whose temporal exercise was declined. -/
theorem authority_over_the_end_can_include_a_temporal_dispute_without_requiring_arbitration_during_christs_earthly_ministry
    {P E : Type}
    (christ : P)
    (inheritance : E)
    (overEnd : P → Prop)
    (concernsEnd : E → Prop)
    (jurisdiction arbitrates : P → E → Prop)
    (grant : overEnd christ)
    (order : concernsEnd inheritance)
    (scope : ∀ p e, overEnd p → concernsEnd e → jurisdiction p e)
    (refusal : ¬ arbitrates christ inheritance) :
    jurisdiction christ inheritance ∧ ¬ arbitrates christ inheritance := ⟨Aquinas.Tertia.authority_over_a_human_end_includes_deeds_ordered_to_that_end P E christ inheritance overEnd concernsEnd jurisdiction grant order scope,refusal⟩

/-- III.59.4, arg. 2. Hebrews 2 distinguishes what has yet to be seen. The objection requires that visible submission already extend to every matter touching present authority. -/
theorem the_incomplete_visible_subjection_in_hebrews_would_limit_authority_if_possession_always_required_visible_execution
    {E : Type}
    (pending : E)
    (visiblySubject underAuthority : E → Prop)
    (hebrews : ¬ visiblySubject pending)
    (requirement : ∀ e, underAuthority e → visiblySubject e) :
    ¬ (∀ e, underAuthority e) := fun all => hebrews (requirement _ (all _))

/-- III.59.4, ad 2. Matthew 28 names all authority while Hebrews describes what is not yet visible. The distinction of present grant and eventual execution supplies a case subject to power even before the final execution occurs. -/
theorem a_universal_grant_of_power_can_precede_the_complete_execution_of_what_it_orders
    {E : Type}
    (pending : E)
    (underPower alreadyExecuted : E → Prop)
    (matthew : ∀ e, underPower e)
    (hebrews : ¬ alreadyExecuted pending) :
    (∃ e, underPower e ∧ ¬ alreadyExecuted e) ∧ ¬ (∀ e, underPower e → alreadyExecuted e) := ⟨⟨pending,matthew _,hebrews⟩,fun all => hebrews (all _ (matthew _))⟩

/-- III.59.4, arg. 3. Augustine’s account of providential judgments includes the period before the Incarnation. The objection assumes that an act attributable to Christ necessarily requires his historical humanity to have existed at that time. -/
theorem the_existence_of_judgments_before_the_incarnation_would_exclude_christs_agency_only_if_every_exercise_required_the_assumed_humanity
    {T : Type}
    (earlier : T)
    (divineJudgment humanityPresent byChrist : T → Prop)
    (augustine : divineJudgment earlier)
    (earlierTime : ¬ humanityPresent earlier)
    (restriction : ∀ t, byChrist t → humanityPresent t) :
    divineJudgment earlier ∧ ¬ byChrist earlier := ⟨augustine,fun h => earlierTime (restriction _ h)⟩

/-- III.59.4, ad 3. Aquinas assigns the earlier judgment to the Word and the humanity’s participation to personal union at the Incarnation. Therefore an exercise by the Word need not coincide with the period of human participation. -/
theorem judgment_by_the_word_before_the_incarnation_and_later_participation_by_the_assumed_soul_have_different_temporal_conditions
    {T : Type}
    (before after : T)
    (byWord byHumanParticipation : T → Prop)
    (earlier : byWord before)
    (beforeUnion : ¬ byHumanParticipation before)
    (assumption : byHumanParticipation after) :
    (∃ t, byWord t ∧ ¬ byHumanParticipation t) ∧ before ≠ after := ⟨⟨before,earlier,beforeUnion⟩,fun same => beforeUnion (same ▸ assumption)⟩

/-- III.59.4, s. c.. John 5:22 gives all judgment to the Son. The deduction applies that quantifier to a particular human case already falling under judgment. -/
theorem the_unrestricted_grant_in_john_five_includes_each_human_matter_that_falls_under_judgment
    {E : Type}
    (caseGiven : E)
    (judicial entrusted : E → Prop)
    (john : ∀ e, judicial e → entrusted e)
    (caseType : judicial caseGiven) :
    entrusted caseGiven := john _ caseType

/-- III.59.5, arg. 1. Lombard IV.44 c.7 brings the same two Lucan passages together. The paired examples support some present recompense. Inferring that a final judgment is redundant requires the additional premise that every question still open has already been settled. -/
theorem the_rich_man_and_the_thief_supply_instances_of_reward_and_punishment_before_the_general_resurrection
    {P : Type}
    (richMan thief : P)
    (departed pain aware joy beforeRising : P → Prop)
    (death : departed richMan)
    (torment : pain richMan)
    (conscious : ∀ p, pain p → aware p)
    (promise : joy thief)
    (paradise : ∀ p, joy p → aware p)
    (timing : beforeRising richMan ∧ beforeRising thief) :
    (beforeRising richMan ∧ pain richMan ∧ aware richMan) ∧ beforeRising thief ∧ joy thief ∧ aware thief := (Lombard.the_promise_to_the_thief_and_the_rich_mans_report_supply_two_cases_of_awareness_before_resurrection richMan thief departed pain aware joy beforeRising death torment conscious promise paradise timing).2

/-- III.59.5, ad 1. Aquinas reads 2 Corinthians 5 as allowing the separated saint already to see God. The later consequences of a human life can remain open. Applying the argument about incomplete effects distinguishes what has already been adjudged from what cannot yet receive a complete public assessment. -/
theorem the_souls_settled_condition_can_coexist_with_an_incomplete_public_assessment_of_the_effects_of_a_life
    {E : Type}
    (life : E)
    (soulSettled effectsPending complete finalEffects : E → Prop)
    (personal : soulSettled life)
    (laterEffects : effectsPending life)
    (limit : ∀ e, effectsPending e → ¬ complete e)
    (rule : ∀ e, finalEffects e → complete e) :
    soulSettled life ∧ ¬ finalEffects life := ⟨personal,Aquinas.Tertia.events_not_yet_complete_can_prevent_a_final_public_assessment_of_their_effects E life effectsPending complete finalEffects laterEffects limit rule⟩

/-- III.59.5, arg. 2. Aquinas calls his wording of Nahum an alternative reading. Under the prohibition against judging the same thing twice, a final assessment of the identical matter in the same respect would be excluded. -/
theorem a_ban_on_repeating_the_same_judgment_would_preclude_a_second_verdict_on_the_same_object_under_the_same_respect
    {R : Type}
    (deed : R)
    (alreadyJudged againSameRespect : R → Prop)
    (present : alreadyJudged deed)
    (nahum : ∀ r, alreadyJudged r → ¬ againSameRespect r) :
    ¬ againSameRespect deed := nahum _ present

/-- III.59.5, ad 2. The reply construes the prohibition as limited to the same respect. Taking a personal outcome and the subsequent historical effects as distinguishable aspects permits the two events to concern one person without repeating the same judgment. -/
theorem two_judgments_that_apply_to_one_person_can_differ_in_the_respect_considered
    {P R : Type}
    (person : P)
    (personal historical : R)
    (adjudged : P → R → Prop)
    (first : adjudged person personal)
    (final : adjudged person historical)
    (distinction : personal ≠ historical) :
    ∃ r s, r ≠ s ∧ adjudged person r ∧ adjudged person s := ⟨personal,historical,distinction,first,final⟩

/-- III.59.5, arg. 3. The objector infers that reward comes to the body through the soul, and takes the soul’s judgment as settling every relevant bodily condition. That last transfer is the added premise. -/
theorem the_bodys_instrumental_part_in_merit_would_make_a_later_assessment_redundant_if_its_condition_were_already_fully_settled
    {P : Type}
    (one : P)
    (soulSettled bodySettled : P → Prop)
    (immediate : soulSettled one)
    (transfer : ∀ p, soulSettled p → bodySettled p) :
    bodySettled one := transfer _ immediate

/-- III.59.5, ad 3. Aquinas distinguishes the separated soul’s fixed state from the body remaining subject to change until the end. That difference in temporal condition makes the inference from a present settlement for the soul to a complete settlement for the body invalid. -/
theorem the_bodys_continuing_mutability_breaks_the_transfer_from_the_state_of_the_separated_soul
    {P : Type}
    (one : P)
    (soulFixed bodyChanging bodyFinal : P → Prop)
    (soul : soulFixed one)
    (body : bodyChanging one)
    (criterion : ∀ p, bodyChanging p → ¬ bodyFinal p) :
    soulFixed one ∧ ¬ (∀ p, soulFixed p → bodyFinal p) := ⟨soul,fun all => criterion _ body (all _ soul)⟩

/-- III.59.5, s. c.. John 12:48 assigns judgment by the word to the last day. Together with the judgment already occurring and distinct times, this yields two temporal instances. -/
theorem johns_last_day_and_the_present_judgment_can_be_distinguished_by_their_time
    {T : Type}
    (now last : T)
    (judgesAt : T → Prop)
    (present : judgesAt now)
    (john : judgesAt last)
    (future : now ≠ last) :
    ∃ t u, t ≠ u ∧ judgesAt t ∧ judgesAt u := ⟨now,last,future,present,john⟩

/-- III.59.6, arg. 1. The objection concerns the original confirmation or fall of angels. It infers the exclusion of every later judgment by treating all later jurisdiction as a renewed determination of that original state. -/
theorem the_prior_settlement_of_the_angels_essential_outcome_would_exclude_a_later_judgment_if_every_later_judgment_reopened_that_outcome
    {P : Type}
    (angel : P)
    (essentialFixed judgedLater : P → Prop)
    (origin : essentialFixed angel)
    (exclusivity : ∀ p, essentialFixed p → ¬ judgedLater p) :
    ¬ judgedLater angel := exclusivity _ origin

/-- III.59.6, ad 1. The reply limits the earlier settlement to essential reward or punishment. Christ’s judgment of later ministries and incidental joys or sufferings concerns other matters. The same Christ can be named under these different respects. -/
theorem the_original_retribution_of_angels_can_remain_settled_while_their_ministry_has_a_later_judicial_order
    {P : Type}
    (christ : P)
    (judgesMinistry assignsOriginal : P → Prop)
    (ministry : judgesMinistry christ)
    (word : assignsOriginal christ) :
    ∃ p, judgesMinistry p ∧ assignsOriginal p := Aquinas.Tertia.judgment_of_angelic_ministry_and_original_angelic_retribution_have_different_respects P christ judgesMinistry assignsOriginal ministry word

/-- III.59.6, arg. 2. The objection cites the angels accompanying Christ in Matthew 25 and reads them as judging. Inferring immunity from judgment requires a categorical exclusion between judging and being subject to a higher standard. -/
theorem participation_in_judgment_would_exclude_being_judged_if_these_roles_were_absolutely_exclusive
    {P : Type}
    (angel : P)
    (judges judged : P → Prop)
    (ministry : judges angel)
    (exclusive : ∀ p, judges p → ¬ judged p) :
    ¬ judged angel := exclusive _ ministry

/-- III.59.6, ad 2. Aquinas follows Augustine in distinguishing judgment of inferior things from judgment of spiritual persons by truth itself. An angel can participate in the first and remain subject to the second. -/
theorem the_spiritual_judge_can_judge_other_matters_and_still_be_measured_by_truth
    {P : Type}
    (angel : P)
    (judgesLower measuredByTruth : P → Prop)
    (task : judgesLower angel)
    (creature : measuredByTruth angel) :
    ¬ (∀ p, judgesLower p → ¬ measuredByTruth p) := fun all => all _ task creature

/-- III.59.6, arg. 3. The objection reasons from authority over angels to authority over the lower creation and invokes Job against another governor. The argument requires the premise that any governor through a human nature would be a person other than the Lord. -/
theorem universal_providence_would_require_another_governor_only_if_judgment_through_christs_humanity_introduced_another_person
    {P : Type}
    (christ lord : P)
    (governs : P → Prop)
    (job : ∀ p, governs p → p = lord)
    (otherPerson : christ ≠ lord) :
    ¬ governs christ := fun h => otherPerson (job _ h)

/-- III.59.6, ad 3. The article closes the account of the Incarnation by invoking one and the same Lord, God and man. Placing created ministry under him introduces no new personal subject alongside the divine governor. This is the application needed to answer Job. -/
theorem government_through_christs_humanity_introduces_no_second_personal_governor_distinct_from_the_word
    {P : Type}
    (incarnate lord : P)
    (governs : P → Prop)
    (union : incarnate = lord)
    (providence : governs incarnate) :
    governs lord ∧ ¬ (incarnate ≠ lord ∧ governs incarnate) := ⟨union ▸ providence,fun h => h.1 union⟩

/-- III.59.6, s. c.. Aquinas cites Paul in 1 Corinthians 6:3. Under the premise that the saints’ delegated judgment proceeds from Christ’s authority, their participation entails authority in its source. -/
theorem pauls_promise_of_judgment_over_angels_entails_authority_in_the_one_from_whom_the_saints_receive_it
    {P : Type}
    (saint christ : P)
    (judgesAngels : P → Prop)
    (commissionedBy : P → P → Prop)
    (paul : judgesAngels saint)
    (delegation : commissionedBy saint christ)
    (source : ∀ a b, commissionedBy a b → judgesAngels a → judgesAngels b) :
    judgesAngels christ := source _ _ delegation paul

end Aquinas.TheScopeTimesAndRecipientsOfJudgment
