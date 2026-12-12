import Scholasticism.Lombard.GradesOfMinistryAndSimonyArguments
import Scholasticism.Aquinas.EpiscopalOffice
import Scholasticism.Aquinas.ThePastoralPromiseTheParishAndTheComparisonOfOfficesDisputed

namespace Aquinas.TheWorkOfOversightTheSummonsAndTheElectorsJudgmentDisputed

/-- II-II.185.1, arg. 1. First Timothy 3:1 praises a good work. The objection moves to a desire for the episcopate without qualification. The preceding distinction identifies a person who desires the work without desiring the rank, limiting the inference from the Pauline formulation. -/
theorem pauls_good_work_in_first_timothy_can_be_desired_without_desiring_every_advantage_of_the_office
    {P : Type}
    (wantsWork wantsRank wantsAll : P → Prop)
    (candidate : P)
    (service : wantsWork candidate)
    (modesty : ¬ wantsRank candidate)
    (incidence : ∀ p, wantsAll p → wantsRank p) :
    ∃ p, wantsWork p ∧ ¬ wantsAll p := Aquinas.EpiscopalOffice.desiring_pastoral_service_and_desiring_its_honor_have_different_objects wantsWork wantsRank wantsAll candidate service modesty incidence

/-- II-II.185.1, ad 1. Augustine interprets episcopate as a work of oversight and distinguishes seeking others’ good from desiring to stand above them. Lombard IV.24 c.15 identifies its object as the conduct and life of the people entrusted. A will to possess the rank and even receipt of the charge do not fulfill that work when the entrusted person’s care is neglected. -/
theorem augustines_reading_of_the_name_of_oversight_locates_pauls_praise_in_the_work_itself
    {P : Type}
    (bishop person : P)
    (entrusted owes watchesConduct watchesLife fulfills : P → P → Prop)
    (wantsRank : P → Prop)
    (commission : entrusted bishop person)
    (obligation : ∀ b p, entrusted b p → owes b p)
    (duties : ∀ b p, owes b p → (fulfills b p ↔ watchesConduct b p ∧ watchesLife b p))
    (selfExaltation : wantsRank bishop)
    (omission : ¬ watchesLife bishop person) :
    owes bishop person ∧ wantsRank bishop ∧ ¬ fulfills bishop person := by
  have oversight := Lombard.the_work_of_episcopal_oversight_concerns_the_conduct_and_life_of_people_entrusted_to_the_bishop bishop person entrusted owes watchesConduct watchesLife fulfills commission obligation duties
  exact ⟨oversight.1,selfExaltation,oversight.2.2 (Or.inr omission)⟩

/-- II-II.185.1, arg. 2. The objection transfers permission to seek religious formation to permission to seek the episcopal office because Aquinas has ranked that office higher. The comparison overlooks the difference between entering formation and undertaking to direct others. If the latter presupposes maturity, a beginner’s admission to the former does not establish fitness for the latter. -/
theorem a_higher_office_can_require_the_maturity_that_a_lower_state_is_meant_to_develop
    {P : Type}
    (mayLearn fitToGovern mature : P → Prop)
    (beginner : P)
    (entry : mayLearn beginner ∧ ¬ mature beginner)
    (prerequisite : ∀ p, fitToGovern p → mature p) :
    mayLearn beginner ∧ ¬ fitToGovern beginner := ⟨entry.1,fun h => entry.2 (prerequisite _ h)⟩

/-- II-II.185.1, ad 2. Aquinas compares Christ’s inquiry about Peter’s love with the invitation in Matthew 19:21 to one who desires to become perfect. A candidate’s legitimate desire to learn and a claim of present readiness to direct others can therefore diverge. -/
theorem the_invitation_to_become_perfect_differs_from_the_prerequisite_of_teaching_another
    {P : Type}
    (mayLearn fitToGovern mature : P → Prop)
    (beginner : P)
    (entry : mayLearn beginner ∧ ¬ mature beginner)
    (prerequisite : ∀ p, fitToGovern p → mature p) :
    mayLearn beginner ∧ ¬ fitToGovern beginner := a_higher_office_can_require_the_maturity_that_a_lower_state_is_meant_to_develop mayLearn fitToGovern mature beginner entry prerequisite

/-- II-II.185.1, arg. 3. The objector applies Proverbs 11:26 to a qualified person who has yet to undertake pastoral office. Being able to dispense and being charged with dispensing are distinct conditions. On the interpretation of the reply, absence of an assignment matters to the accusation of neglect. -/
theorem the_proverbs_image_of_withheld_grain_needs_an_assigned_responsibility_for_distribution
    {P : Type}
    (capable charged neglect : P → Prop)
    (scholar : P)
    (capacity : capable scholar ∧ ¬ charged scholar)
    (obligation : ∀ p, neglect p → charged p) :
    capable scholar ∧ ¬ neglect scholar := ⟨capacity.1,fun h => capacity.2 (obligation _ h)⟩

/-- II-II.185.1, ad 3. The reply distinguishes the duty already attached to office or imposed by a superior from capacity alone. Augustine’s distinction between a freely pursued study and a burden laid on a person marks the point at which the duty enters the comparison. -/
theorem a_person_able_to_teach_is_not_on_that_account_alone_guilty_of_withholding_the_entrusted_work
    {P : Type}
    (capable charged neglect : P → Prop)
    (scholar : P)
    (capacity : capable scholar ∧ ¬ charged scholar)
    (obligation : ∀ p, neglect p → charged p) :
    capable scholar ∧ ¬ neglect scholar := the_proverbs_image_of_withheld_grain_needs_an_assigned_responsibility_for_distribution capable charged neglect scholar capacity obligation

/-- II-II.185.1, arg. 4. Romans 15:4 encourages learning from Scripture. Gregory reads the purification in Isaiah 6 as a relevant circumstance preceding Isaiah’s offer to be sent. A person lacking that attested circumstance cannot claim the same example under a rule that requires it. -/
theorem isaiahs_particular_call_does_not_make_every_instance_of_self_nomination_an_equivalent_case
    {P : Type}
    (attested analogous : P → Prop)
    (isaiah candidate : P)
    (propheticCase : attested isaiah)
    (uncertainty : ¬ attested candidate)
    (comparison : ∀ p, analogous p → attested p) :
    isaiah ≠ candidate ∧ ¬ analogous candidate := ⟨fun eq => uncertainty (eq ▸ propheticCase),fun h => uncertainty (comparison _ h)⟩

/-- II-II.185.1, ad 4. The reply stresses the difficulty of knowing one’s own purification. The proof concerns the evidential condition for treating two cases as alike. It does not infer a universal prohibition from an absence of such evidence. -/
theorem the_cleansing_gregory_reads_in_isaiah_is_a_condition_of_the_analogy_to_a_candidate
    {P : Type}
    (attested analogous : P → Prop)
    (isaiah candidate : P)
    (propheticCase : attested isaiah)
    (uncertainty : ¬ attested candidate)
    (comparison : ∀ p, analogous p → attested p) :
    isaiah ≠ candidate ∧ ¬ analogous candidate := isaiahs_particular_call_does_not_make_every_instance_of_self_nomination_an_equivalent_case attested analogous isaiah candidate propheticCase uncertainty comparison

/-- II-II.185.1, s. c.. City of God XIX.19 allows proper administration while criticizing the desire for rank for its own sake. Thus an evaluation of what is done under authority and an evaluation of the motive for seeking authority can differ. -/
theorem augustines_distinction_between_holding_office_well_and_seeking_precedence_requires_two_assessments
    {A : Type}
    (justWork rankSeeking praised : A → Prop)
    (service ambition : A)
    (administration : justWork service)
    (aimsAtRank : rankSeeking ambition)
    (goodness : ∀ a, justWork a → praised a)
    (misuse : ∀ a, rankSeeking a → ¬ praised a) :
    praised service ∧ ¬ praised ambition ∧ service ≠ ambition := ⟨goodness _ administration,misuse _ aimsAtRank,fun eq => misuse _ aimsAtRank (eq ▸ goodness _ administration)⟩

/-- II-II.185.2, arg. 1. Gregory contrasts Isaiah’s readiness with Jeremiah’s attachment to contemplation. The question about the two lives already supplies a circumstance in which an imposed need changes the particular choice while the general ranking of ends remains. -/
theorem the_priority_of_contemplation_in_itself_does_not_establish_a_right_to_refuse_every_call_to_pastoral_service
    {L C : Type}
    (higher : L → L → Prop)
    (preferIn : C → L → L → Prop)
    (contemplation care : L)
    (needOfChurch : C)
    (higherEnd : higher contemplation care)
    (commonGood : preferIn needOfChurch care contemplation)
    (asymmetric : ∀ c a d, preferIn c a d → ¬ preferIn c d a) :
    higher contemplation care ∧ ¬ (∀ c, preferIn c contemplation care) := Aquinas.TheTwoSistersTheMeasureOfMeritAndTheOrderOfLearningDisputed.a_transfer_to_urgent_ministry_can_reverse_the_practical_choice_even_if_contemplation_has_priority_in_itself higher preferIn contemplation care needOfChurch higherEnd commonGood asymmetric

/-- II-II.185.2, ad 1. The reply appeals to Augustine on both the common need and the continued delight in truth. On the earlier reading of City of God XIX.19 the newly accepted burden expands the course of activities without requiring that its earlier contemplative activity be abandoned. -/
theorem accepting_an_imposed_pastoral_need_can_add_the_care_of_others_while_preserving_contemplation
    {A : Type}
    (before after : A → Prop)
    (contemplation ministry : A)
    (study : before contemplation ∧ ¬ before ministry)
    (retained : ∀ a, before a → after a)
    (office : after ministry) :
    after contemplation ∧ after ministry ∧ ¬ (∀ a, after a → before a) := Aquinas.TheTwoSistersTheMeasureOfMeritAndTheOrderOfLearningDisputed.augustines_imposed_burden_adds_a_ministry_to_a_life_that_retains_time_for_truth before after contemplation ministry study retained office

/-- II-II.185.2, arg. 2. Gregory’s caution about the difficulty of knowing one’s own purification is used against accepting any appointment. Mere uncertainty is weaker than the knowledge of a disqualification that would make acceptance unlawful. Aquinas then examines what can be done if such an impediment actually exists. -/
theorem certainty_of_a_disqualifying_fault_and_merely_doubting_ones_fitness_are_different_grounds_for_refusing
    {P : Type}
    (doubts knownBar refusalOnBar : P → Prop)
    (candidate : P)
    (uncertain : doubts candidate ∧ ¬ knownBar candidate)
    (ground : ∀ p, refusalOnBar p → knownBar p) :
    doubts candidate ∧ ¬ refusalOnBar candidate := ⟨uncertain.1,fun h => uncertain.2 (ground _ h)⟩

/-- II-II.185.2, ad 2. The reply distinguishes an impediment the candidate can remove, one the superior can remove upon disclosure, and one outside either person’s authority. Moses in Exodus 4 illustrates assistance given. In the last case no obedience is owed while the impediment renders acceptance unlawful. -/
theorem a_command_cannot_oblige_acceptance_while_an_impediment_outside_the_authoritys_power_to_remove_still_makes_it_unlawful
    {C : Type}
    (dispensed blocks lawful owed : C → Prop)
    (fixedCase clearedCase : C)
    (fixed : blocks fixedCase ∧ ¬ dispensed fixedCase)
    (released : dispensed clearedCase)
    (ruleOfBar : ∀ c, blocks c → ¬ dispensed c → ¬ lawful c)
    (noUnlawfulObedience : ∀ c, owed c → lawful c) :
    ¬ owed fixedCase ∧ fixedCase ≠ clearedCase := ⟨fun h => ruleOfBar _ fixed.1 fixed.2 (noUnlawfulObedience _ h),fun eq => fixed.2 (eq ▸ released)⟩

/-- II-II.185.2, arg. 3. An anecdote about Mark and the practice of vows are adduced to support a general refusal. The qualifications of a particular case do not follow from its occurrence alone. This reading addresses the logical scope of the purported example and the identity of what the promise undertakes. -/
theorem an_exemplary_report_of_declining_an_office_cannot_by_itself_authorize_every_promise_of_absolute_refusal
    {P : Type}
    (declined absolutelyPermitted : P → Prop)
    (reported otherCase : P)
    (exampleCase : declined reported)
    (limitOfRule : declined otherCase ∧ ¬ absolutelyPermitted otherCase) :
    (∃ p, declined p) ∧ ¬ (∀ p, declined p → absolutelyPermitted p) := ⟨⟨reported,exampleCase⟩,fun all => limitOfRule.2 (all _ limitOfRule.1)⟩

/-- II-II.185.2, ad 3. The reply distinguishes two intentions in a vow. The person may undertake to avoid voluntarily pursuing rank while remaining prepared to accept if obedience requires it. A vow to refuse even then would conflict with the obligation. The historical report is no premise of this distinction. -/
theorem a_vow_against_seeking_rank_can_reserve_the_case_of_an_obligation_imposed_by_a_superior
    {C : Type}
    (summoned refusing observes : C → Prop)
    (necessary voluntary : C)
    (obedience : summoned necessary)
    (lawful : ∀ c, summoned c → observes c → ¬ refusing c)
    (restraint : observes necessary ∧ refusing voluntary) :
    ¬ refusing necessary ∧ refusing voluntary ∧ necessary ≠ voluntary := ⟨lawful _ obedience restraint.1,restraint.2,fun eq => lawful _ obedience restraint.1 (eq ▸ restraint.2)⟩

/-- II-II.185.2, s. c.. Augustine’s Letter 48.2 asks monks to guard against both pride and indolence when called to assist a community. Applying the rule for a legitimate and useful summons yields a duty to accept that is compatible with freedom from self-seeking. -/
theorem augustines_letter_to_eudoxius_can_require_acceptance_of_a_public_need_without_commending_the_desire_for_elevation
    {P : Type}
    (summoned useful duty ambitious : P → Prop)
    (candidate : P)
    (appointment : summoned candidate)
    (benefit : useful candidate)
    (humility : ¬ ambitious candidate)
    (service : ∀ p, summoned p → useful p → duty p) :
    duty candidate ∧ ¬ ambitious candidate := Aquinas.EpiscopalOffice.a_duty_to_accept_can_arise_from_anothers_authorized_command summoned useful duty ambitious candidate appointment benefit humility service

/-- II-II.185.3, arg. 1. John 21 asks Peter whether he loves more than these. In his reply Peter affirms his love without a comparison with the other disciples. A positive answer about his love contains less than a claim to be better than every other candidate. -/
theorem peters_answer_to_christ_can_attest_his_love_without_ascribing_a_comparative_rank_to_himself
    {P : Type}
    (loves : P → Prop)
    (greater : P → P → Prop)
    (peter other : P)
    (avowal : loves peter)
    (noComparison : ¬ greater peter other) :
    loves peter ∧ ¬ (∀ p, greater peter p) := ⟨avowal,fun all => noComparison (all _)⟩

/-- II-II.185.3, ad 1. Aquinas takes Peter’s aptitude to govern as already known before the question about love. Preference for a candidate outstanding in love, given other requisite qualifications, differs from preferring a candidate who lacks those qualifications. -/
theorem the_weight_given_to_love_in_peters_case_presupposes_the_other_fitness_known_to_christ
    {P : Type}
    (fitToGovern eminent eligible : P → Prop)
    (peter other : P)
    (peterCase : fitToGovern peter ∧ eminent peter)
    (otherCase : eminent other ∧ ¬ fitToGovern other)
    (ruleOfElection : ∀ p, eligible p ↔ fitToGovern p ∧ eminent p) :
    eligible peter ∧ ¬ eligible other := ⟨(ruleOfElection _).mpr peterCase,fun h => otherCase.2 ((ruleOfElection _).mp h).1⟩

/-- II-II.185.3, arg. 2. The statement attributed to Symmachus requires distinguished learning and holiness in a person of high dignity. The objector transfers an obligation of the officeholder to a comparison of candidates before election. The formal example separates the two times. -/
theorem symmachuss_demand_that_the_holder_excel_does_not_require_preexisting_superiority_at_every_earlier_time
    {T : Type}
    (obligated excels : T → Prop)
    (election earlier : T)
    (obligation : obligated election)
    (former : ¬ excels earlier)
    (orderOfTime : election ≠ earlier) :
    obligated election ∧ ¬ (∀ t u, obligated t → t ≠ u → excels u) := ⟨obligation,fun all => former (all _ _ obligation orderOfTime)⟩

/-- II-II.185.3, ad 2. Aquinas reads the passage as a standard for the effort and example of the person now governing. A present duty to strive can begin at appointment and can be consistent with the absence of earlier comparative excellence. -/
theorem the_work_expected_of_the_bishop_after_election_need_not_be_a_ranking_of_all_candidates_before_election
    {T : Type}
    (obligated excels : T → Prop)
    (election earlier : T)
    (obligation : obligated election)
    (former : ¬ excels earlier)
    (orderOfTime : election ≠ earlier) :
    obligated election ∧ ¬ (∀ t u, obligated t → t ≠ u → excels u) := symmachuss_demand_that_the_holder_excel_does_not_require_preexisting_superiority_at_every_earlier_time obligated excels election earlier obligation former orderOfTime

/-- II-II.185.3, arg. 3. The natural analogy assumes that the higher principle is by its very nature also more apt to govern. The earlier electoral argument admits two candidates ordered differently by holiness and fitness for this church. That gives a counterexample to transferring the natural ordering unchanged. -/
theorem the_hierarchy_of_natural_agents_does_not_impose_a_single_order_on_pastoral_gifts_and_personal_holiness
    {P : Type}
    (holier fitter : P → P → Prop)
    (first second : P)
    (holiness : holier first second)
    (task : fitter second first)
    (asymmetry : ∀ p q, fitter p q → ¬ fitter q p) :
    ¬ (∀ p q, holier p q → fitter p q) := Aquinas.EpiscopalOffice.fitness_for_a_particular_church_need_not_follow_the_order_of_absolute_holiness holier fitter first second holiness task asymmetry

/-- II-II.185.3, ad 3. Aquinas uses the diversity of graces and ministries in First Corinthians 12 to distinguish what best serves an office from personal sanctity. The proof assumes differing assessments in the specified case and the asymmetry of the fitness comparison. -/
theorem the_diversity_of_ministries_allows_the_person_better_suited_to_this_church_to_differ_from_the_holier_person
    {P : Type}
    (holier fitter : P → P → Prop)
    (first second : P)
    (holiness : holier first second)
    (task : fitter second first)
    (asymmetry : ∀ p q, fitter p q → ¬ fitter q p) :
    ¬ (∀ p q, holier p q → fitter p q) := the_hierarchy_of_natural_agents_does_not_impose_a_single_order_on_pastoral_gifts_and_personal_holiness holier fitter first second holiness task asymmetry

/-- II-II.185.3, s. c.. The counterargument distinguishes choosing a suitable good candidate from always choosing whoever is better in personal virtue. A candidate sufficiently good and locally well suited can be eligible while someone else excels in another respect. -/
theorem the_decretals_permission_to_choose_a_good_person_does_not_relieve_the_elector_of_considering_the_churchs_good
    {P : Type}
    (good fit eligible spirituallyBetter : P → Prop)
    (candidate other : P)
    (suitableHere : good candidate ∧ fit candidate)
    (otherVirtue : spirituallyBetter other)
    (threshold : ∀ p, good p → fit p → eligible p) :
    eligible candidate ∧ spirituallyBetter other := ⟨threshold _ suitableHere.1 suitableHere.2,otherVirtue⟩

/-- II-II.185.4, arg. 1. The objection compares return to religious life with looking back from the plow. For a person whose charge actually remains binding the desire for quiet does not give permission to abandon it. The conditional leaves open the article’s separate case of an impediment to benefiting the flock. -/
theorem lukes_plow_image_applies_to_the_pastor_who_wants_to_abandon_a_charge_that_still_binds
    {P : Type}
    (wishesQuiet bound mayLeave : P → Prop)
    (pastor : P)
    (wish : wishesQuiet pastor)
    (charge : bound pastor)
    (condition : ∀ p, mayLeave p → ¬ bound p) :
    ∃ p, wishesQuiet p ∧ ¬ mayLeave p := Aquinas.EpiscopalOffice.desire_for_contemplative_quiet_does_not_cancel_a_binding_pastoral_charge wishesQuiet bound mayLeave pastor wish charge condition

/-- II-II.185.4, ad 1. The reply distinguishes serving the good of others from attending solely to one’s own good. It limits this application to the person still able to discharge the obligation. Aquinas also considers a person who can no longer benefit the community. -/
theorem a_wish_for_quiet_does_not_release_the_bishop_who_can_still_fulfill_the_charge
    {P : Type}
    (wishesQuiet bound mayLeave : P → Prop)
    (pastor : P)
    (wish : wishesQuiet pastor)
    (charge : bound pastor)
    (condition : ∀ p, mayLeave p → ¬ bound p) :
    ∃ p, wishesQuiet p ∧ ¬ mayLeave p := lukes_plow_image_applies_to_the_pastor_who_wants_to_abandon_a_charge_that_still_binds wishesQuiet bound mayLeave pastor wish charge condition

/-- II-II.185.4, arg. 2. A stone’s natural course supplies the objector with a single direction. Appointments and releases can differ in conditions and times. A return permitted after a condition changes need not reverse the first movement under the same condition. -/
theorem the_direction_of_a_natural_motion_cannot_by_itself_forbid_a_return_under_changed_conditions
    {T : Type}
    (barred allowed : T → Prop)
    (first later : T)
    (initial : barred first)
    (cleared : allowed later)
    (exclusion : ∀ t, allowed t → ¬ barred t) :
    first ≠ later ∧ ¬ barred later := ⟨fun eq => exclusion _ cleared (eq ▸ initial),exclusion _ cleared⟩

/-- II-II.185.4, ad 2. The reply distinguishes an impediment that later ceases from a judicial deposition for fault. A return can be possible in the former case while the cited canon bars it in the latter. Its application depends on the ground of the earlier change. -/
theorem a_temporary_impediment_removed_and_a_deposition_for_fault_do_not_have_the_same_effect_on_return_to_office
    {C : Type}
    (recovered deposed eligible : C → Prop)
    (illness faultCase : C)
    (restored : recovered illness)
    (sentence : deposed faultCase)
    (restoration : ∀ c, recovered c → eligible c)
    (bar : ∀ c, deposed c → ¬ eligible c) :
    eligible illness ∧ ¬ eligible faultCase ∧ illness ≠ faultCase := ⟨restoration _ restored,bar _ sentence,fun eq => bar _ sentence (eq ▸ restoration _ restored)⟩

/-- II-II.185.4, arg. 3. The objection infers that the power would be useless if the bishop lawfully relinquished the cure. A persisting power can be blocked from action on a given occasion. Its nonexercise then leaves the existence of the power intact. -/
theorem the_permanence_of_a_consecrated_capacity_does_not_entail_its_continuous_exercise
    {T : Type}
    (capacity exercise impeded : T → Prop)
    (now : T)
    (consecration : capacity now)
    (obstacle : impeded now)
    (restriction : ∀ t, impeded t → ¬ exercise t) :
    capacity now ∧ ¬ (∀ t, capacity t → exercise t) := ⟨consecration,fun h => restriction _ obstacle (h _ consecration)⟩

/-- II-II.185.4, ad 3. Aquinas compares episcopal capacity with sight when an illness prevents its exercise. The conditional result distinguishes the presence of the faculty, the obstacle, and actual exercise. Only the last is excluded under the stated conditions. -/
theorem a_present_impediment_to_operation_can_leave_the_relevant_power_in_place
    {P : Type}
    (able blocked sees : P → Prop)
    (observer : P)
    (faculty : able observer ∧ blocked observer)
    (interruption : ∀ p, blocked p → ¬ sees p) :
    ∃ p, able p ∧ ¬ sees p := ⟨observer,faculty.1,interruption _ faculty.2⟩

/-- II-II.185.4, s. c.. The canon Quidam supplies a case in which a requested resignation can be required. Together with the premise that no one is obligated to do what is unlawful in itself, it refutes the proposed absolute prohibition. The result concerns the described case under the canonical premise. -/
theorem the_cited_canon_on_required_cession_supplies_an_exception_to_an_absolute_ban_on_relinquishing_care
    {C : Type}
    (required unlawful : C → Prop)
    (petition : C)
    (canonical : required petition)
    (lawfulDuty : ∀ c, required c → ¬ unlawful c) :
    ¬ (∀ c, unlawful c) := fun all => lawfulDuty _ canonical (all _)

end Aquinas.TheWorkOfOversightTheSummonsAndTheElectorsJudgmentDisputed
