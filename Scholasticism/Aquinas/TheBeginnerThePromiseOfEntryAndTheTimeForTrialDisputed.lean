import Scholasticism.Aquinas.EntranceAndCommitment
import Scholasticism.Aquinas.StudyTheCommunicationOfTruthCommonPossessionsAndSolitudeDisputed

namespace Aquinas.TheBeginnerThePromiseOfEntryAndTheTimeForTrialDisputed

/-- II-II.189.1, arg. 1. The objector universalizes the young man’s report of keeping the commandments in Matthew 19. Aquinas compares him with Matthew the tax collector and distinguishes the ordinary from perfect observance of love. The invitation to both defeats an inference to one prior history. -/
theorem the_young_man_and_matthew_give_different_responses_to_the_invitations_from_which_the_objector_would_derive_one_prerequisite
    {P : Type}
    (called follows : P → Prop)
    (youngMan matthew : P)
    (account : called youngMan ∧ ¬ follows youngMan)
    (taxCollector : called matthew ∧ follows matthew) :
    (∃ p, called p ∧ follows p) ∧ ¬ (∀ p, called p → follows p) := ⟨⟨_,taxCollector⟩,fun all => account.2 (all _ account.1)⟩

/-- II-II.189.1, ad 1. Jerome questions the completeness of the young man’s claim while Origen stresses the difference between keeping the precept and attaining its perfection. The proof is confined to the additional comparison with Matthew’s response. -/
theorem the_example_of_the_tax_collector_who_follows_and_the_young_man_who_leaves_limits_the_inference_from_prior_conduct
    {P : Type}
    (called follows : P → Prop)
    (youngMan matthew : P)
    (account : called youngMan ∧ ¬ follows youngMan)
    (taxCollector : called matthew ∧ follows matthew) :
    (∃ p, called p ∧ follows p) ∧ ¬ (∀ p, called p → follows p) := the_young_man_and_matthew_give_different_responses_to_the_invitations_from_which_the_objector_would_derive_one_prerequisite called follows youngMan matthew account taxCollector

/-- II-II.189.1, arg. 2. Gregory’s maxim on beginning with small things concerns a person’s progress. Aquinas distinguishes growth within one life, the order of different states, and comparison between persons. Benedict’s early accomplishments furnish the last distinction. -/
theorem progress_within_one_persons_state_does_not_require_every_entrant_to_begin_at_the_level_another_person_once_had
    (firstBeginning firstLater secondBeginning secondLater : Nat)
    (firstGrowth : firstBeginning < firstLater)
    (secondGrowth : secondBeginning < secondLater)
    (difference : secondLater < firstBeginning) :
    secondBeginning < firstLater ∧ ¬ (firstBeginning ≤ secondLater) := ⟨Nat.lt_trans (Nat.lt_trans secondGrowth difference) firstGrowth, Nat.not_le_of_gt difference⟩

/-- II-II.189.1, ad 2. A numerical example allows one person’s beginning to exceed another’s later achievement while both advance in their own histories. Thus the maxim about personal progress cannot establish a single admission sequence. -/
theorem two_persons_can_both_progress_while_one_begins_beyond_the_level_the_other_reaches
    (firstBeginning firstLater secondBeginning secondLater : Nat)
    (firstGrowth : firstBeginning < firstLater)
    (secondGrowth : secondBeginning < secondLater)
    (difference : secondLater < firstBeginning) :
    secondBeginning < firstLater ∧ ¬ (firstBeginning ≤ secondLater) := progress_within_one_persons_state_does_not_require_every_entrant_to_begin_at_the_level_another_person_once_had firstBeginning firstLater secondBeginning secondLater firstGrowth secondGrowth difference

/-- II-II.189.1, arg. 3. Gregory’s comparison of walls ready to bear the roof is adduced for conferring orders on a prepared person. The reply distinguishes conferring that responsibility from training a beginner who has yet to attain the preparation. -/
theorem the_requirement_of_prior_formation_for_orders_does_not_transfer_to_an_institution_whose_purpose_is_to_give_formation
    {P : Type}
    (formed officeEligible entersTraining : P → Prop)
    (novice : P)
    (beginner : ¬ formed novice)
    (school : entersTraining novice)
    (office : ∀ p, officeEligible p → formed p) :
    entersTraining novice ∧ ¬ officeEligible novice := ⟨school,fun h => beginner (office _ h)⟩

/-- II-II.189.1, ad 3. If eligibility for a particular office requires formation, a novice lacking it is ineligible for that office. This is consistent with admission to the course of formation itself. -/
theorem the_novice_may_enter_training_before_being_ready_for_an_office_that_presupposes_training
    {P : Type}
    (formed officeEligible entersTraining : P → Prop)
    (novice : P)
    (beginner : ¬ formed novice)
    (school : entersTraining novice)
    (office : ∀ p, officeEligible p → formed p) :
    entersTraining novice ∧ ¬ officeEligible novice := the_requirement_of_prior_formation_for_orders_does_not_transfer_to_an_institution_whose_purpose_is_to_give_formation formed officeEligible entersTraining novice beginner school office

/-- II-II.189.1, arg. 4. The gloss on the weaned child describes a pedagogical order. Aquinas reads it as an order of teaching and distinguishes imposing a difficult practice from a willing response to the Spirit. An absence of authority to compel does not by itself foreclose a freely chosen work. -/
theorem an_order_from_elementary_to_difficult_instruction_does_not_make_all_voluntary_undertakings_by_the_beginner_premature
    {A : Type}
    (prematureToImpose freelyChosen mayUndertake : A → Prop)
    (undertaking : A)
    (teaching : prematureToImpose undertaking)
    (willingness : freelyChosen undertaking)
    (grace : ∀ a, freelyChosen a → mayUndertake a) :
    prematureToImpose undertaking ∧ mayUndertake undertaking := ⟨teaching,grace _ willingness⟩

/-- II-II.189.1, ad 4. The gloss moves from the incarnate Word as milk to the Word in the beginning as stronger food. The checked distinction concerns the extension from that pedagogy to the timing of every individual voluntary response. -/
theorem a_pedagogical_limit_on_imposing_a_practice_can_coexist_with_a_willing_response_to_the_spirits_prompting
    {A : Type}
    (prematureToImpose freelyChosen mayUndertake : A → Prop)
    (undertaking : A)
    (teaching : prematureToImpose undertaking)
    (willingness : freelyChosen undertaking)
    (grace : ∀ a, freelyChosen a → mayUndertake a) :
    prematureToImpose undertaking ∧ mayUndertake undertaking := an_order_from_elementary_to_difficult_instruction_does_not_make_all_voluntary_undertakings_by_the_beginner_premature prematureToImpose freelyChosen mayUndertake undertaking teaching willingness grace

/-- II-II.189.1, arg. 5. The objector argues from the greater generality of the commandments. Aquinas distinguishes the end that precedes the counsels in intention from attainment of that end in time. A counsel may already be in practice while its intended perfection remains future. -/
theorem a_condition_prior_in_intention_can_be_attained_later_in_time_than_an_exercise_ordered_to_it
    {T : Type}
    (intends attained trains : T → Prop)
    (beginning completion : T)
    (early : intends beginning ∧ trains beginning ∧ ¬ attained beginning)
    (endPoint : attained completion) :
    (∃ t, intends t ∧ trains t ∧ ¬ attained t) ∧ (∃ t, attained t) ∧ ¬ (∀ t, trains t → attained t) := ⟨⟨_,early⟩,⟨_,endPoint⟩,fun all => early.2.2 (all _ early.2.1)⟩

/-- II-II.189.1, ad 5. The proof represents intention at the start and later fulfillment. A chronological prerequisite for attainment does not follow from specification of the intended end. -/
theorem the_end_intended_in_obeying_the_counsels_can_be_attained_after_that_training_has_begun
    {T : Type}
    (intends attained trains : T → Prop)
    (beginning completion : T)
    (early : intends beginning ∧ trains beginning ∧ ¬ attained beginning)
    (endPoint : attained completion) :
    (∃ t, intends t ∧ trains t ∧ ¬ attained t) ∧ (∃ t, attained t) ∧ ¬ (∀ t, trains t → attained t) := a_condition_prior_in_intention_can_be_attained_later_in_time_than_an_exercise_ordered_to_it intends attained trains beginning completion early endPoint

/-- II-II.189.1, s. c.. Luke 5 describes the tax collector leaving everything and following Christ. On Aquinas’s characterization of his prior condition, this gives an entrant called before the proposed previous exercise. That historical characterization is an explicit premise. -/
theorem matthews_call_in_luke_supplies_a_counterexample_to_requiring_previous_practice_as_a_condition_of_every_call
    {P : Type}
    (previouslyPracticed called follows : P → Prop)
    (matthew : P)
    (publican : ¬ previouslyPracticed matthew)
    (call : called matthew)
    (response : follows matthew) :
    (∃ p, called p ∧ follows p) ∧ ¬ (∀ p, called p → previouslyPracticed p) := ⟨⟨_,call,response⟩,fun all => publican (all _ call)⟩

/-- II-II.189.2, arg. 1. The objection invokes Benedict and Innocent IV concerning the year before profession. Aquinas distinguishes solemn profession, which constitutes the status, and a simple promise to enter. A rule whose necessary subject is profession does not bind the earlier promise merely on that ground. -/
theorem a_year_of_probation_required_for_solemn_profession_does_not_apply_by_that_rule_to_every_earlier_promise_of_entry
    {V : Type}
    (solemn bindsEntry requiresYear : V → Prop)
    (simple : V)
    (entry : bindsEntry simple)
    (kind : ¬ solemn simple)
    (scope : ∀ v, requiresYear v → solemn v) :
    bindsEntry simple ∧ ¬ requiresYear simple := ⟨entry,fun h => kind (scope _ h)⟩

/-- II-II.189.2, ad 1. A person may bind themselves to enter while remaining outside the solemnly professed state. This preserves the probation required for the later transition. -/
theorem the_earlier_simple_vow_can_bind_a_person_to_enter_without_constituting_the_profession_for_which_probation_is_required
    {V : Type}
    (solemn bindsEntry requiresYear : V → Prop)
    (simple : V)
    (entry : bindsEntry simple)
    (kind : ¬ solemn simple)
    (scope : ∀ v, requiresYear v → solemn v) :
    bindsEntry simple ∧ ¬ requiresYear simple := a_year_of_probation_required_for_solemn_profession_does_not_apply_by_that_rule_to_every_earlier_promise_of_entry solemn bindsEntry requiresYear simple entry kind scope

/-- II-II.189.2, arg. 2. Gregory requires free persuasion in the case of conversion. The objection treats the obligation of fulfillment as absolute force. The earlier analysis of a voluntarily assumed bond supplies an instance in which the later obligation remains voluntary. -/
theorem gregorys_rejection_of_forced_conversion_does_not_identify_a_freely_assumed_bond_with_coercion
    {A : Type}
    (freelyBound pleased voluntary coerced : A → Prop)
    (entry : A)
    (vow : freelyBound entry)
    (difficulty : ¬ pleased entry)
    (willing : ∀ a, freelyBound a → voluntary a)
    (force : ∀ a, coerced a → ¬ voluntary a) :
    voluntary entry ∧ ¬ pleased entry ∧ ¬ coerced entry := Aquinas.ContinenceObedienceTheVowAndTheWholeOfferingDisputed.a_freely_chosen_obligation_can_move_a_person_to_an_act_which_considered_alone_the_person_dislikes freelyBound pleased voluntary coerced entry vow difficulty willing force

/-- II-II.189.2, ad 2. Aquinas construes the necessity as relative to an end and cites Augustine to Armentarius and Paulina. The conclusion used here excludes coercion in a freely assumed obligation despite a later immediate preference. -/
theorem the_necessity_following_a_free_promise_differs_from_the_compulsion_excluded_in_gregorys_instruction
    {A : Type}
    (freelyBound pleased voluntary coerced : A → Prop)
    (entry : A)
    (vow : freelyBound entry)
    (difficulty : ¬ pleased entry)
    (willing : ∀ a, freelyBound a → voluntary a)
    (force : ∀ a, coerced a → ¬ voluntary a) :
    voluntary entry ∧ ¬ pleased entry ∧ ¬ coerced entry := gregorys_rejection_of_forced_conversion_does_not_identify_a_freely_assumed_bond_with_coercion freelyBound pleased voluntary coerced entry vow difficulty willing force

/-- II-II.189.2, arg. 3. The analogy from an uncovered pit in Exodus assumes that the vow itself gives occasion for a fall. Aquinas distinguishes the undertaking’s strengthening of choice from the subsequent agent’s failure, comparing a fault after baptism. -/
theorem a_more_serious_lapse_after_breaking_a_commitment_does_not_make_the_commitment_itself_a_cause_of_the_lapse
    {A : Type}
    (followsBond intrinsicCause graverBreach : A → Prop)
    (failure : A)
    (sequence : followsBond failure ∧ graverBreach failure)
    (direction : ¬ intrinsicCause failure) :
    graverBreach failure ∧ ¬ (∀ a, followsBond a → intrinsicCause a) := ⟨sequence.2,fun all => direction (all _ sequence.1)⟩

/-- II-II.189.2, ad 3. The proof distinguishes an event following a commitment from that commitment’s intrinsic tendency to cause it. Thus the heightened seriousness of an actual breach cannot by itself establish the premise required by the analogy. -/
theorem the_comparison_with_a_fault_after_baptism_distinguishes_a_later_breach_from_the_direction_of_the_undertaking
    {A : Type}
    (followsBond intrinsicCause graverBreach : A → Prop)
    (failure : A)
    (sequence : followsBond failure ∧ graverBreach failure)
    (direction : ¬ intrinsicCause failure) :
    graverBreach failure ∧ ¬ (∀ a, followsBond a → intrinsicCause a) := a_more_serious_lapse_after_breaking_a_commitment_does_not_make_the_commitment_itself_a_cause_of_the_lapse followsBond intrinsicCause graverBreach failure sequence direction

/-- II-II.189.2, s. c.. The Psalm’s plural invitation is applied by the gloss to individual vows such as chastity. From the interpretive premise that Scripture commends the specified practice, and the evaluative premise used by Aquinas, one obtains a particular fitting undertaking. -/
theorem the_psalm_glosses_individual_vows_to_specify_an_object_of_the_invitation_to_vow
    {V : Type}
    (individual invited fitting : V → Prop)
    (vow : V)
    (gloss : individual vow ∧ invited vow)
    (recommendation : ∀ v, invited v → fitting v) :
    ∃ v, individual v ∧ fitting v := ⟨_,gloss.1,recommendation _ gloss.2⟩

/-- II-II.189.3, arg. 1. Gratian’s Consaldus recovered from illness and retained the church benefice after making a promise. The objection extends that external decision to conscience. The earlier objection about civil enforceability shows precisely the additional premise which that inference needs. -/
theorem consalduss_return_to_his_benefice_proves_absence_of_any_duty_only_if_every_duty_can_be_enforced_in_that_forum
    {A : Type}
    (enforceable owed : A → Prop)
    (promise : A)
    (judgment : ¬ enforceable promise)
    (bridge : ∀ a, owed a → enforceable a) :
    ¬ owed promise := Aquinas.DeliberationPromiseAndTheScopeOfAVowDisputed.the_objection_from_human_promises_equates_lack_of_a_civil_action_with_absence_of_any_obligation enforceable owed promise judgment bridge

/-- II-II.189.3, ad 1. The reply distinguishes the simple vow of Consaldus from solemn profession. It then cites the counsel to the bishop of Grenoble as a case belonging to the forum of conscience. The proof keeps those two forums distinct. -/
theorem a_simple_vow_can_leave_priestly_possession_of_a_benefice_undisturbed_in_court_while_fidelity_is_owed_in_conscience
    {A : Type}
    (simple enforceable owed : A → Prop)
    (promise : A)
    (form : simple promise)
    (jurisdiction : ∀ a, simple a → ¬ enforceable a)
    (fidelity : owed promise) :
    owed promise ∧ ¬ enforceable promise ∧ ¬ (∀ a, owed a → enforceable a) := ⟨fidelity,jurisdiction _ form,fun all => jurisdiction _ form (all _ fidelity)⟩

/-- II-II.189.3, arg. 2. Entry requires assent from the receiving community. Aquinas distinguishes the promise to seek admission so far as possible from the community’s independent power to receive. A general undertaking and one restricted to a named community differ if that community declines. -/
theorem an_intention_specifying_only_one_community_sets_a_different_scope_from_a_general_intention_to_enter
    {C : Type}
    (withinGeneral withinNamed : C → Prop)
    (first other : C)
    (named : withinNamed first)
    (alternative : withinGeneral other ∧ ¬ withinNamed other) :
    (∃ c, withinNamed c) ∧ (∃ c, withinGeneral c ∧ ¬ withinNamed c) := ⟨⟨_,named⟩,⟨_,alternative⟩⟩

/-- II-II.189.3, ad 2. The reply requires trying another house only under the intention broad enough to include it. A request for admission may be within the promiser’s own power even when guaranteed acceptance is not. -/
theorem after_refusal_by_one_house_the_available_alternative_falls_within_a_general_vow_but_can_lie_outside_a_specific_vow
    {C : Type}
    (withinGeneral withinNamed : C → Prop)
    (first other : C)
    (named : withinNamed first)
    (alternative : withinGeneral other ∧ ¬ withinNamed other) :
    (∃ c, withinNamed c) ∧ (∃ c, withinGeneral c ∧ ¬ withinNamed c) := an_intention_specifying_only_one_community_sets_a_different_scope_from_a_general_intention_to_enter withinGeneral withinNamed first other named alternative

/-- II-II.189.3, arg. 3. The objection appeals to remission connected with a pilgrimage vow. Aquinas cites Alexander III on commutation from temporary service to a perpetual religious observance. His further comparison of progress in good need not presuppose certainty of remission of every penalty. -/
theorem the_religious_and_pilgrimage_vows_are_compared_as_perpetual_and_temporary_undertakings
    {A : Type}
    (perpetual temporary promotesGood remissionShown : A → Prop)
    (profession journey : A)
    (stable : perpetual profession ∧ promotesGood profession)
    (term : temporary journey)
    (qualification : ¬ remissionShown profession) :
    perpetual profession ∧ temporary journey ∧ promotesGood profession ∧ ¬ (∀ a, promotesGood a → remissionShown a) := ⟨stable.1,term,stable.2,fun all => qualification (all _ stable.2)⟩

/-- II-II.189.3, ad 3. The proof concerns two measures in the reply, the asserted final good and a particular remission. A ranking under the former can stand when the latter has not been established. -/
theorem the_argument_from_advancement_in_good_can_survive_the_open_question_about_remission_of_all_penalty
    {A : Type}
    (perpetual temporary promotesGood remissionShown : A → Prop)
    (profession journey : A)
    (stable : perpetual profession ∧ promotesGood profession)
    (term : temporary journey)
    (qualification : ¬ remissionShown profession) :
    perpetual profession ∧ temporary journey ∧ promotesGood profession ∧ ¬ (∀ a, promotesGood a → remissionShown a) := the_religious_and_pilgrimage_vows_are_compared_as_perpetual_and_temporary_undertakings perpetual temporary promotesGood remissionShown profession journey stable term qualification

/-- II-II.189.3, s. c.. Ecclesiastes 5 distinguishes choosing whether to vow from owing fulfillment after a vow. The Psalm gloss gives the same contrast. The earlier proof supplies the consequence for the actual vow of entry. -/
theorem the_earlier_distinction_in_ecclesiastes_applies_once_the_promise_of_entry_has_actually_been_made
    {A : Type}
    (valid due : A → Prop)
    (entry : A)
    (undertaking : valid entry)
    (fidelity : ∀ a, valid a → due a) :
    due entry := Aquinas.DeliberationPromiseAndTheScopeOfAVowDisputed.ecclesiastes_distinguishes_not_vowing_from_vowing_and_failing_to_render_what_was_promised valid due entry undertaking fidelity

/-- II-II.189.4, arg. 1. Second Peter 2 and Luke 9 concern going back from a committed good. Aquinas distinguishes omitting an undertaking from ending an exercise undertaken for a specified trial. The earlier result states both the limit and the positive obligation. -/
theorem a_trial_entry_fulfilling_its_object_does_not_become_backsliding_merely_because_the_trial_ends
    {A : Type}
    (intended bound : A → Prop)
    (trial permanent : A)
    (experiment : intended trial)
    (limited : ¬ intended permanent)
    (measure : ∀ a, bound a ↔ intended a) :
    bound trial ∧ ¬ bound permanent := Aquinas.EntranceAndCommitment.a_promise_of_trial_entry_need_not_include_a_promise_to_remain intended bound trial permanent experiment limited measure

/-- II-II.189.4, ad 1. The reply notes that beginning a limited good can dispose one toward a more lasting good. A rule making every cessation a violation would require perpetuity of every good ever begun. -/
theorem the_obligation_of_a_trial_can_be_fulfilled_without_the_omission_of_a_promised_permanent_stay
    {A : Type}
    (intended bound : A → Prop)
    (trial permanent : A)
    (experiment : intended trial)
    (limited : ¬ intended permanent)
    (measure : ∀ a, bound a ↔ intended a) :
    bound trial ∧ ¬ bound permanent := a_trial_entry_fulfilling_its_object_does_not_become_backsliding_merely_because_the_trial_ends intended bound trial permanent experiment limited measure

/-- II-II.189.4, arg. 2. The objection argues from an observer being discouraged to the person leaving being at fault. The reply gives illness or weakness as reasonable grounds and distinguishes active from passive scandal. The proof keeps the observer’s response and the agent’s fault separate. -/
theorem a_reasonable_departure_after_trial_can_give_an_observer_an_occasion_of_offense_without_constituting_active_scandal
    {A : Type}
    (lawful justified observerOffense agentScandal : A → Prop)
    (departure : A)
    (trial : lawful departure ∧ justified departure)
    (response : observerOffense departure)
    (assessment : ∀ a, lawful a → justified a → ¬ agentScandal a) :
    observerOffense departure ∧ ¬ agentScandal departure := ⟨response,assessment _ trial.1 trial.2⟩

/-- II-II.189.4, ad 2. Aquinas’s evaluation requires lawful action and a sufficient reason in the particular case. The proof establishes the possible difference between an observer’s response and imputable active scandal under those conditions. -/
theorem a_lawful_departure_for_illness_may_leave_the_offense_on_the_side_of_the_observer
    {A : Type}
    (lawful justified observerOffense agentScandal : A → Prop)
    (departure : A)
    (trial : lawful departure ∧ justified departure)
    (response : observerOffense departure)
    (assessment : ∀ a, lawful a → justified a → ¬ agentScandal a) :
    observerOffense departure ∧ ¬ agentScandal departure := a_reasonable_departure_after_trial_can_give_an_observer_an_occasion_of_offense_without_constituting_active_scandal lawful justified observerOffense agentScandal departure trial response assessment

/-- II-II.189.4, arg. 3. Aquinas distinguishes entry merely to depart immediately from willingness to try the life. The first can fail to fulfill even a limited vow. The reply then distinguishes willingness to undertake a genuine trial from an irrevocable promise to remain. -/
theorem the_intention_to_leave_at_once_can_preclude_a_genuine_trial_without_making_a_permanent_stay_obligatory
    {A : Type}
    (tries fulfills : A → Prop)
    (immediateDeparture genuineTrial : A)
    (evasiveness : ¬ tries immediateDeparture)
    (intention : tries genuineTrial)
    (measure : ∀ a, fulfills a ↔ tries a) :
    ¬ fulfills immediateDeparture ∧ fulfills genuineTrial := ⟨fun h => evasiveness ((measure _).1 h),(measure _).2 intention⟩

/-- II-II.189.4, ad 3. The voluntary scope of the trial supports a duty to revise the evasive intention. It supplies no unconditional duty to profess permanently. -/
theorem fulfillment_of_a_trial_promise_requires_willingness_to_try_even_with_the_possibility_of_later_departure
    {A : Type}
    (tries fulfills : A → Prop)
    (immediateDeparture genuineTrial : A)
    (evasiveness : ¬ tries immediateDeparture)
    (intention : tries genuineTrial)
    (measure : ∀ a, fulfills a ↔ tries a) :
    ¬ fulfills immediateDeparture ∧ fulfills genuineTrial := the_intention_to_leave_at_once_can_preclude_a_genuine_trial_without_making_a_permanent_stay_obligatory tries fulfills immediateDeparture genuineTrial evasiveness intention measure

/-- II-II.189.4, s. c.. Aquinas’s counterargument contrasts the prior year for perpetual profession with its absence for a simple vow. A requirement true of one and false of the other witnesses their distinction within this historical canonical scheme. -/
theorem the_probation_attached_to_profession_gives_a_distinguishing_condition_absent_from_a_simple_vow
    {V : Type}
    (requiresTrial : V → Prop)
    (simple profession : V)
    (canonical : requiresTrial profession)
    (preliminary : ¬ requiresTrial simple) :
    simple ≠ profession := fun eq => preliminary (eq ▸ canonical)

end Aquinas.TheBeginnerThePromiseOfEntryAndTheTimeForTrialDisputed
