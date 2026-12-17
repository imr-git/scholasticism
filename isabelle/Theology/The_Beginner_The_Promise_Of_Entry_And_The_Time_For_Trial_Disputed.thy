theory The_Beginner_The_Promise_Of_Entry_And_The_Time_For_Trial_Disputed
  imports Entrance_And_Commitment Study_The_Communication_Of_Truth_Common_Possessions_And_Solitude_Disputed
begin

lemma the_young_man_and_matthew_give_different_responses_to_the_invitations_from_which_the_objector_would_derive_one_prerequisite:
  fixes called follows :: "'p \<Rightarrow> bool"
    and youngMan matthew :: "'p"
  assumes "called youngMan \<and> \<not> follows youngMan"
    "called matthew \<and> follows matthew"
  shows "(\<exists> p. called p \<and> follows p) \<and> \<not> (\<forall> p. called p \<longrightarrow> follows p)"
  using assms by blast

lemma the_example_of_the_tax_collector_who_follows_and_the_young_man_who_leaves_limits_the_inference_from_prior_conduct:
  fixes called follows :: "'p \<Rightarrow> bool"
    and youngMan matthew :: "'p"
  assumes "called youngMan \<and> \<not> follows youngMan"
    "called matthew \<and> follows matthew"
  shows "(\<exists> p. called p \<and> follows p) \<and> \<not> (\<forall> p. called p \<longrightarrow> follows p)"
  by (rule the_young_man_and_matthew_give_different_responses_to_the_invitations_from_which_the_objector_would_derive_one_prerequisite[where called=called and follows=follows and youngMan=youngMan and matthew=matthew, OF assms])

lemma progress_within_one_persons_state_does_not_require_every_entrant_to_begin_at_the_level_another_person_once_had:
  fixes firstBeginning firstLater secondBeginning secondLater :: "nat"
  assumes "firstBeginning < firstLater"
    "secondBeginning < secondLater"
    "secondLater < firstBeginning"
  shows "secondBeginning < firstLater \<and> \<not> (firstBeginning \<le> secondLater)"
  using assms by arith

lemma two_persons_can_both_progress_while_one_begins_beyond_the_level_the_other_reaches:
  fixes firstBeginning firstLater secondBeginning secondLater :: "nat"
  assumes "firstBeginning < firstLater"
    "secondBeginning < secondLater"
    "secondLater < firstBeginning"
  shows "secondBeginning < firstLater \<and> \<not> (firstBeginning \<le> secondLater)"
  by (rule progress_within_one_persons_state_does_not_require_every_entrant_to_begin_at_the_level_another_person_once_had[where firstBeginning=firstBeginning and firstLater=firstLater and secondBeginning=secondBeginning and secondLater=secondLater, OF assms])

lemma the_requirement_of_prior_formation_for_orders_does_not_transfer_to_an_institution_whose_purpose_is_to_give_formation:
  fixes formed officeEligible entersTraining :: "'p \<Rightarrow> bool"
    and novice :: "'p"
  assumes "\<not> formed novice"
    "entersTraining novice"
    "\<forall> p. officeEligible p \<longrightarrow> formed p"
  shows "entersTraining novice \<and> \<not> officeEligible novice"
  using assms by blast

lemma the_novice_may_enter_training_before_being_ready_for_an_office_that_presupposes_training:
  fixes formed officeEligible entersTraining :: "'p \<Rightarrow> bool"
    and novice :: "'p"
  assumes "\<not> formed novice"
    "entersTraining novice"
    "\<forall> p. officeEligible p \<longrightarrow> formed p"
  shows "entersTraining novice \<and> \<not> officeEligible novice"
  by (rule the_requirement_of_prior_formation_for_orders_does_not_transfer_to_an_institution_whose_purpose_is_to_give_formation[where formed=formed and officeEligible=officeEligible and entersTraining=entersTraining and novice=novice, OF assms])

lemma an_order_from_elementary_to_difficult_instruction_does_not_make_all_voluntary_undertakings_by_the_beginner_premature:
  fixes prematureToImpose freelyChosen mayUndertake :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "prematureToImpose undertaking"
    "freelyChosen undertaking"
    "\<forall> a. freelyChosen a \<longrightarrow> mayUndertake a"
  shows "prematureToImpose undertaking \<and> mayUndertake undertaking"
  using assms by blast

lemma a_pedagogical_limit_on_imposing_a_practice_can_coexist_with_a_willing_response_to_the_spirits_prompting:
  fixes prematureToImpose freelyChosen mayUndertake :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "prematureToImpose undertaking"
    "freelyChosen undertaking"
    "\<forall> a. freelyChosen a \<longrightarrow> mayUndertake a"
  shows "prematureToImpose undertaking \<and> mayUndertake undertaking"
  by (rule an_order_from_elementary_to_difficult_instruction_does_not_make_all_voluntary_undertakings_by_the_beginner_premature[where prematureToImpose=prematureToImpose and freelyChosen=freelyChosen and mayUndertake=mayUndertake and undertaking=undertaking, OF assms])

lemma a_condition_prior_in_intention_can_be_attained_later_in_time_than_an_exercise_ordered_to_it:
  fixes intends attained trains :: "'t \<Rightarrow> bool"
    and beginning completion :: "'t"
  assumes "intends beginning \<and> trains beginning \<and> \<not> attained beginning"
    "attained completion"
  shows "(\<exists> t. intends t \<and> trains t \<and> \<not> attained t) \<and> (\<exists> t. attained t) \<and> \<not> (\<forall> t. trains t \<longrightarrow> attained t)"
  using assms by blast

lemma the_end_intended_in_obeying_the_counsels_can_be_attained_after_that_training_has_begun:
  fixes intends attained trains :: "'t \<Rightarrow> bool"
    and beginning completion :: "'t"
  assumes "intends beginning \<and> trains beginning \<and> \<not> attained beginning"
    "attained completion"
  shows "(\<exists> t. intends t \<and> trains t \<and> \<not> attained t) \<and> (\<exists> t. attained t) \<and> \<not> (\<forall> t. trains t \<longrightarrow> attained t)"
  by (rule a_condition_prior_in_intention_can_be_attained_later_in_time_than_an_exercise_ordered_to_it[where intends=intends and attained=attained and trains=trains and beginning=beginning and completion=completion, OF assms])

lemma matthews_call_in_luke_supplies_a_counterexample_to_requiring_previous_practice_as_a_condition_of_every_call:
  fixes previouslyPracticed called follows :: "'p \<Rightarrow> bool"
    and matthew :: "'p"
  assumes "\<not> previouslyPracticed matthew"
    "called matthew"
    "follows matthew"
  shows "(\<exists> p. called p \<and> follows p) \<and> \<not> (\<forall> p. called p \<longrightarrow> previouslyPracticed p)"
  using assms by blast

lemma a_year_of_probation_required_for_solemn_profession_does_not_apply_by_that_rule_to_every_earlier_promise_of_entry:
  fixes solemn bindsEntry requiresYear :: "'v \<Rightarrow> bool"
    and simple :: "'v"
  assumes "bindsEntry simple"
    "\<not> solemn simple"
    "\<forall> v. requiresYear v \<longrightarrow> solemn v"
  shows "bindsEntry simple \<and> \<not> requiresYear simple"
  using assms by blast

lemma the_earlier_simple_vow_can_bind_a_person_to_enter_without_constituting_the_profession_for_which_probation_is_required:
  fixes solemn bindsEntry requiresYear :: "'v \<Rightarrow> bool"
    and simple :: "'v"
  assumes "bindsEntry simple"
    "\<not> solemn simple"
    "\<forall> v. requiresYear v \<longrightarrow> solemn v"
  shows "bindsEntry simple \<and> \<not> requiresYear simple"
  by (rule a_year_of_probation_required_for_solemn_profession_does_not_apply_by_that_rule_to_every_earlier_promise_of_entry[where solemn=solemn and bindsEntry=bindsEntry and requiresYear=requiresYear and simple=simple, OF assms])

lemma gregorys_rejection_of_forced_conversion_does_not_identify_a_freely_assumed_bond_with_coercion:
  fixes freelyBound pleased voluntary coerced :: "'a \<Rightarrow> bool"
    and entry :: "'a"
  assumes "freelyBound entry"
    "\<not> pleased entry"
    "\<forall> a. freelyBound a \<longrightarrow> voluntary a"
    "\<forall> a. coerced a \<longrightarrow> \<not> voluntary a"
  shows "voluntary entry \<and> \<not> pleased entry \<and> \<not> coerced entry"
  by (rule a_freely_chosen_obligation_can_move_a_person_to_an_act_which_considered_alone_the_person_dislikes[where chosenBond=freelyBound and likesTask=pleased and voluntary=voluntary and coerced=coerced and service=entry, OF assms])

lemma the_necessity_following_a_free_promise_differs_from_the_compulsion_excluded_in_gregorys_instruction:
  fixes freelyBound pleased voluntary coerced :: "'a \<Rightarrow> bool"
    and entry :: "'a"
  assumes "freelyBound entry"
    "\<not> pleased entry"
    "\<forall> a. freelyBound a \<longrightarrow> voluntary a"
    "\<forall> a. coerced a \<longrightarrow> \<not> voluntary a"
  shows "voluntary entry \<and> \<not> pleased entry \<and> \<not> coerced entry"
  by (rule gregorys_rejection_of_forced_conversion_does_not_identify_a_freely_assumed_bond_with_coercion[where freelyBound=freelyBound and pleased=pleased and voluntary=voluntary and coerced=coerced and entry=entry, OF assms])

lemma a_more_serious_lapse_after_breaking_a_commitment_does_not_make_the_commitment_itself_a_cause_of_the_lapse:
  fixes followsBond intrinsicCause graverBreach :: "'a \<Rightarrow> bool"
    and failure :: "'a"
  assumes "followsBond failure \<and> graverBreach failure"
    "\<not> intrinsicCause failure"
  shows "graverBreach failure \<and> \<not> (\<forall> a. followsBond a \<longrightarrow> intrinsicCause a)"
  using assms by blast

lemma the_comparison_with_a_fault_after_baptism_distinguishes_a_later_breach_from_the_direction_of_the_undertaking:
  fixes followsBond intrinsicCause graverBreach :: "'a \<Rightarrow> bool"
    and failure :: "'a"
  assumes "followsBond failure \<and> graverBreach failure"
    "\<not> intrinsicCause failure"
  shows "graverBreach failure \<and> \<not> (\<forall> a. followsBond a \<longrightarrow> intrinsicCause a)"
  by (rule a_more_serious_lapse_after_breaking_a_commitment_does_not_make_the_commitment_itself_a_cause_of_the_lapse[where followsBond=followsBond and intrinsicCause=intrinsicCause and graverBreach=graverBreach and failure=failure, OF assms])

lemma the_psalm_glosses_individual_vows_to_specify_an_object_of_the_invitation_to_vow:
  fixes individual invited fitting :: "'v \<Rightarrow> bool"
    and vow :: "'v"
  assumes "individual vow \<and> invited vow"
    "\<forall> v. invited v \<longrightarrow> fitting v"
  shows "\<exists> v. individual v \<and> fitting v"
  using assms by blast

lemma consalduss_return_to_his_benefice_proves_absence_of_any_duty_only_if_every_duty_can_be_enforced_in_that_forum:
  fixes enforceable owed :: "'a \<Rightarrow> bool"
    and promise :: "'a"
  assumes "\<not> enforceable promise"
    "\<forall> a. owed a \<longrightarrow> enforceable a"
  shows "\<not> owed promise"
  by (rule the_objection_from_human_promises_equates_lack_of_a_civil_action_with_absence_of_any_obligation[where civilAction=enforceable and dutyOfFidelity=owed and simplePromise=promise, OF assms])

lemma a_simple_vow_can_leave_priestly_possession_of_a_benefice_undisturbed_in_court_while_fidelity_is_owed_in_conscience:
  fixes simple enforceable owed :: "'a \<Rightarrow> bool"
    and promise :: "'a"
  assumes "simple promise"
    "\<forall> a. simple a \<longrightarrow> \<not> enforceable a"
    "owed promise"
  shows "owed promise \<and> \<not> enforceable promise \<and> \<not> (\<forall> a. owed a \<longrightarrow> enforceable a)"
  using assms by blast

lemma an_intention_specifying_only_one_community_sets_a_different_scope_from_a_general_intention_to_enter:
  fixes withinGeneral withinNamed :: "'c \<Rightarrow> bool"
    and first other :: "'c"
  assumes "withinNamed first"
    "withinGeneral other \<and> \<not> withinNamed other"
  shows "(\<exists> c. withinNamed c) \<and> (\<exists> c. withinGeneral c \<and> \<not> withinNamed c)"
  using assms by blast

lemma after_refusal_by_one_house_the_available_alternative_falls_within_a_general_vow_but_can_lie_outside_a_specific_vow:
  fixes withinGeneral withinNamed :: "'c \<Rightarrow> bool"
    and first other :: "'c"
  assumes "withinNamed first"
    "withinGeneral other \<and> \<not> withinNamed other"
  shows "(\<exists> c. withinNamed c) \<and> (\<exists> c. withinGeneral c \<and> \<not> withinNamed c)"
  by (rule an_intention_specifying_only_one_community_sets_a_different_scope_from_a_general_intention_to_enter[where withinGeneral=withinGeneral and withinNamed=withinNamed and first=first and other=other, OF assms])

lemma the_religious_and_pilgrimage_vows_are_compared_as_perpetual_and_temporary_undertakings:
  fixes perpetual temporary promotesGood remissionShown :: "'a \<Rightarrow> bool"
    and profession journey :: "'a"
  assumes "perpetual profession \<and> promotesGood profession"
    "temporary journey"
    "\<not> remissionShown profession"
  shows "perpetual profession \<and> temporary journey \<and> promotesGood profession \<and> \<not> (\<forall> a. promotesGood a \<longrightarrow> remissionShown a)"
  using assms by blast

lemma the_argument_from_advancement_in_good_can_survive_the_open_question_about_remission_of_all_penalty:
  fixes perpetual temporary promotesGood remissionShown :: "'a \<Rightarrow> bool"
    and profession journey :: "'a"
  assumes "perpetual profession \<and> promotesGood profession"
    "temporary journey"
    "\<not> remissionShown profession"
  shows "perpetual profession \<and> temporary journey \<and> promotesGood profession \<and> \<not> (\<forall> a. promotesGood a \<longrightarrow> remissionShown a)"
  by (rule the_religious_and_pilgrimage_vows_are_compared_as_perpetual_and_temporary_undertakings[where perpetual=perpetual and temporary=temporary and promotesGood=promotesGood and remissionShown=remissionShown and profession=profession and journey=journey, OF assms])

lemma the_earlier_distinction_in_ecclesiastes_applies_once_the_promise_of_entry_has_actually_been_made:
  fixes valid due :: "'a \<Rightarrow> bool"
    and entry :: "'a"
  assumes "valid entry"
    "\<forall> a. valid a \<longrightarrow> due a"
  shows "due entry"
  by (rule ecclesiastes_distinguishes_not_vowing_from_vowing_and_failing_to_render_what_was_promised[where validVow=valid and dueFulfillment=due and undertaking=entry, OF assms])

lemma a_trial_entry_fulfilling_its_object_does_not_become_backsliding_merely_because_the_trial_ends:
  fixes intended bound :: "'a \<Rightarrow> bool"
    and trial permanent :: "'a"
  assumes "intended trial"
    "\<not> intended permanent"
    "\<forall> a. bound a \<longleftrightarrow> intended a"
  shows "bound trial \<and> \<not> bound permanent"
  by (rule a_promise_of_trial_entry_need_not_include_a_promise_to_remain[where intended=intended and boundByVow=bound and trial=trial and permanentStay=permanent, OF assms])

lemma the_obligation_of_a_trial_can_be_fulfilled_without_the_omission_of_a_promised_permanent_stay:
  fixes intended bound :: "'a \<Rightarrow> bool"
    and trial permanent :: "'a"
  assumes "intended trial"
    "\<not> intended permanent"
    "\<forall> a. bound a \<longleftrightarrow> intended a"
  shows "bound trial \<and> \<not> bound permanent"
  by (rule a_trial_entry_fulfilling_its_object_does_not_become_backsliding_merely_because_the_trial_ends[where intended=intended and bound=bound and trial=trial and permanent=permanent, OF assms])

lemma a_reasonable_departure_after_trial_can_give_an_observer_an_occasion_of_offense_without_constituting_active_scandal:
  fixes lawful justified observerOffense agentScandal :: "'a \<Rightarrow> bool"
    and departure :: "'a"
  assumes "lawful departure \<and> justified departure"
    "observerOffense departure"
    "\<forall> a. lawful a \<longrightarrow> justified a \<longrightarrow> \<not> agentScandal a"
  shows "observerOffense departure \<and> \<not> agentScandal departure"
  using assms by blast

lemma a_lawful_departure_for_illness_may_leave_the_offense_on_the_side_of_the_observer:
  fixes lawful justified observerOffense agentScandal :: "'a \<Rightarrow> bool"
    and departure :: "'a"
  assumes "lawful departure \<and> justified departure"
    "observerOffense departure"
    "\<forall> a. lawful a \<longrightarrow> justified a \<longrightarrow> \<not> agentScandal a"
  shows "observerOffense departure \<and> \<not> agentScandal departure"
  by (rule a_reasonable_departure_after_trial_can_give_an_observer_an_occasion_of_offense_without_constituting_active_scandal[where lawful=lawful and justified=justified and observerOffense=observerOffense and agentScandal=agentScandal and departure=departure, OF assms])

lemma the_intention_to_leave_at_once_can_preclude_a_genuine_trial_without_making_a_permanent_stay_obligatory:
  fixes tries fulfills :: "'a \<Rightarrow> bool"
    and immediateDeparture genuineTrial :: "'a"
  assumes "\<not> tries immediateDeparture"
    "tries genuineTrial"
    "\<forall> a. fulfills a \<longleftrightarrow> tries a"
  shows "\<not> fulfills immediateDeparture \<and> fulfills genuineTrial"
  using assms by blast

lemma fulfillment_of_a_trial_promise_requires_willingness_to_try_even_with_the_possibility_of_later_departure:
  fixes tries fulfills :: "'a \<Rightarrow> bool"
    and immediateDeparture genuineTrial :: "'a"
  assumes "\<not> tries immediateDeparture"
    "tries genuineTrial"
    "\<forall> a. fulfills a \<longleftrightarrow> tries a"
  shows "\<not> fulfills immediateDeparture \<and> fulfills genuineTrial"
  by (rule the_intention_to_leave_at_once_can_preclude_a_genuine_trial_without_making_a_permanent_stay_obligatory[where tries=tries and fulfills=fulfills and immediateDeparture=immediateDeparture and genuineTrial=genuineTrial, OF assms])

lemma the_probation_attached_to_profession_gives_a_distinguishing_condition_absent_from_a_simple_vow:
  fixes requiresTrial :: "'v \<Rightarrow> bool"
    and simple profession :: "'v"
  assumes "requiresTrial profession"
    "\<not> requiresTrial simple"
  shows "simple \<noteq> profession"
  using assms by auto

end
