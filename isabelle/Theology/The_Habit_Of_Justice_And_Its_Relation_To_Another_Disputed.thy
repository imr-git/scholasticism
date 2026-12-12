theory The_Habit_Of_Justice_And_Its_Relation_To_Another_Disputed
  imports Right_Law_And_Relations_Between_Persons_Disputed Justice_As_Virtue Moral_Justification
begin

lemma if_will_stands_only_for_a_power_or_its_act_the_objection_excludes_identification_with_a_habit:
  fixes power act habit :: "'e \<Rightarrow> bool"
    and will :: "'e"
  assumes "power will \<or> act will"
    "\<forall> e. habit e \<longrightarrow> \<not> power e \<and> \<not> act e"
  shows "\<not> habit will"
  using assms by blast

lemma one_perverse_volition_disproves_the_identification_of_volition_as_such_with_its_rectitude:
  fixes volition right :: "'a \<Rightarrow> bool"
    and perverse :: "'a"
  assumes "volition perverse \<and> \<not> right perverse"
  shows "\<not> (\<forall> a. volition a \<longrightarrow> right a)"
  using assms by blast

lemma restricting_perpetuity_to_an_act_enduring_forever_would_reserve_justice_to_god:
  fixes just actEnduresForever :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "\<forall> p. just p \<longrightarrow> actEnduresForever p"
    "\<forall> p. actEnduresForever p \<longrightarrow> p = god"
  shows "\<forall> p. just p \<longrightarrow> p = god"
  using assms by blast

lemma when_perpetuity_entails_constancy_conjoining_constancy_adds_no_condition:
  fixes perpetual steadfast :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "\<forall> p. perpetual p \<longrightarrow> steadfast p"
  shows "(perpetual agent \<and> steadfast agent) \<longleftrightarrow> perpetual agent"
  using assms by blast

lemma reserving_every_mode_of_giving_a_due_to_rulers_would_exclude_justice_in_a_subject:
  fixes just rendersDue ruler :: "'p \<Rightarrow> bool"
    and subjectPerson :: "'p"
  assumes "\<forall> p. just p \<longrightarrow> rendersDue p"
    "\<forall> p. rendersDue p \<longrightarrow> ruler p"
    "\<not> ruler subjectPerson"
  shows "\<not> just subjectPerson"
  using assms by blast

lemma reading_service_to_god_as_excluding_every_obligation_to_a_neighbor_would_restrict_justice_to_that_service:
  fixes just servesGod rendersNeighborDue :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "\<forall> p. just p \<longrightarrow> servesGod p"
    "\<forall> p. servesGod p \<longrightarrow> \<not> rendersNeighborDue p"
    "just agent"
  shows "\<not> rendersNeighborDue agent"
  using assms by blast

lemma a_habit_specified_by_its_act_can_be_named_through_the_act_while_the_habit_and_act_remain_distinct:
  fixes actOf :: "'h \<Rightarrow> 'a"
    and rendersDue :: "'a \<Rightarrow> bool"
    and habit :: "'h"
  assumes "rendersDue (actOf habit)"
  shows "\<exists> a. a = actOf habit \<and> rendersDue a"
  using assms by blast

lemma the_same_habit_can_be_a_principle_of_right_choice_and_of_right_performance:
  fixes choice work :: "'h \<Rightarrow> 'a"
    and right :: "'a \<Rightarrow> bool"
    and justice :: "'h"
  assumes "right (choice justice)"
    "\<forall> h. right (choice h) \<longrightarrow> right (work h)"
  shows "right (choice justice) \<and> right (work justice)"
  using assms by blast

definition present_universal_intention :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "present_universal_intention time_of_willing future \<longleftrightarrow> time_of_willing = 0"

lemma one_present_volition_can_intend_fair_dealing_at_every_future_time:
  "(\<forall>future. present_universal_intention 0 future) \<and>
   \<not> (\<forall>time. present_universal_intention time time)"
  unfolding present_universal_intention_def by auto

lemma the_scope_of_an_initial_resolution_leaves_open_whether_the_agent_keeps_it_later:
  fixes intends :: "'t \<Rightarrow> 'c \<Rightarrow> bool"
    and first later :: "'t"
    and dueCase :: "'c"
  assumes "\<forall> c. intends first c"
    "\<not> intends later dueCase"
  shows "(\<forall> c. intends first c) \<and> \<not> (\<forall> t c. intends t c)"
  using assms by blast

lemma the_person_who_executes_a_just_order_can_render_the_due_without_issuing_the_order:
  fixes directs executes rendersDue :: "'p \<Rightarrow> bool"
    and subjectPerson :: "'p"
  assumes "executes subjectPerson \<and> \<not> directs subjectPerson"
    "\<forall> p. executes p \<longrightarrow> rendersDue p"
  shows "rendersDue subjectPerson \<and> \<not> directs subjectPerson"
  using assms by blast

lemma the_command_to_love_a_brother_supplies_the_analogy_for_giving_neighbors_their_due_in_serving_god:
  fixes lovesGod owesLoveOfBrother :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "lovesGod believer"
    "\<forall> p. lovesGod p \<longrightarrow> owesLoveOfBrother p"
  shows "owesLoveOfBrother believer"
  using assms by (rule first_johns_command_makes_love_of_the_brother_an_express_requirement_for_the_one_who_loves_god)

lemma identifying_the_justice_received_through_faith_with_every_use_of_justice_raises_the_objection_from_romans:
  fixes calledJustice relatesPersons :: "'j \<Rightarrow> bool"
    and throughFaith :: "'j"
  assumes "calledJustice throughFaith"
    "\<not> relatesPersons throughFaith"
  shows "\<not> (\<forall> j. calledJustice j \<longrightarrow> relatesPersons j)"
  using assms by blast

lemma augustines_rule_of_governing_what_is_subject_to_the_person_includes_the_sensory_appetite_under_the_objections_reading:
  fixes subjectToPerson mustBeRuled :: "'f \<Rightarrow> bool"
    and appetite :: "'f"
  assumes "subjectToPerson appetite"
    "\<forall> f. subjectToPerson f \<longrightarrow> mustBeRuled f"
  shows "mustBeRuled appetite"
  using assms by blast

lemma requiring_a_coeternal_recipient_for_an_eternal_purpose_of_justice_conflicts_with_the_creatures_temporal_beginning:
  fixes recipient coeternal :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. recipient p \<longrightarrow> \<not> coeternal p"
  shows "\<not> (\<exists> p. recipient p \<and> coeternal p)"
  using assms by blast

lemma generalizing_proverbs_statement_about_justice_directing_ones_way_to_every_rectified_operation_includes_self_regarding_acts:
  fixes needsDirection selfRegarding directedByJustice :: "'a \<Rightarrow> bool"
    and selfCare :: "'a"
  assumes "needsDirection selfCare \<and> selfRegarding selfCare"
    "\<forall> a. needsDirection a \<longrightarrow> directedByJustice a"
  shows "\<exists> a. selfRegarding a \<and> directedByJustice a"
  using assms by blast

lemma ciceros_account_of_justice_as_upholding_fellowship_requires_a_relation_between_persons:
  fixes justice sustainsFellowship concernsOthers :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "\<forall> a. justice a \<longrightarrow> sustainsFellowship a"
    "\<forall> a. sustainsFellowship a \<longrightarrow> concernsOthers a"
    "justice deed"
  shows "concernsOthers deed"
  using assms by blast

lemma justification_takes_its_name_from_the_justice_reached_in_the_person_whose_powers_are_reordered:
  fixes origin destination namedFor :: "'c \<Rightarrow> 's"
    and change :: "'c"
    and injustice justice :: "'s"
  assumes "origin change = injustice"
    "destination change = justice"
    "\<forall> c. namedFor c = destination c"
  shows "origin change = injustice \<and> namedFor change = justice"
  using assms by (rule justification_takes_its_name_from_the_terminus_reached)

lemma the_rule_of_reason_over_appetite_within_one_person_uses_the_analogy_of_justice:
  fixes bearer :: "'f \<Rightarrow> 'p"
    and reason appetite :: "'f"
    and person :: "'p"
  assumes "bearer reason = person"
    "bearer appetite = person"
  shows "\<not> (bearer reason \<noteq> bearer appetite)"
  using assms by (rule different_parts_of_one_agent_do_not_supply_two_distinct_persons)

lemma the_earlier_existence_of_a_purpose_is_compatible_with_the_later_beginning_of_its_effect:
  fixes purpose effect :: "'t \<Rightarrow> bool"
    and earlier later :: "'t"
  assumes "\<forall> t. purpose t"
    "\<not> effect earlier \<and> effect later"
  shows "(purpose earlier \<and> \<not> effect earlier) \<and> (purpose later \<and> effect later)"
  using assms by blast

lemma rightly_ordered_feeling_alone_can_leave_the_claim_of_a_recipient_unsatisfied:
  fixes feelingsOrdered recipientSatisfied fullyRight :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "feelingsOrdered deed \<and> \<not> recipientSatisfied deed"
    "\<forall> a. fullyRight a \<longrightarrow> recipientSatisfied a"
  shows "feelingsOrdered deed \<and> \<not> fullyRight deed"
  using assms by blast

end
