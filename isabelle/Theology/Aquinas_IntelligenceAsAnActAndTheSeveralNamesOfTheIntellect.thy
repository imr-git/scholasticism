theory Aquinas_IntelligenceAsAnActAndTheSeveralNamesOfTheIntellect
  imports Aquinas_OneReasonInTheDiscoveryOfStandardsAndTheJudgmentOfChangingThings
begin

lemma the_distinction_of_sense_and_imagination_in_a_list_does_not_force_each_other_pair_to_designate_two_powers:
  fixes sense imagination intellect intelligence :: "'person"
    and power :: "'person \<Rightarrow> 'kind"
  assumes "power sense \<noteq> power imagination"
    "intellect \<noteq> intelligence \<and> power intellect = power intelligence"
  shows "(sense \<noteq> imagination \<and> intellect \<noteq> intelligence) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> power x \<noteq> power y)"
  using assms by metis

lemma four_ways_of_knowing_one_human_subject_do_not_make_all_four_ways_operations_of_that_subject:
  fixes person :: "'person"
    and reason intelligence :: "'kind"
    and knowsAs :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and belongingTo :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "knowsAs reason person \<and> knowsAs intelligence person"
    "belongingTo reason person"
    "\<not> belongingTo intelligence person"
  shows "(knowsAs reason person \<and> knowsAs intelligence person \<and> reason \<noteq> intelligence) \<and> \<not> (\<forall> k x. knowsAs k x \<longrightarrow> belongingTo k x)"
  using assms by metis

lemma the_first_movement_of_thinking_and_the_resulting_inner_discourse_can_differ_while_they_belong_to_one_intellect:
  fixes first inward spoken :: "'person"
    and source :: "'person \<Rightarrow> 'kind"
    and precedes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "precedes first inward \<and> precedes inward spoken"
    "\<forall> p. \<not> precedes p p"
    "source first = source inward"
  shows "(first \<noteq> inward \<and> inward \<noteq> spoken) \<and> \<not> (\<forall> x y. precedes x y \<longrightarrow> source x \<noteq> source y)"
  using assms by metis

lemma a_simple_act_of_apprehension_can_be_an_act_of_intellect_without_the_combination_in_which_a_false_assertion_occurs:
  fixes simple :: "'kind"
    and intellectual combines falseAssertion :: "'kind \<Rightarrow> bool"
  assumes "intellectual simple"
    "\<not> combines simple"
    "\<forall> a. falseAssertion a \<longrightarrow> combines a"
  shows "(intellectual simple \<and> \<not> falseAssertion simple) \<and> \<not> (\<forall> a. intellectual a \<longrightarrow> combines a)"
  using assms by blast

lemma an_act_can_belong_to_an_intellectual_power_even_where_that_power_exists_without_that_act:
  fixes thinker :: "'person"
    and before now :: "'kind"
    and hasPower understands :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hasPower thinker before \<and> hasPower thinker now"
    "\<not> understands thinker before"
    "understands thinker now"
  shows "(hasPower thinker before \<and> \<not> understands thinker before \<and> understands thinker now) \<and> \<not> (\<forall> p t. hasPower p t \<longrightarrow> understands p t)"
  using assms by blast

lemma the_name_intelligence_applied_to_a_separate_substance_does_not_turn_its_act_into_a_second_faculty:
  fixes angel :: "'person"
    and understanding :: "'kind"
    and titled :: "'person \<Rightarrow> bool"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and namesActivity :: "'kind \<Rightarrow> bool"
  assumes "acts angel understanding"
    "namesActivity understanding"
    "\<forall> x k. acts x k \<longrightarrow> namesActivity k \<longrightarrow> titled x"
  shows "titled angel \<and> (\<exists> k. namesActivity k \<and> acts angel k)"
  using assms by blast

lemma three_names_for_the_recipient_and_one_for_its_actualizer_can_distinguish_four_descriptions_without_four_powers:
  fixes potential trained considering :: "'person"
    and faculty :: "'person \<Rightarrow> 'kind"
    and recipient agent :: "'kind"
    and secondAct :: "'person \<Rightarrow> bool"
  assumes "faculty potential = recipient"
    "faculty trained = recipient"
    "faculty considering = recipient"
    "secondAct considering"
    "\<not> secondAct potential"
    "agent \<noteq> recipient"
  shows "(faculty potential = faculty trained \<and> faculty trained = faculty considering \<and> potential \<noteq> considering) \<and> agent \<noteq> faculty considering"
  proof -
  note h = one_possible_intellect_is_named_at_several_stages[where capacity=potential and science=trained and contemplation=considering and faculty=faculty and bearer=recipient and secondAct=secondAct, OF assms(1-5)]
  show ?thesis using h assms by metis
qed

lemma taking_intelligence_for_an_act_explains_its_place_after_intellect_even_while_its_power_is_the_same:
  shows "(is_able_to_resume79 Habitual79 \<and> \<not> is_considering79 Habitual79) \<and> (is_able_to_resume79 Considering79 \<and> is_considering79 Considering79) \<and> \<not> (\<forall> s. is_able_to_resume79 s \<longrightarrow> is_considering79 s)"
  proof -
  note h = the_acquired_middle_state_retains_the_form_and_can_resume_consideration_without_itself_being_current_consideration
  have c: "is_able_to_resume79 Considering79" by simp
  show ?thesis using h c by blast
qed

lemma a_humans_simple_apprehension_of_one_truth_and_gods_understanding_of_all_without_inquiry_have_different_scope:
  fixes human god :: "'person"
    and principle conclusion :: "'kind"
    and directly :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "directly human principle"
    "\<not> directly human conclusion"
    "\<forall> k. directly god k"
  shows "((\<exists> k. directly human k) \<and> \<not> (\<forall> k. directly human k)) \<and> (human \<noteq> god \<and> directly god conclusion)"
  using assms by metis

lemma an_inward_discourse_made_ready_for_communication_adds_an_end_to_the_examined_thought_before_any_outward_utterance:
  fixes matter :: "'kind"
    and settled aimsToTell arranged uttered :: "'kind \<Rightarrow> bool"
  assumes "settled matter"
    "aimsToTell matter"
    "\<forall> x. settled x \<longrightarrow> aimsToTell x \<longrightarrow> arranged x"
    "\<not> uttered matter"
  shows "(arranged matter \<and> \<not> uttered matter) \<and> \<not> (\<forall> x. arranged x \<longrightarrow> uttered x)"
  using assms by blast

end
