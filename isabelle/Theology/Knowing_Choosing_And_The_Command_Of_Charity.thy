theory Knowing_Choosing_And_The_Command_Of_Charity
  imports The_Form_Of_The_Commands_And_The_Limits_Of_Dispensation
begin

lemma the_adverb_justly_in_deuteronomy_requires_a_rooted_habit_only_if_its_meaning_includes_the_agents_settled_disposition:
  fixes deed :: "'a"
    and dueInJustice mustDoJustly mustHaveHabit :: "'a \<Rightarrow> bool"
  assumes "dueInJustice deed"
    "\<forall> a. dueInJustice a \<longrightarrow> mustDoJustly a"
    "\<forall> a. mustDoJustly a \<longrightarrow> mustHaveHabit a"
  shows "mustHaveHabit deed"
  using assms by blast

lemma accord_with_the_order_of_right_can_be_required_even_where_a_prior_habit_of_justice_is_absent:
  fixes learner :: "'a"
    and accordsWithRight fulfills rootHabit :: "'a \<Rightarrow> bool"
  assumes "accordsWithRight learner"
    "\<forall> a. accordsWithRight a \<longrightarrow> fulfills a"
    "\<not> rootHabit learner"
  shows "(fulfills learner \<and> \<not> rootHabit learner) \<and> \<not> (\<forall> a. fulfills a \<longrightarrow> rootHabit a)"
  using assms by blast

lemma the_lawgivers_aim_of_forming_virtue_entails_a_command_for_the_settled_manner_only_if_every_intended_end_is_the_immediate_subject_of_a_precept:
  fixes virtue manner :: "'g"
    and primarilyIntended prescribes :: "'g \<Rightarrow> bool"
    and entails :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "primarilyIntended virtue"
    "entails virtue manner"
    "\<forall> x y. primarilyIntended x \<longrightarrow> entails x y \<longrightarrow> prescribes y"
  shows "prescribes manner"
  using assms by blast

lemma commanding_practice_as_a_means_of_acquiring_virtue_distinguishes_the_subject_of_the_command_from_its_end:
  fixes practice habit :: "'g"
    and directlyEnjoined intendedEnd :: "'g \<Rightarrow> bool"
    and disposesTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "directlyEnjoined practice \<and> disposesTo practice habit"
    "intendedEnd habit \<and> \<not> directlyEnjoined habit"
  shows "(\<exists> x. directlyEnjoined x \<and> disposesTo x habit) \<and> practice \<noteq> habit \<and> \<not> (\<forall> x. intendedEnd x \<longrightarrow> directlyEnjoined x)"
  using assms by metis

lemma the_gloss_on_the_cheerful_giver_distinguishes_a_good_deed_done_sadly_from_doing_it_well_while_the_objection_generalizes_about_virtue:
  fixes reluctant willing :: "'a"
    and outwardGood sadly cheerful wellDone :: "'a \<Rightarrow> bool"
  assumes "outwardGood reluctant \<and> outwardGood willing"
    "sadly reluctant \<and> cheerful willing"
    "\<forall> a. outwardGood a \<longrightarrow> cheerful a \<longrightarrow> wellDone a"
    "\<forall> a. sadly a \<longrightarrow> \<not> wellDone a"
  shows "(wellDone willing \<and> \<not> wellDone reluctant) \<and> \<not> (\<forall> a. outwardGood a \<longrightarrow> wellDone a)"
  using assms by blast

lemma the_two_sources_of_delight_distinguish_what_follows_from_charity_from_the_pleasure_of_an_already_settled_habit:
  fixes first later :: "'a"
    and lovesEnd settled delighted :: "'a \<Rightarrow> bool"
  assumes "lovesEnd first \<and> \<not> settled first"
    "settled later"
    "\<forall> a. lovesEnd a \<longrightarrow> delighted a"
    "\<forall> a. settled a \<longrightarrow> delighted a"
  shows "(delighted first \<and> delighted later) \<and> \<not> (\<forall> a. delighted a \<longrightarrow> settled a)"
  using assms by blast

lemma the_beginner_who_renders_the_due_honor_supplies_a_counterexample_to_penalizing_every_act_done_without_a_rooted_virtue:
  fixes beginner :: "'a"
    and honors satisfies rooted punishedForThis :: "'a \<Rightarrow> bool"
  assumes "honors beginner"
    "\<forall> a. honors a \<longrightarrow> satisfies a"
    "\<not> rooted beginner"
    "\<forall> a. satisfies a \<longrightarrow> \<not> punishedForThis a"
  shows "\<exists> a. \<not> rooted a \<and> \<not> punishedForThis a"
proof -
  note learner = performance_of_a_duty_can_precede_a_rooted_habit[where honorsParents=honors and meetsDeed=satisfies and hasRootedPiety=rooted and a=beginner, OF assms(1-3)]
  from learner assms(4) show ?thesis by blast
qed

lemma knowledge_interior_choice_and_the_stability_of_a_habit_have_different_standings_under_human_and_divine_judgment:
  fixes knowledge inward habit :: "'a"
    and human divine :: "'a \<Rightarrow> bool"
  assumes "human knowledge \<and> divine knowledge"
    "divine inward \<and> \<not> human inward"
    "\<not> human habit \<and> \<not> divine habit"
  shows "(\<exists> x. human x \<and> divine x) \<and> (\<exists> x. divine x \<and> \<not> human x) \<and> (\<exists> x. \<not> human x \<and> \<not> divine x) \<and> inward \<noteq> habit"
  using assms by metis

lemma the_combination_of_matthew_and_paul_yields_charity_as_necessary_for_entry_into_life_under_the_sufficiency_assigned_to_complete_observance:
  fixes keepsAll entersLife hasCharity :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. keepsAll p \<longrightarrow> entersLife p"
    "\<forall> p. \<not> hasCharity p \<longrightarrow> \<not> entersLife p"
  shows "\<forall> p. keepsAll p \<longrightarrow> \<not> \<not> hasCharity p"
  using assms by blast

lemma keeping_every_command_in_matthew_encompasses_the_precept_of_charity_which_keeping_one_particular_command_need_not_encompass:
  fixes child :: "'p"
    and honors meetsHonor hasCharity meetsCharity keepsAll :: "'p \<Rightarrow> bool"
  assumes "honors child"
    "\<forall> p. honors p \<longrightarrow> meetsHonor p"
    "\<not> hasCharity child"
    "\<forall> p. meetsCharity p \<longrightarrow> hasCharity p"
    "\<forall> p. keepsAll p \<longrightarrow> meetsCharity p"
  shows "(meetsHonor child \<and> \<not> keepsAll child) \<and> \<not> (\<forall> p. meetsHonor p \<longrightarrow> keepsAll p)"
proof -
  note case_facts = the_precept_of_charity_differs_from_a_particular_duty[where honors=honors and meetsHonor=meetsHonor and hasCharity=hasCharity and meetsCharity=meetsCharity and a=child, OF assms(1-4)]
  from case_facts assms(5) show ?thesis by blast
qed

lemma the_universal_admonition_to_give_glory_to_god_extends_to_the_filial_act_where_its_orientation_is_a_mode_of_charity:
  fixes filial :: "'a"
    and act mustReferToGod commandedCharityMode :: "'a \<Rightarrow> bool"
  assumes "act filial"
    "\<forall> a. act a \<longrightarrow> mustReferToGod a"
    "\<forall> a. mustReferToGod a \<longrightarrow> commandedCharityMode a"
  shows "commandedCharityMode filial"
  using assms by blast

lemma two_affirmative_precepts_can_bind_at_different_times_without_turning_performance_of_the_filial_duty_into_a_new_omission_of_charity:
  fixes now later :: "'t"
    and filialDue charityDue honors omitsRequiredLove :: "'t \<Rightarrow> bool"
  assumes "filialDue now \<and> honors now \<and> \<not> charityDue now"
    "charityDue later"
    "\<forall> t. omitsRequiredLove t \<longrightarrow> charityDue t"
  shows "(filialDue now \<and> honors now \<and> \<not> omitsRequiredLove now) \<and> now \<noteq> later \<and> \<not> (\<forall> t. filialDue t \<longrightarrow> charityDue t)"
  using assms by metis

lemma the_pelagian_reductio_moves_from_one_precept_done_without_charity_to_the_disputed_universality_only_by_a_further_assumption:
  fixes worker :: "'p"
    and keepsOne keepsAll hasCharity aided :: "'p \<Rightarrow> bool"
  assumes "keepsOne worker \<and> \<not> hasCharity worker"
    "\<forall> p. aided p \<longrightarrow> hasCharity p"
    "\<forall> p. keepsOne p \<longrightarrow> \<not> hasCharity p \<longrightarrow> keepsAll p"
  shows "\<exists> p. keepsAll p \<and> \<not> aided p"
  using assms by blast

lemma the_necessity_of_grace_for_the_whole_law_follows_through_the_included_command_of_charity:
  fixes keepsAll fulfillsLove hasCharity hasGrace :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. keepsAll p \<longrightarrow> fulfillsLove p"
    "\<forall> p. fulfillsLove p \<longrightarrow> hasCharity p"
    "\<forall> p. hasCharity p \<longrightarrow> hasGrace p"
  shows "(\<forall> p. keepsAll p \<longrightarrow> hasGrace p) \<and> \<not> (\<exists> p. keepsAll p \<and> \<not> hasGrace p)"
  using assms by blast

lemma a_good_act_without_charity_that_is_not_a_new_mortal_offense_refutes_the_flat_identification_of_the_mode_with_each_particular_precept:
  fixes particular :: "'a"
    and goodInKind fromLove newMortalFault :: "'a \<Rightarrow> bool"
  assumes "goodInKind particular \<and> \<not> fromLove particular"
    "\<not> newMortalFault particular"
  shows "\<not> (\<forall> a. goodInKind a \<longrightarrow> \<not> fromLove a \<longrightarrow> newMortalFault a)"
  using assms by blast

end
