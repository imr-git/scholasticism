theory Aquinas_SupplementSuccessiveUnions
  imports Aquinas_SupplementReconciliationAfterSentence
begin

lemma the_classification_of_all_second_unions_as_fornication_would_require_more_than_the_possibility_of_a_shared_motive:
  fixes secondUnion :: "'e"
    and derivesFromDesire classifiedAsFornication :: "'e \<Rightarrow> bool"
  assumes "derivesFromDesire secondUnion"
      "\<not> classifiedAsFornication secondUnion"
  shows "\<not> ((\<forall> x. derivesFromDesire x \<longrightarrow> classifiedAsFornication x))"
  using assms by blast

lemma absence_of_the_first_unions_full_symbolic_honor_would_entail_illicitness_only_if_that_honor_were_required_for_licitness:
  fixes secondUnion :: "'e"
    and hasFirstHonor licit :: "'e \<Rightarrow> bool"
  assumes "\<not> hasFirstHonor secondUnion"
      "(\<forall> x. licit x \<longrightarrow> hasFirstHonor x)"
  shows "\<not> licit secondUnion"
  using assms by blast

lemma a_restriction_on_attendance_by_priests_shows_illicitness_of_the_occasion_only_if_every_licit_occasion_permits_priestly_attendance:
  fixes wedding :: "'e"
    and licit mayAttendAsPriest :: "'e \<Rightarrow> bool"
  assumes "\<not> mayAttendAsPriest wedding"
      "(\<forall> x. licit x \<longrightarrow> mayAttendAsPriest x)"
  shows "\<not> licit wedding"
  using assms by blast

lemma an_irregularity_would_establish_personal_fault_only_if_every_irregularity_had_fault_as_its_ground:
  fixes widower :: "'e"
    and irregular guilty :: "'e \<Rightarrow> bool"
  assumes "irregular widower"
      "(\<forall> x. irregular x \<longrightarrow> guilty x)"
  shows "guilty widower"
  using assms by blast

lemma abrahams_subsequent_marriage_supplies_a_scriptural_instance_against_a_universal_scriptural_prohibition_under_the_authors_reading:
  fixes abraham :: "'e"
    and contractedAgain permitted :: "'e \<Rightarrow> bool"
  assumes "contractedAgain abraham"
      "permitted abraham"
  shows "\<not> ((\<forall> x. contractedAgain x \<longrightarrow> \<not> permitted x))"
  using assms by blast

lemma counseling_younger_widows_to_marry_implies_permission_given_the_consistency_of_the_apostolic_counsel:
  fixes widow :: "'e"
    and counseledToMarry permittedToMarry :: "'e \<Rightarrow> bool"
  assumes "counseledToMarry widow"
      "(\<forall> x. counseledToMarry x \<longrightarrow> permittedToMarry x)"
  shows "permittedToMarry widow"
  using assms by blast

datatype end_of_earlier_union = PriorSpouseDied | PriorSpouseStillLiving
fun obstacle_from_earlier_union :: "end_of_earlier_union list \<Rightarrow> bool" where
 "obstacle_from_earlier_union [] = False" |
 "obstacle_from_earlier_union (PriorSpouseDied # xs) = obstacle_from_earlier_union xs" |
 "obstacle_from_earlier_union (PriorSpouseStillLiving # xs) = True"
lemma any_finite_history_of_bonds_ended_by_death_poses_no_obstacle_from_a_surviving_prior_bond:
 "\<not> obstacle_from_earlier_union history \<longleftrightarrow> PriorSpouseStillLiving \<notin> set history"
 proof (induction history)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases x) auto
qed

lemma a_motive_shared_by_two_kinds_of_action_does_not_identify_the_actions:
  fixes secondMarriage fornication :: "'e"
    and sometimesMovedByDesire licitInItself :: "'e \<Rightarrow> bool"
  assumes "sometimesMovedByDesire secondMarriage \<and> sometimesMovedByDesire fornication"
      "licitInItself secondMarriage \<and> \<not> licitInItself fornication"
  shows "(sometimesMovedByDesire secondMarriage \<and> sometimesMovedByDesire fornication) \<and> secondMarriage \<noteq> fornication"
  using assms by auto

lemma lack_of_the_special_honor_of_a_first_marriage_is_compatible_with_permission_to_contract_again:
  fixes subsequentUnion :: "'e"
    and hasFirstHonor licit :: "'e \<Rightarrow> bool"
  assumes "\<not> hasFirstHonor subsequentUnion \<and> licit subsequentUnion"
  shows "\<not> ((\<forall> x. \<not> hasFirstHonor x \<longrightarrow> \<not> licit x))"
  using assms by blast

lemma the_special_restrictions_of_clergy_can_reach_some_occasions_that_remain_licit_for_the_participants:
  fixes occasion :: "'e"
    and participantMayMarry priestMayAttend :: "'e \<Rightarrow> bool"
  assumes "participantMayMarry occasion \<and> \<not> priestMayAttend occasion"
  shows "\<not> ((\<forall> x. participantMayMarry x \<longrightarrow> priestMayAttend x))"
  using assms by blast

lemma a_defect_of_signification_can_ground_an_irregularity_without_implying_personal_fault:
  fixes caseAtIssue :: "'e"
    and signDeficient irregular personallyCulpable :: "'e \<Rightarrow> bool"
  assumes "signDeficient caseAtIssue"
      "\<not> personallyCulpable caseAtIssue"
      "(\<forall> x. signDeficient x \<longrightarrow> irregular x)"
  shows "irregular caseAtIssue \<and> \<not> personallyCulpable caseAtIssue"
  using assms by blast

lemma a_prohibition_on_repeating_a_sacrament_would_apply_to_subsequent_marriage_only_if_it_extended_to_all_sacramental_effects:
  fixes secondMarriage :: "'e"
    and sacramental repeatable :: "'e \<Rightarrow> bool"
  assumes "repeatable secondMarriage"
      "(\<forall> x. sacramental x \<longrightarrow> \<not> repeatable x)"
  shows "\<not> sacramental secondMarriage"
  using assms by blast

lemma the_absence_of_a_nuptial_blessing_excludes_a_sacrament_only_if_that_blessing_is_an_essential_element:
  fixes union :: "'e"
    and blessed sacramental :: "'e \<Rightarrow> bool"
  assumes "\<not> blessed union"
      "(\<forall> x. sacramental x \<longrightarrow> blessed x)"
  shows "\<not> sacramental union"
  using assms by blast

lemma absence_of_the_complete_sign_relative_to_a_former_marriage_excludes_sacramentality_only_if_the_relational_comparison_is_essential:
  fixes union :: "'e"
    and fullySignifiesRelatively sacrament :: "'e \<Rightarrow> bool"
  assumes "\<not> fullySignifiesRelatively union"
      "(\<forall> x. sacrament x \<longrightarrow> fullySignifiesRelatively x)"
  shows "\<not> sacrament union"
  using assms by blast

lemma an_obstacle_to_orders_excludes_sacramentality_only_if_no_sacramental_act_can_also_carry_a_distinct_qualification:
  fixes marriage :: "'e"
    and sacramental entailsBar :: "'e \<Rightarrow> bool"
  assumes "entailsBar marriage"
      "(\<forall> x. sacramental x \<longrightarrow> \<not> entailsBar x)"
  shows "\<not> sacramental marriage"
  using assms by blast

lemma the_contrarys_criterion_of_the_three_goods_entails_the_presence_of_the_sacramental_good:
  fixes union :: "'e"
    and excused fidelity offspring sacramentalGood :: "'e \<Rightarrow> bool"
  assumes "excused union"
      "(\<forall> x. excused x \<longrightarrow> fidelity x \<and> offspring x \<and> sacramentalGood x)"
  shows "sacramentalGood union"
  using assms by blast

lemma the_irregularity_special_to_marriage_excludes_its_being_merely_a_nonsacramental_later_union_under_the_contrarys_premise:
  fixes union :: "'e"
    and irregular nonsacramental :: "'e \<Rightarrow> bool"
  assumes "irregular union"
      "(\<forall> x. nonsacramental x \<longrightarrow> \<not> irregular x)"
  shows "\<not> nonsacramental union"
  using assms by blast

lemma the_case_of_penance_precludes_treating_all_repetitions_as_a_denial_of_the_original_sacraments_efficacy:
  fixes penance :: "'e"
    and canBeRepeated disparagesFirst :: "'e \<Rightarrow> bool"
  assumes "canBeRepeated penance \<and> \<not> disparagesFirst penance"
  shows "\<not> ((\<forall> x. canBeRepeated x \<longrightarrow> disparagesFirst x))"
  using assms by blast

datatype later_wedding_as_described = BothPreviouslyMarried | BridePreviouslyMarried | VirginBrideAndWidower
fun nuptial_blessing_as_described :: "later_wedding_as_described \<Rightarrow> bool" where
 "nuptial_blessing_as_described VirginBrideAndWidower = True" |
 "nuptial_blessing_as_described _ = False"
lemma the_historical_blessing_in_the_specified_later_marriage_cases_turns_on_which_spouse_previously_married:
 "nuptial_blessing_as_described wedding \<longleftrightarrow> wedding = VirginBrideAndWidower"
 by (cases wedding) simp_all

lemma full_signification_in_the_present_union_is_compatible_with_a_comparative_defect_in_relation_to_a_former_union:
  fixes union :: "'e"
    and signifiesInItself signifiesAcrossHistory :: "'e \<Rightarrow> bool"
  assumes "signifiesInItself union \<and> \<not> signifiesAcrossHistory union"
  shows "\<not> ((\<forall> x. signifiesInItself x \<longrightarrow> signifiesAcrossHistory x))"
  using assms by blast

lemma the_specific_ground_for_the_historical_bar_to_orders_is_the_comparative_defect_which_can_coexist_with_sacramentality:
  fixes union :: "'e"
    and sacrament comparativeDefect barredFromOrders :: "'e \<Rightarrow> bool"
  assumes "sacrament union"
      "comparativeDefect union"
      "(\<forall> x. comparativeDefect x \<longrightarrow> barredFromOrders x)"
  shows "sacrament union \<and> barredFromOrders union"
  using assms by blast

end
