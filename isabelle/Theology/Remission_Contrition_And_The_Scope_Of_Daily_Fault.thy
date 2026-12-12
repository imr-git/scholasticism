theory Remission_Contrition_And_The_Scope_Of_Daily_Fault
  imports Nourishment_Its_Living_Source_And_The_Promise_Of_Glory
begin

lemma the_collect_supports_a_claim_about_mortal_fault_only_through_the_interpretation_of_its_word_for_crimes:
  fixes fault :: "'f"
    and grave calledCrime requested possible :: "'f \<Rightarrow> bool"
  assumes "grave fault"
    "\<forall> f. grave f \<longrightarrow> calledCrime f"
    "\<forall> f. calledCrime f \<longrightarrow> requested f"
    "\<forall> f. requested f \<longrightarrow> possible f"
  shows "possible fault"
  using assms by blast

lemma a_collect_asking_for_cleansing_can_address_a_hidden_fault_or_perfect_contrition_or_strengthen_against_future_fault:
  fixes hidden contrition prevention :: "'i"
    and allowed presupposesAttachment :: "'i \<Rightarrow> bool"
  assumes "allowed hidden \<and> allowed contrition \<and> allowed prevention"
    "\<not> presupposesAttachment hidden"
  shows "(allowed hidden \<and> allowed contrition \<and> allowed prevention) \<and> \<not> (\<forall> i. allowed i \<longrightarrow> presupposesAttachment i)"
  using assms by blast

lemma a_shared_source_in_the_passion_would_give_baptism_and_eucharist_the_same_immediate_effect_only_if_the_mode_of_application_were_irrelevant:
  fixes baptism meal :: "'r"
    and fromPassion remitsAsFirstCleansing :: "'r \<Rightarrow> bool"
  assumes "fromPassion baptism \<and> fromPassion meal"
    "remitsAsFirstCleansing baptism"
    "\<forall> x y. fromPassion x \<longrightarrow> fromPassion y \<longrightarrow> remitsAsFirstCleansing x \<longrightarrow> remitsAsFirstCleansing y"
  shows "remitsAsFirstCleansing meal"
  using assms by blast

lemma generation_and_nourishment_present_different_starting_conditions_for_a_spiritually_lifeless_recipient:
  fixes baptism communion :: "'r"
    and canBeginWithoutLife presupposesLife :: "'r \<Rightarrow> bool"
  assumes "canBeginWithoutLife baptism"
    "presupposesLife communion"
    "\<forall> r. presupposesLife r \<longrightarrow> \<not> canBeginWithoutLife r"
  shows "baptism \<noteq> communion \<and> \<not> canBeginWithoutLife communion"
  using assms by metis

lemma the_appeal_to_romans_would_imply_remission_in_every_reception_if_every_conferral_of_grace_were_its_first_conferral:
  fixes person :: "'p"
    and receivesGrace firstJustified acquitted :: "'p \<Rightarrow> bool"
  assumes "receivesGrace person"
    "\<forall> p. receivesGrace p \<longrightarrow> firstJustified p"
    "\<forall> p. firstJustified p \<longrightarrow> acquitted p"
  shows "acquitted person"
  using assms by blast

lemma growth_in_grace_differs_from_its_first_gift_and_therefore_does_not_entail_a_new_initial_justification:
  fixes reception :: "'t"
    and graceIncreases graceAlreadyPresent firstGift :: "'t \<Rightarrow> bool"
  assumes "graceIncreases reception"
    "graceAlreadyPresent reception"
    "\<forall> t. firstGift t \<longrightarrow> \<not> graceAlreadyPresent t"
  shows "\<not> firstGift reception \<and> \<not> (\<forall> t. graceIncreases t \<longrightarrow> firstGift t)"
  using assms by blast

lemma the_warning_about_judgment_in_paul_applies_to_the_case_in_the_gloss_by_the_further_premise_about_unworthy_reception:
  fixes person :: "'p"
    and grave irreverent unworthy judged :: "'p \<Rightarrow> bool"
  assumes "grave person \<or> irreverent person"
    "\<forall> p. grave p \<or> irreverent p \<longrightarrow> unworthy p"
    "\<forall> p. unworthy p \<longrightarrow> judged p"
  shows "judged person"
  using assms by blast

lemma the_possible_remission_of_an_unremembered_fault_requires_more_than_ignorance_in_the_case_of_actual_reception:
  fixes person :: "'p"
    and unaware attached devout perfected remitted :: "'p \<Rightarrow> bool"
  assumes "unaware person"
    "devout person"
    "\<forall> p. unaware p \<longrightarrow> devout p \<longrightarrow> \<not> attached p \<and> perfected p"
    "\<forall> p. perfected p \<longrightarrow> remitted p"
  shows "(\<not> attached person \<and> perfected person) \<and> remitted person"
proof -
  have changed: "\<not> attached person \<and> perfected person"
    by (rule a_forgotten_fault_and_an_attachment_to_recognized_fault_are_distinct_cases[where person=person and unawareOfFault=unaware and freelyAttached=attached and approachesDevoutly=devout and perfectedContrition=perfected, OF assms(1-3)])
  from changed assms(4) show ?thesis by blast
qed

lemma a_venial_faults_compatibility_with_the_habit_of_charity_would_exclude_removal_only_if_the_habit_were_the_only_relevant_respect:
  fixes fault :: "'f"
    and opposesHabit removed :: "'f \<Rightarrow> bool"
  assumes "\<not> opposesHabit fault"
    "\<forall> f. removed f \<longrightarrow> opposesHabit f"
  shows "\<not> removed fault"
  using assms by blast

lemma opposition_to_the_fervor_of_an_act_of_charity_does_not_entail_destruction_of_the_underlying_habit:
  fixes fault :: "'f"
    and impedesAct destroysHabit relievedByAct :: "'f \<Rightarrow> bool"
  assumes "impedesAct fault"
    "\<not> destroysHabit fault"
    "\<forall> f. impedesAct f \<longrightarrow> relievedByAct f"
  shows "relievedByAct fault \<and> \<not> (\<forall> f. relievedByAct f \<longrightarrow> destroysHabit f)"
  using assms by blast

lemma the_objection_from_first_john_treats_a_lifelong_warning_as_excluding_any_particular_fault_free_instant:
  fixes remission :: "'t"
    and outstanding :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. outstanding t"
  shows "\<not> (\<not> outstanding remission)"
  using assms by blast

lemma a_life_in_which_venial_fault_occurs_need_not_have_an_outstanding_venial_fault_at_every_instant:
  fixes lapse absolved :: "'t"
    and outstanding :: "'t \<Rightarrow> bool"
  assumes "outstanding lapse"
    "\<not> outstanding absolved"
  shows "(\<exists> t. outstanding t) \<and> \<not> (\<forall> t. outstanding t) \<and> lapse \<noteq> absolved"
  using assms by metis

lemma the_argument_from_access_to_the_altar_requires_a_symmetry_between_obstructing_a_rite_and_being_removed_by_its_effect:
  fixes fault :: "'f"
    and blocksReception removedByAct :: "'f \<Rightarrow> bool"
  assumes "\<not> blocksReception fault"
    "\<forall> f. removedByAct f \<longrightarrow> blocksReception f"
  shows "\<not> removedByAct fault"
  using assms by blast

lemma an_act_of_charity_can_remove_a_defect_that_lacks_the_power_to_prevent_every_such_act:
  fixes fault :: "'f"
    and removableByCharity preventsAllCharity :: "'f \<Rightarrow> bool"
  assumes "removableByCharity fault"
    "\<not> preventsAllCharity fault"
  shows "(removableByCharity fault \<and> \<not> preventsAllCharity fault) \<and> \<not> (\<forall> f. removableByCharity f \<longrightarrow> preventsAllCharity f)"
  using assms by blast

lemma the_two_predicates_in_the_saying_ascribed_to_innocent_concern_different_relations_to_fault:
  fixes venial grave :: "'f"
    and removed prevented :: "'f \<Rightarrow> bool"
  assumes "removed venial \<and> prevented grave"
    "venial \<noteq> grave"
  shows "(\<exists> x y. x \<noteq> y \<and> removed x \<and> prevented y)"
  using assms by blast

lemma the_daily_food_analogy_requires_an_active_restoration_of_what_fault_has_dimmed_in_charity:
  fixes person :: "'p"
    and venialLoss renewedFervor defectRepaired :: "'p \<Rightarrow> bool"
  assumes "venialLoss person"
    "renewedFervor person"
    "\<forall> p. venialLoss p \<longrightarrow> renewedFervor p \<longrightarrow> defectRepaired p"
  shows "\<exists> p. venialLoss p \<and> defectRepaired p"
  using assms by blast

end
