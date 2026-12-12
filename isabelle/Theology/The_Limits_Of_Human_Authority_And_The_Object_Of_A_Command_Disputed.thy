theory The_Limits_Of_Human_Authority_And_The_Object_Of_A_Command_Disputed
  imports Free_Choice_The_Object_Of_Obedience_And_Its_Rank_Disputed
begin

lemma the_instruction_in_matthew_would_be_a_counterexample_only_if_it_imposed_a_binding_precept:
  fixes instructed bindingDisobedience bindingPrecept :: "'a \<Rightarrow> bool"
    and publication :: "'a"
  assumes "instructed publication"
    "\<not> bindingPrecept publication"
    "\<forall> a. bindingDisobedience a \<longrightarrow> bindingPrecept a"
  shows "instructed publication \<and> \<not> bindingDisobedience publication"
  using assms by blast

lemma the_scriptural_cases_challenge_universal_obedience_only_if_the_relevant_precept_is_opposed_to_virtue:
  fixes scripturallyCommanded contraryToVirtue oughtPerform :: "'a \<Rightarrow> bool"
    and narrated :: "'a"
  assumes "scripturallyCommanded narrated"
    "contraryToVirtue narrated"
    "\<forall> a. contraryToVirtue a \<longrightarrow> \<not> oughtPerform a"
  shows "\<not> (\<forall> a. scripturallyCommanded a \<longrightarrow> oughtPerform a)"
  using assms by blast

lemma the_objection_assumes_that_obedience_requires_identity_of_every_material_object_willed:
  fixes obedient sharesEveryObject :: "'a \<Rightarrow> bool"
    and agent :: "'a"
  assumes "\<not> sharesEveryObject agent"
    "\<forall> a. obedient a \<longrightarrow> sharesEveryObject a"
  shows "\<not> obedient agent"
  using assms by blast

lemma the_profession_in_exodus_commits_the_people_to_what_the_lord_has_spoken:
  fixes spokenByGod pledgedToPerform :: "'a \<Rightarrow> bool"
    and instruction :: "'a"
  assumes "spokenByGod instruction"
    "\<forall> a. spokenByGod a \<longrightarrow> pledgedToPerform a"
  shows "pledgedToPerform instruction"
  using assms by blast

lemma gregorys_reading_distinguishes_christs_exemplary_instruction_from_a_precept_intended_to_bind:
  fixes exemplifiesHumility intendedToBind :: "'a \<Rightarrow> bool"
    and instruction :: "'a"
  assumes "exemplifiesHumility instruction"
    "\<not> intendedToBind instruction"
  shows "\<not> (\<forall> a. exemplifiesHumility a \<longrightarrow> intendedToBind a)"
  using assms by blast

lemma departing_from_a_usual_description_of_virtue_and_opposing_virtue_are_distinct_predicates_in_the_reply:
  fixes departsFromUsual fitsDivineOrder opposesVirtue :: "'a \<Rightarrow> bool"
    and biblicalCase :: "'a"
  assumes "departsFromUsual biblicalCase"
    "fitsDivineOrder biblicalCase"
    "\<forall> a. fitsDivineOrder a \<longrightarrow> \<not> opposesVirtue a"
  shows "\<not> (\<forall> a. departsFromUsual a \<longrightarrow> opposesVirtue a)"
  using assms by blast

lemma the_earlier_comparison_of_two_right_wills_distinguishes_moral_conformity_from_identity_of_immediate_objects:
  fixes intends suitableToOffice orderedToCommon :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and upright :: "'p \<Rightarrow> bool"
    and judge family :: "'p"
    and sentence preservation :: "'g"
  assumes "intends judge sentence \<and> suitableToOffice judge sentence \<and> orderedToCommon judge sentence"
    "intends family preservation \<and> suitableToOffice family preservation \<and> orderedToCommon family preservation"
    "\<forall> p g. intends p g \<longrightarrow> suitableToOffice p g \<longrightarrow> orderedToCommon p g \<longrightarrow> upright p"
    "sentence \<noteq> preservation"
  shows "upright judge \<and> upright family \<and> sentence \<noteq> preservation"
  by (rule opposite_material_objects_and_right_wills[where intends=intends and suitableToOffice=suitableToOffice and orderedToCommon=orderedToCommon]) (use assms in auto)+

lemma the_objection_reads_all_things_in_colossians_without_a_domain_restriction:
  fixes withinJurisdiction binds :: "'a \<Rightarrow> bool"
    and privateChoice :: "'a"
  assumes "\<not> withinJurisdiction privateChoice"
    "\<forall> a. binds a \<longrightarrow> withinJurisdiction a"
  shows "\<not> (\<forall> a. binds a)"
  using assms by blast

lemma moses_mediation_identifies_the_words_conveyed_as_divine_only_on_the_premise_of_actual_commission:
  fixes utteredByMediator withinCommission binding :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. utteredByMediator a \<longrightarrow> withinCommission a"
    "\<forall> a. withinCommission a \<longrightarrow> binding a"
  shows "\<forall> a. utteredByMediator a \<longrightarrow> binding a"
  using assms by blast

lemma the_analogy_between_three_religious_vows_cannot_enlarge_the_domain_of_the_vow_of_obedience:
  fixes domain :: "'v \<Rightarrow> 'd"
    and poverty obedience :: "'v"
    and universalDomain :: "'d"
  assumes "domain poverty = universalDomain"
    "domain obedience = domain poverty"
  shows "domain obedience = universalDomain"
  using assms by metis

lemma the_priority_in_acts_five_excludes_a_human_command_that_conflicts_with_a_higher_one:
  fixes binding withinScope contraryToHigher :: "'a \<Rightarrow> bool"
    and command :: "'a"
  assumes "\<forall> a. binding a \<longrightarrow> withinScope a"
    "\<forall> a. binding a \<longrightarrow> \<not> contraryToHigher a"
    "contraryToHigher command"
  shows "\<not> binding command"
  by (rule a_human_command_can_fail_through_scope_or_a_higher_command[where withinScope=withinScope and contraryToHigher=contraryToHigher]) (use assms in auto)+

lemma pauls_everything_can_be_read_as_quantification_within_the_superiors_right:
  fixes withinRight binds :: "'a \<Rightarrow> bool"
    and choiceOfMarriage :: "'a"
  assumes "\<forall> a. withinRight a \<longrightarrow> binds a"
    "\<not> binds choiceOfMarriage"
  shows "(\<forall> a. withinRight a \<longrightarrow> binds a) \<and> \<not> (\<forall> a. binds a)"
  using assms by blast

lemma a_human_mediator_can_convey_authority_within_a_domain_while_other_matters_remain_immediately_subject_to_god:
  fixes governedByGod mediatedBySuperior :: "'a \<Rightarrow> bool"
    and interiorAct :: "'a"
  assumes "governedByGod interiorAct"
    "\<not> mediatedBySuperior interiorAct"
  shows "\<not> (\<forall> a. governedByGod a \<longrightarrow> mediatedBySuperior a)"
  using assms by blast

lemma obligatory_optional_lawful_and_unlawful_compliance_have_different_status_under_a_religious_rule:
  fixes required lawful :: "'a \<Rightarrow> bool"
    and additional illicit :: "'a"
  assumes "lawful additional \<and> \<not> required additional"
    "\<not> lawful illicit"
  shows "(\<not> (\<forall> a. lawful a \<longrightarrow> required a)) \<and> \<not> (\<forall> a. lawful a)"
  using assms by blast

lemma the_royal_children_analogy_in_matthew_requires_transferring_a_temporal_privilege_to_all_believers:
  fixes believes childOfGod exemptFromCivilDuty :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. believes p \<longrightarrow> childOfGod p"
    "\<forall> p. childOfGod p \<longrightarrow> exemptFromCivilDuty p"
  shows "\<forall> p. believes p \<longrightarrow> exemptFromCivilDuty p"
  using assms by blast

lemma romans_on_release_from_the_old_law_would_exempt_civil_law_only_if_the_same_ground_for_cessation_applied:
  fixes ceases :: "'l \<Rightarrow> bool"
    and oldPrefigurement civilLaw :: "'l"
  assumes "ceases oldPrefigurement"
    "ceases oldPrefigurement \<longrightarrow> ceases civilLaw"
  shows "ceases civilLaw"
  using assms by blast

lemma augustines_comparison_with_robbery_challenges_rule_without_justice_but_does_not_cover_every_civil_government:
  fixes unjust civilDebtFails :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. unjust c"
    "\<forall> c. unjust c \<longrightarrow> civilDebtFails c"
  shows "\<forall> c. civilDebtFails c"
  using assms by blast

lemma titus_and_first_peter_supply_an_instance_of_civil_subjection_within_the_epistles_scope:
  fixes christian hasCivilDuty :: "'p \<Rightarrow> bool"
    and addressee :: "'p"
  assumes "christian addressee"
    "hasCivilDuty addressee"
  shows "\<not> (\<forall> p. christian p \<longrightarrow> \<not> hasCivilDuty p)"
  using assms by blast

lemma spiritual_freedom_and_a_temporal_obligation_can_be_predicated_of_the_same_person:
  fixes freeFromSin subjectToTemporalDuty :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "freeFromSin believer"
    "subjectToTemporalDuty believer"
  shows "\<not> (\<forall> p. freeFromSin p \<longrightarrow> \<not> subjectToTemporalDuty p)"
  using assms by blast

lemma fulfillment_of_a_prefiguring_rite_does_not_by_itself_supply_a_reason_for_the_cessation_of_human_law:
  fixes professesStillFuture appropriateAfterFulfillment :: "'r \<Rightarrow> bool"
    and rite :: "'r"
  assumes "professesStillFuture rite"
    "\<forall> r. appropriateAfterFulfillment r \<longrightarrow> \<not> professesStillFuture r"
  shows "\<not> appropriateAfterFulfillment rite"
  by (rule a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled[where professesStillFuture=professesStillFuture]) (use assms in auto)+

lemma a_public_office_or_its_command_must_meet_the_requirements_of_justice_to_bind_by_its_own_title:
  fixes bindsByTitle justAuthority justMatter :: "'c \<Rightarrow> bool"
    and directive :: "'c"
  assumes "\<forall> c. bindsByTitle c \<longrightarrow> justAuthority c \<and> justMatter c"
    "\<not> justAuthority directive \<or> \<not> justMatter directive"
  shows "\<not> bindsByTitle directive"
  using assms by blast

end
