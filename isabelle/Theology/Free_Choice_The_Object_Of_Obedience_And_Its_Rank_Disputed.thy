theory Free_Choice_The_Object_Of_Obedience_And_Its_Rank_Disputed
  imports Divine_Worship_Human_Reverence_And_The_Reference_Of_An_Image_Disputed Obedience_And_Command
begin

lemma the_appeal_to_ones_own_counsel_in_sirach_requires_an_exclusion_of_freely_willed_obedience:
  fixes chosenByCounsel owedToSuperior :: "'a \<Rightarrow> bool"
    and decision :: "'a"
  assumes "chosenByCounsel decision"
    "\<forall> a. chosenByCounsel a \<longrightarrow> \<not> owedToSuperior a"
  shows "\<not> owedToSuperior decision"
  using assms by blast

lemma a_single_first_rule_excludes_a_human_directive_only_if_every_rule_is_a_first_rule:
  fixes directs firstRule :: "'r \<Rightarrow> bool"
    and humanWill :: "'r"
  assumes "\<not> firstRule humanWill"
    "\<forall> r. directs r \<longrightarrow> firstRule r"
  shows "\<not> directs humanWill"
  using assms by blast

lemma the_objection_about_gratuitous_service_treats_an_obligation_as_excluding_every_kind_of_freedom:
  fixes owed freelyPerformed :: "'a \<Rightarrow> bool"
    and service :: "'a"
  assumes "owed service"
    "\<forall> a. owed a \<longrightarrow> \<not> freelyPerformed a"
  shows "\<not> freelyPerformed service"
  using assms by blast

lemma the_command_in_hebrews_gives_a_scriptural_instance_of_an_obligation_to_a_human_superior:
  fixes humanSuperior dutyToObey :: "'c \<Rightarrow> bool"
    and caseInHebrews :: "'c"
  assumes "humanSuperior caseInHebrews"
    "dutyToObey caseInHebrews"
  shows "\<not> (\<forall> c. humanSuperior c \<longrightarrow> \<not> dutyToObey c)"
  using assms by blast

lemma choosing_to_follow_a_command_can_itself_be_an_exercise_of_ones_own_counsel:
  fixes deliberated owed externallyNecessitated :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "deliberated response"
    "owed response"
    "\<not> externallyNecessitated response"
  shows "deliberated response \<and> \<not> (\<forall> a. owed a \<longrightarrow> externallyNecessitated a)"
  using assms by blast

lemma a_directive_can_be_a_secondary_rule_by_being_itself_measured_by_the_first:
  fixes directs measuredByFirst :: "'r \<Rightarrow> bool"
    and humanRule :: "'r"
  assumes "directs humanRule"
    "measuredByFirst humanRule"
  shows "\<not> (\<forall> r. directs r \<longrightarrow> \<not> measuredByFirst r)"
  using assms by blast

lemma freedom_in_the_agent_and_freedom_from_obligation_in_the_work_can_diverge:
  fixes due freelyWilled :: "'a \<Rightarrow> bool"
    and promptService :: "'a"
  assumes "due promptService"
    "freelyWilled promptService"
  shows "\<not> (\<forall> a. due a \<longrightarrow> \<not> freelyWilled a)"
  using assms by blast

lemma ambroses_general_description_of_sin_as_disobedience_needs_a_matching_sense_for_the_opposed_virtue:
  fixes sin materialBreach formalContempt :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> materialBreach a"
    "\<forall> a. materialBreach a \<longrightarrow> formalContempt a"
  shows "\<forall> a. sin a \<longrightarrow> formalContempt a"
  using assms by blast

lemma the_objection_excludes_a_special_virtue_by_denying_both_the_theological_and_the_moral_classes:
  fixes special theological moral :: "'v \<Rightarrow> bool"
    and obedience :: "'v"
  assumes "\<forall> v. special v \<longrightarrow> theological v \<or> moral v"
    "\<not> theological obedience"
    "\<not> moral obedience"
  shows "\<not> special obedience"
  using assms by blast

lemma gregorys_less_of_ones_own_will_appears_to_oppose_virtue_only_if_choice_and_preference_for_the_act_are_identical:
  fixes chooses prefersApartFromCommand :: "'a \<Rightarrow> bool"
    and difficultAct :: "'a"
  assumes "chooses difficultAct"
    "\<not> prefersApartFromCommand difficultAct"
  shows "\<not> (\<forall> a. chooses a \<longrightarrow> prefersApartFromCommand a)"
  using assms by blast

lemma different_ranks_of_superiors_imply_different_species_of_obedience_only_if_rank_specifies_the_object:
  fixes rankOfIssuer :: "'a \<Rightarrow> 'r"
    and kindOfObedience :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "rankOfIssuer first \<noteq> rankOfIssuer second"
    "\<forall> a b. kindOfObedience a = kindOfObedience b \<longrightarrow> rankOfIssuer a = rankOfIssuer b"
  shows "kindOfObedience first \<noteq> kindOfObedience second"
  using assms by blast

lemma the_cited_division_of_justice_recognizes_obedience_as_a_part:
  fixes classifiedPart recognizedVirtue :: "'v \<Rightarrow> bool"
    and obedience :: "'v"
  assumes "classifiedPart obedience"
    "\<forall> v. classifiedPart v \<longrightarrow> recognizedVirtue v"
  shows "recognizedVirtue obedience"
  using assms by blast

lemma performance_of_a_commanded_just_act_can_have_justice_as_its_intended_ground:
  fixes fulfillsCommand intendsCommand :: "'a \<Rightarrow> bool"
    and justAct :: "'a"
  assumes "fulfillsCommand justAct"
    "\<not> intendsCommand justAct"
  shows "\<not> (\<forall> a. fulfillsCommand a \<longrightarrow> intendsCommand a)"
  using assms by blast

lemma excess_in_obedience_can_concern_the_wrong_authority_or_subject_matter:
  fixes fitting recipientDue matterDue :: "'a \<Rightarrow> bool"
    and compliance :: "'a"
  assumes "\<forall> a. fitting a \<longrightarrow> recipientDue a \<and> matterDue a"
    "\<not> recipientDue compliance \<or> \<not> matterDue compliance"
  shows "\<not> fitting compliance"
  using assms by blast

lemma a_pleasant_command_can_be_fulfilled_freely_for_the_commands_own_sake:
  fixes pleasant intendsCommand :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "pleasant act"
    "intendsCommand act"
  shows "\<not> (\<forall> a. pleasant a \<longrightarrow> \<not> intendsCommand a)"
  using assms by blast

lemma different_grounds_of_reverence_can_lead_to_one_formal_object_of_obedience:
  fixes groundOfReverence :: "'a \<Rightarrow> 'r"
    and objectOfObedience :: "'a \<Rightarrow> 'o"
    and filial civic :: "'a"
  assumes "groundOfReverence filial \<noteq> groundOfReverence civic"
    "objectOfObedience filial = objectOfObedience civic"
  shows "\<not> (\<forall> a b. objectOfObedience a = objectOfObedience b \<longrightarrow> groundOfReverence a = groundOfReverence b)"
  using assms by blast

lemma the_argument_from_samuels_comparison_of_obedience_and_sacrifice_requires_generalizing_the_particular_ranking:
  fixes betterInSaulsCase ranksHigher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and obedience sacrifice :: "'v"
  assumes "betterInSaulsCase obedience sacrifice"
    "\<forall> v w. betterInSaulsCase v w \<longrightarrow> ranksHigher v w"
  shows "ranksHigher obedience sacrifice"
  using assms by blast

lemma a_disposition_that_helps_form_other_virtues_outranks_them_only_under_an_added_priority_principle:
  fixes disposesToward greaterDignity :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and obedience other :: "'v"
  assumes "disposesToward obedience other"
    "\<forall> a b. disposesToward a b \<longrightarrow> greaterDignity a b"
  shows "greaterDignity obedience other"
  using assms by blast

lemma a_good_omitted_in_a_particular_case_does_not_prove_that_all_acts_of_its_kind_rank_below_obedience:
  fixes optional omittedForObedience :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "optional work \<and> omittedForObedience work"
  shows "\<exists> a. optional a \<and> omittedForObedience a"
  using assms by blast

lemma gregory_ascribes_the_praise_of_obedience_to_charity_rather_than_fear_of_punishment:
  fixes suppliesGroundForPraise priorInDignity :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity obedience :: "'v"
  assumes "suppliesGroundForPraise charity obedience"
    "\<forall> a b. suppliesGroundForPraise a b \<longrightarrow> priorInDignity a b"
  shows "priorInDignity charity obedience"
  using assms by blast

lemma sauls_offering_cannot_count_as_obedient_sacrifice_when_it_contravenes_the_specific_command:
  fixes sacrifice consistentWithCommand obedient :: "'a \<Rightarrow> bool"
    and saulsOffering :: "'a"
  assumes "sacrifice saulsOffering"
    "\<not> consistentWithCommand saulsOffering"
    "\<forall> a. obedient a \<longrightarrow> consistentWithCommand a"
  shows "sacrifice saulsOffering \<and> \<not> obedient saulsOffering"
  using assms by blast

lemma infused_virtue_can_precede_the_first_act_of_obedience_in_the_order_of_time:
  fixes earlier :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and infusion firstObedience :: "'e"
  assumes "earlier infusion firstObedience"
    "\<forall> a b. earlier a b \<longrightarrow> \<not> earlier b a"
  shows "\<not> earlier firstObedience infusion"
  using assms by blast

lemma permission_to_omit_an_optional_good_for_obedience_does_not_extend_to_goods_that_bind_without_exception:
  fixes necessary mayOmitForObedience :: "'a \<Rightarrow> bool"
    and loveOfGod optionalWork :: "'a"
  assumes "necessary loveOfGod"
    "\<forall> a. necessary a \<longrightarrow> \<not> mayOmitForObedience a"
    "mayOmitForObedience optionalWork"
  shows "(\<not> mayOmitForObedience loveOfGod) \<and> mayOmitForObedience optionalWork"
  using assms by blast

end
