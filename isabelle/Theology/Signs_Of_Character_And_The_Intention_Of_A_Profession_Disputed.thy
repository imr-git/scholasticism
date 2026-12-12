theory Signs_Of_Character_And_The_Intention_Of_A_Profession_Disputed
  imports The_Gravity_Of_False_Speech_And_The_Grounds_Of_Reward_Disputed Pretense_And_Hypocrisy
begin

lemma the_scriptural_examples_challenge_universal_fault_only_if_they_are_simulation_in_the_strict_sense:
  fixes figure simulation fault :: "'a \<Rightarrow> bool"
    and exampleAct :: "'a"
  assumes "figure exampleAct"
    "\<forall> a. figure a \<longrightarrow> simulation a"
    "\<not> fault exampleAct"
  shows "\<not> (\<forall> a. simulation a \<longrightarrow> fault a)"
  using assms by blast

lemma the_appeal_to_jeromes_use_of_simulation_requires_that_usefulness_exclude_fault_in_the_same_respect:
  fixes calledSimulation useful fault :: "'a \<Rightarrow> bool"
    and narratedAct :: "'a"
  assumes "calledSimulation narratedAct"
    "useful narratedAct"
    "\<forall> a. useful a \<longrightarrow> \<not> fault a"
  shows "\<not> (\<forall> a. calledSimulation a \<longrightarrow> fault a)"
  using assms by blast

lemma oppositeness_of_the_subject_matter_does_not_reverse_the_evaluation_of_feigning_without_a_further_rule:
  fixes bad good :: "'a \<Rightarrow> bool"
    and showGood showEvil :: "'a"
  assumes "bad showGood"
    "bad showGood \<longrightarrow> good showEvil"
  shows "good showEvil"
  using assms by blast

lemma the_appeal_to_isaiah_identifies_omission_of_publication_with_an_act_of_simulation:
  fixes omitsPublicity simulates blameworthy :: "'a \<Rightarrow> bool"
    and silence :: "'a"
  assumes "omitsPublicity silence"
    "\<forall> a. omitsPublicity a \<longrightarrow> simulates a"
    "\<not> blameworthy silence"
  shows "\<not> (\<forall> a. simulates a \<longrightarrow> blameworthy a)"
  using assms by blast

lemma the_gloss_compares_feigned_holiness_with_an_acknowledged_fault:
  fixes worse :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and fault :: "'a \<Rightarrow> bool"
    and pretence openFault :: "'a"
  assumes "worse pretence openFault"
    "fault openFault"
    "\<forall> a b. worse a b \<longrightarrow> fault b \<longrightarrow> fault a"
  shows "fault pretence"
  using assms by blast

lemma the_intended_meaning_of_an_enacted_figure_explains_how_ambroses_and_gregorys_readings_avoid_false_assertion:
  fixes figure :: "'w"
    and spiritual surface :: "'t"
    and intended :: "'w \<Rightarrow> 't"
    and asserted :: "'w \<Rightarrow> 't \<Rightarrow> bool"
  assumes "intended figure = spiritual"
    "\<forall> w t. asserted w t \<longleftrightarrow> intended w = t"
    "spiritual \<noteq> surface"
  shows "asserted figure spiritual \<and> \<not> asserted figure surface"
  by (rule the_literal_sense_of_a_scriptural_figure_can_be_the_intended_spiritual_reality[where intended=intended]) (use assms in auto)+

lemma a_persons_reward_for_zeal_does_not_establish_approval_of_every_deed_in_the_narrative:
  fixes groundOfCommendation :: "'a \<Rightarrow> bool"
    and zeal deed :: "'a"
  assumes "groundOfCommendation zeal"
    "\<forall> a. groundOfCommendation a \<longrightarrow> a = zeal"
    "deed \<noteq> zeal"
  shows "groundOfCommendation zeal \<and> \<not> groundOfCommendation deed"
  using assms by blast

lemma the_fault_of_the_false_sign_and_the_fault_it_purports_to_exhibit_can_be_distinct:
  fixes incurs depicts :: "'a \<Rightarrow> 'f \<Rightarrow> bool"
    and act :: "'a"
    and falseSign portrayed :: "'f"
  assumes "incurs act falseSign"
    "depicts act portrayed"
    "\<not> incurs act portrayed"
  shows "falseSign \<noteq> portrayed \<and> \<not> (\<forall> f. depicts act f \<longrightarrow> incurs act f)"
  using assms by blast

lemma omission_of_a_true_sign_is_distinct_from_positively_signifying_a_falsehood:
  fixes makesFalseSign simulates omitsSign :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "omitsSign omission"
    "\<not> makesFalseSign omission"
    "\<forall> a. simulates a \<longrightarrow> makesFalseSign a"
  shows "\<exists> a. omitsSign a \<and> \<not> simulates a"
  using assms by blast

lemma the_public_alms_in_matthew_can_be_a_real_deed_although_the_purpose_it_suggests_is_disputed:
  fixes hypocritical didDeed :: "'a \<Rightarrow> bool"
    and alms :: "'a"
  assumes "hypocritical alms"
    "didDeed alms"
  shows "\<not> (\<forall> a. hypocritical a \<longrightarrow> \<not> didDeed a)"
  using assms by blast

lemma gregorys_case_of_weakness_challenges_an_inference_from_a_falling_short_to_hypocrisy:
  fixes fallsShort hypocritical :: "'a \<Rightarrow> bool"
    and weak :: "'a"
  assumes "fallsShort weak"
    "\<not> hypocritical weak"
  shows "\<not> (\<forall> a. fallsShort a \<longrightarrow> hypocritical a)"
  using assms by blast

lemma the_objection_opposes_intention_to_action_by_taking_the_descriptions_as_exclusive:
  fixes inward outward :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "inward act"
    "\<forall> a. inward a \<longrightarrow> \<not> outward a"
  shows "\<not> outward act"
  using assms by blast

lemma isidores_translation_supplies_an_instance_of_the_false_appearance_of_a_character:
  fixes displaysGood possessesGood assumesFalsePersona :: "'a \<Rightarrow> bool"
    and caseOfIsidore :: "'a"
  assumes "displaysGood caseOfIsidore"
    "\<not> possessesGood caseOfIsidore"
    "\<forall> a. displaysGood a \<longrightarrow> \<not> possessesGood a \<longrightarrow> assumesFalsePersona a"
  shows "assumesFalsePersona caseOfIsidore"
  using assms by blast

lemma performance_of_a_genuine_alms_and_a_false_appearance_about_its_purpose_can_coincide:
  fixes performed :: "'a \<Rightarrow> bool"
    and professed actual :: "'a \<Rightarrow> 'e"
    and alms :: "'a"
    and service acclaim :: "'e"
  assumes "performed alms"
    "professed alms = service"
    "actual alms = acclaim"
    "service \<noteq> acclaim"
  shows "performed alms \<and> professed alms \<noteq> actual alms"
  using assms by blast

lemma a_profession_can_truthfully_signify_an_obligation_even_if_observance_later_falls_short:
  fixes boundToWorks completePerformance professesState :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "professesState person"
    "\<forall> p. professesState p \<longrightarrow> boundToWorks p"
    "\<not> completePerformance person"
  shows "boundToWorks person \<and> \<not> (\<forall> p. boundToWorks p \<longrightarrow> completePerformance p)"
  using assms by blast

lemma the_outward_sign_and_the_inward_purpose_occupy_distinct_roles_in_the_same_case:
  fixes indicates :: "'s \<Rightarrow> 'g"
    and actual :: "'g"
    and sign :: "'s"
    and apparent :: "'g"
  assumes "indicates sign = apparent"
    "apparent \<noteq> actual"
  shows "indicates sign \<noteq> actual"
  using assms by blast

end
