theory Aquinas_SocratesKnowingThatHeThinksAndTheInquiryIntoWhatAMindIs
  imports Aquinas_TheAstronomersEclipseTheRainBirdAndAugustinesQuestionAboutDreams Lombard_Created_Vestige_Arguments
begin

lemma augustines_self_love_argument_gives_a_known_self_without_showing_that_its_nature_was_first_known_by_a_definition:
  fixes inquiry :: "'state"
    and loves knows remembers definesMind :: "'state \<Rightarrow> bool"
  assumes "\<forall> s. loves s \<longrightarrow> knows s"
    "loves inquiry \<and> \<not> definesMind inquiry"
  shows "(knows inquiry \<and> \<not> definesMind inquiry) \<and> (\<forall> s. \<not> knows s \<longrightarrow> \<not> loves s) \<and> (((\<forall> s. (loves s \<or> remembers s) \<longrightarrow> knows s) \<longleftrightarrow> (\<forall> s. remembers s \<longrightarrow> knows s)))"
  proof -
  note h = adding_self_remembrance_to_the_argument_from_self_love_requires_a_separate_premise_about_knowledge[where loves=loves and knows=knows and remembers=remembers, OF assms(1)]
  show ?thesis using h assms by blast
qed

lemma a_common_intellectual_genus_does_not_make_the_mode_of_self_knowledge_common_to_an_angel_and_a_human:
  fixes angel human :: "'being"
    and intellectual alreadyActual byEssence :: "'being \<Rightarrow> bool"
  assumes "intellectual angel \<and> intellectual human"
    "alreadyActual angel \<and> \<not> alreadyActual human"
    "\<forall> x. byEssence x \<longleftrightarrow> alreadyActual x"
  shows "(byEssence angel \<and> \<not> byEssence human) \<and> \<not> (\<forall> x. intellectual x \<longrightarrow> byEssence x)"
  using assms by blast

lemma a_form_shared_in_an_actual_act_of_intellection_need_not_be_an_act_already_inherent_in_the_unexercised_power:
  fixes early late :: "'stage"
    and form :: "'form"
    and canReceive hasForm :: "'stage \<Rightarrow> 'form \<Rightarrow> bool"
    and knowsBy :: "'stage \<Rightarrow> 'form \<Rightarrow> bool"
  assumes "canReceive early form \<and> \<not> hasForm early form"
    "hasForm late form"
    "\<forall> s f. knowsBy s f \<longleftrightarrow> hasForm s f"
  shows "(\<not> knowsBy early form \<and> knowsBy late form) \<and> \<not> (\<forall> s f. canReceive s f \<longrightarrow> knowsBy s f)"
  using assms by blast

lemma the_intellect_itself_can_become_an_object_under_the_condition_that_makes_other_actual_intelligibles_known:
  fixes mind nature :: "'object"
    and species :: "'form"
    and madeActual reaches :: "'object \<Rightarrow> 'form \<Rightarrow> bool"
  assumes "madeActual mind species \<and> madeActual nature species"
    "\<forall> x f. madeActual x f \<longrightarrow> reaches x f"
  shows "(reaches mind species \<and> reaches nature species) \<and> (\<exists> f. reaches mind f \<and> reaches nature f)"
  using assms by blast

lemma a_potential_colour_requires_actual_coloration_to_be_seen_and_prime_matter_is_known_by_its_relation_to_form:
  fixes bare coloured matter :: "'object"
    and canHaveColour hasColour seen consideredThroughForm :: "'object \<Rightarrow> bool"
  assumes "canHaveColour bare \<and> \<not> hasColour bare"
    "seen coloured"
    "\<forall> x. seen x \<longrightarrow> hasColour x"
    "consideredThroughForm matter \<and> \<not> seen matter"
  shows "(\<not> seen bare \<and> hasColour coloured) \<and> (\<exists> x. consideredThroughForm x \<and> \<not> seen x) \<and> \<not> (\<forall> x. canHaveColour x \<longrightarrow> seen x)"
  using assms by blast

lemma an_angels_knowing_its_own_essence_is_compatible_with_needing_a_likeness_to_know_something_else:
  fixes god angel :: "'being"
    and own other :: "'object"
    and byEssence byLikeness :: "'being \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "\<forall> x. byEssence god x"
    "byEssence angel own"
    "byLikeness angel other \<and> \<not> byEssence angel other"
  shows "(byEssence god other \<and> \<not> byEssence angel other) \<and> byEssence angel own \<and> byLikeness angel other \<and> god \<noteq> angel"
  using assms by blast

lemma socrates_can_recognize_that_he_thinks_while_still_having_to_inquire_into_the_nature_of_thought:
  fixes socrates :: "'subject"
    and thought :: "'act"
    and performs aware :: "'subject \<Rightarrow> 'act \<Rightarrow> bool"
    and recognizesSelf definesMind :: "'subject \<Rightarrow> bool"
  assumes "performs socrates thought"
    "\<forall> x t. performs x t \<longrightarrow> aware x t"
    "\<forall> x t. performs x t \<longrightarrow> aware x t \<longrightarrow> recognizesSelf x"
    "\<not> definesMind socrates"
  shows "(recognizesSelf socrates \<and> \<not> definesMind socrates) \<and> \<not> (\<forall> x. recognizesSelf x \<longrightarrow> definesMind x)"
  proof -
  note h = a_mind_perceives_its_existence_through_its_present_operation[where mind=socrates and understanding=thought and performs=performs and awareOf=aware and selfPresent=recognizesSelf, OF assms(1-3)]
  show ?thesis using h assms(4) by blast
qed

lemma anothers_report_of_his_present_thought_and_a_common_truth_about_mind_have_different_conditions_of_access:
  fixes ownReport commonTruth :: "'claim"
    and heard trusted seesForOneself :: "'claim \<Rightarrow> bool"
  assumes "heard ownReport \<and> heard commonTruth"
    "trusted ownReport \<and> \<not> seesForOneself ownReport"
    "seesForOneself commonTruth"
  shows "(trusted ownReport \<and> \<not> seesForOneself ownReport) \<and> (heard commonTruth \<and> seesForOneself commonTruth) \<and> \<not> (\<forall> c. heard c \<longrightarrow> seesForOneself c)"
  using assms by blast

lemma being_the_thing_itself_that_is_known_does_not_exclude_reaching_it_through_its_operation:
  fixes mind principle :: "'object"
    and properObject mediated :: "'object \<Rightarrow> bool"
  assumes "properObject mind \<and> mediated mind"
    "properObject principle \<and> \<not> mediated principle"
  shows "(properObject mind \<and> mediated mind) \<and> mind \<noteq> principle \<and> \<not> (\<forall> x. properObject x \<longrightarrow> \<not> mediated x)"
  using assms by blast

lemma actualizing_an_object_for_a_knower_and_being_an_actually_intelligible_subsistent_essence_are_distinct_roles:
  fixes agent angel :: "'power"
    and actualizesImages actualAsFirstObject :: "'power \<Rightarrow> bool"
  assumes "actualizesImages agent \<and> \<not> actualAsFirstObject agent"
    "actualAsFirstObject angel"
  shows "agent \<noteq> angel \<and> \<not> (\<forall> x. actualizesImages x \<longrightarrow> actualAsFirstObject x)"
  using assms by blast

lemma the_immateriality_of_an_abstracted_likeness_does_not_transfer_to_the_essence_of_its_material_original:
  fixes material angel :: "'object"
    and species :: "'form"
    and through :: "'object \<Rightarrow> 'form \<Rightarrow> bool"
    and formImmaterial :: "'form \<Rightarrow> bool"
    and essenceImmaterial :: "'object \<Rightarrow> bool"
  assumes "through material species \<and> formImmaterial species \<and> \<not> essenceImmaterial material"
    "essenceImmaterial angel"
  shows "(\<exists> f. through material f \<and> formImmaterial f) \<and> material \<noteq> angel \<and> \<not> (\<forall> x f. through x f \<longrightarrow> formImmaterial f \<longrightarrow> essenceImmaterial x)"
  using assms by blast

end
