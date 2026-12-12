theory Aquinas_TheFirstCauseOfKnowingAndTheFirstThingKnown
  imports Aquinas_TheLastAbstractionAndTheAngelsKnownThroughSigns
begin

lemma a_judge_can_assess_the_case_according_to_a_rule_without_treating_the_rule_itself_as_the_case_under_judgment:
  fixes statute caseItem :: "'item"
    and usedToJudge underJudgment :: "'item \<Rightarrow> bool"
  assumes "usedToJudge statute \<and> \<not> underJudgment statute"
    "underJudgment caseItem"
  shows "statute \<noteq> caseItem \<and> \<not> (\<forall> x. usedToJudge x \<longrightarrow> underJudgment x)"
  using the_means_by_which_one_knows_and_the_object_one_considers_can_have_different_referents_in_a_single_act[where used=usedToJudge and attended=underJudgment and habit=statute and triangle=caseItem, OF assms] by blast

lemma johns_true_light_can_illuminate_the_person_who_has_yet_to_recognize_its_source:
  fixes hearer :: "'human"
    and receivesLight recognizesWord :: "'human \<Rightarrow> bool"
  assumes "\<forall> h. receivesLight h"
    "\<not> recognizesWord hearer"
  shows "(\<exists> h. receivesLight h \<and> \<not> recognizesWord h) \<and> \<not> (\<forall> h. receivesLight h \<longrightarrow> recognizesWord h)"
  using assms by blast

lemma an_image_can_be_recognized_as_a_mental_operation_before_its_original_is_identified:
  fixes early late :: "'stage"
    and recognizesImage identifiesExemplar :: "'stage \<Rightarrow> bool"
  assumes "recognizesImage early \<and> \<not> identifiesExemplar early"
    "identifiesExemplar late"
  shows "early \<noteq> late \<and> \<not> (\<forall> s. recognizesImage s \<longrightarrow> identifiesExemplar s)"
  using assms by blast

lemma johns_contrast_between_unseen_god_and_the_sons_declaration_allows_a_genuine_report_without_direct_sight:
  fixes hearer :: "'person"
    and hasSeen receivesDeclaration knowsByReport :: "'person \<Rightarrow> bool"
  assumes "\<forall> h. \<not> hasSeen h"
    "receivesDeclaration hearer"
    "\<forall> h. receivesDeclaration h \<longrightarrow> knowsByReport h"
  shows "(knowsByReport hearer \<and> \<not> hasSeen hearer) \<and> \<not> (\<forall> h. knowsByReport h \<longrightarrow> hasSeen h)"
  using assms by blast

lemma excluding_direct_access_to_a_created_separate_essence_excludes_access_to_the_uncreated_essence_on_aquinas_s_a_fortiori_premise:
  fixes angel god :: "'object"
    and directlyGrasped abstractable separate :: "'object \<Rightarrow> bool"
  assumes "\<forall> x. directlyGrasped x \<longrightarrow> abstractable x"
    "separate angel"
    "\<forall> x. separate x \<longrightarrow> \<not> abstractable x"
    "directlyGrasped god \<longrightarrow> directlyGrasped angel"
  shows "\<not> directlyGrasped angel \<and> \<not> directlyGrasped god"
  using present_natural_cognition_does_not_grasp_a_separate_essence_directly[where directlyGrasped=directlyGrasped and abstractableFromImage=abstractable and separateEssence=separate and angel=angel, OF assms(1-3)] assms(4) by blast

lemma the_things_made_can_mediate_knowledge_of_their_maker_only_after_the_created_object_is_apprehended:
  fixes creature god :: "'object"
    and through before :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and firstKnown :: "'object \<Rightarrow> bool"
  assumes "through god creature"
    "\<forall> x y. through x y \<longrightarrow> before y x"
    "\<forall> x. firstKnown x \<longrightarrow> (\<forall> y. \<not> before y x)"
  shows "(through god creature \<and> before creature god) \<and> \<not> firstKnown god"
  using knowledge_from_creatures_is_later_than_knowledge_of_the_effect[where created=creature and god=god and reachedThrough=through and knownBefore=before and firstKnown=firstKnown, OF assms] assms(1,2) by blast

lemma both_natural_and_gratuitous_light_can_serve_as_the_means_by_which_a_different_object_is_apprehended:
  fixes natural gracious stone :: "'item"
    and used attended :: "'item \<Rightarrow> bool"
  assumes "used natural \<and> \<not> attended natural"
    "used gracious \<and> \<not> attended gracious"
    "attended stone"
  shows "(natural \<noteq> stone \<and> gracious \<noteq> stone) \<and> \<not> (\<forall> x. used x \<longrightarrow> attended x)"
  using the_means_by_which_one_knows_and_the_object_one_considers_can_have_different_referents_in_a_single_act[where used=used and attended=attended and habit=natural and triangle=stone, OF assms(1,3)] the_means_by_which_one_knows_and_the_object_one_considers_can_have_different_referents_in_a_single_act[where used=used and attended=attended and habit=gracious and triangle=stone, OF assms(2,3)] by blast

lemma priority_in_causing_a_knowers_power_can_coexist_with_posteriority_among_the_objects_that_knower_discovers:
  fixes god work :: "'item"
    and causeOrder discoveryOrder :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "causeOrder god work"
    "discoveryOrder work god"
    "\<forall> x y. discoveryOrder x y \<longrightarrow> \<not> discoveryOrder y x"
  shows "(causeOrder god work \<and> \<not> discoveryOrder god work) \<and> \<not> (\<forall> x y. causeOrder x y \<longrightarrow> discoveryOrder x y)"
  using assms by blast

lemma the_conclusion_about_immediate_knowledge_requires_perfection_of_the_image_used_in_the_inference:
  fixes son human :: "'bearer"
    and image perfect :: "'bearer \<Rightarrow> bool"
  assumes "image son \<and> perfect son"
    "image human \<and> \<not> perfect human"
  shows "(image human \<and> \<not> perfect human) \<and> (\<exists> immediate. (\<forall> x. perfect x \<longrightarrow> immediate x) \<and> immediate son \<and> \<not> immediate human)"
  proof -
  have witness: "(\<forall>x. perfect x \<longrightarrow> perfect x) \<and> perfect son \<and> \<not> perfect human" using assms by blast
  show ?thesis using assms witness by blast
qed

end
