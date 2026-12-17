theory Aquinas_NaturalGoodsVoluntaryFaultAndTheReportOfPorphyry
  imports Aquinas_TheClaimToDivineLikenessAndTwoWaysOfSeekingTheLastEnd Lombard_First_Evil_And_Privation_Arguments
begin

lemma a_kind_of_spirit_essentially_disposed_to_deceive_would_be_naturally_evil_if_deceit_were_already_a_fault_of_its_nature:
  fixes deceivingKind naturallyDeceives naturallyEvil :: "'person \<Rightarrow> bool"
  assumes "\<exists> p. deceivingKind p"
    "\<forall> p. deceivingKind p \<longrightarrow> naturallyDeceives p"
    "\<forall> p. naturallyDeceives p \<longrightarrow> naturallyEvil p"
  shows "\<exists> p. deceivingKind p \<and> naturallyEvil p"
  using assms by blast

lemma wisdoms_description_of_some_human_beings_reaches_angelic_nature_only_if_an_innate_fault_transfers_between_created_kinds:
  fixes human angel :: "'kind"
    and creature admitsNaturalFault :: "'kind \<Rightarrow> bool"
  assumes "creature human \<and> creature angel"
    "admitsNaturalFault human"
    "\<forall> x y. creature x \<longrightarrow> creature y \<longrightarrow> admitsNaturalFault x \<longrightarrow> admitsNaturalFault y"
  shows "admitsNaturalFault human \<and> admitsNaturalFault angel"
  using assms by blast

lemma the_fox_and_wolf_supply_examples_of_inborn_conduct_while_an_inference_to_inborn_moral_fault_requires_a_further_evaluation:
  fixes fox wolf :: "'person"
    and craft rapacity :: "'kind"
    and created :: "'person \<Rightarrow> bool"
    and characteristic calledVicious :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "created fox \<and> created wolf"
    "characteristic fox craft \<and> characteristic wolf rapacity"
    "calledVicious fox craft \<and> calledVicious wolf rapacity"
  shows "(\<exists> p k. created p \<and> characteristic p k \<and> calledVicious p k) \<and> (\<exists> p. created p \<and> characteristic p rapacity)"
  using assms by blast

lemma the_evil_of_a_fallen_spirit_as_a_loss_of_its_proper_exercise_presupposes_a_good_nature_to_undergo_the_loss:
  fixes fallen :: "'person"
    and natureGood privation wicked :: "'person \<Rightarrow> bool"
  assumes "wicked fallen"
    "\<forall> p. wicked p \<longrightarrow> privation p"
    "\<forall> p. privation p \<longrightarrow> natureGood p"
  shows "(natureGood fallen \<and> privation fallen) \<and> \<not> (\<forall> p. wicked p \<longrightarrow> \<not> natureGood p)"
  using a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked[where human=fallen and goodNature=natureGood and defective=privation and wicked=wicked, OF assms] assms(2) by blast

lemma fire_can_naturally_seek_its_own_effect_and_consume_another_thing_without_having_destruction_as_its_natural_object:
  fixes heating destruction :: "'kind"
    and sought followsEffect :: "'kind \<Rightarrow> bool"
  assumes "sought heating"
    "followsEffect destruction"
    "heating \<noteq> destruction"
    "\<forall> k. sought k \<longrightarrow> k = heating"
  shows "(sought heating \<and> followsEffect destruction) \<and> \<not> sought destruction \<and> \<not> (\<forall> k. followsEffect k \<longrightarrow> sought k)"
  using assms by metis

lemma the_intellectual_natures_orientation_to_good_under_its_universal_description_excludes_an_intrinsically_evil_nature:
  fixes spirit :: "'person"
    and demon intellect universalGood essentiallyEvil voluntarilyWrong :: "'person \<Rightarrow> bool"
  assumes "demon spirit"
    "\<forall> p. demon p \<longrightarrow> intellect p"
    "\<forall> p. intellect p \<longrightarrow> universalGood p"
    "\<forall> p. essentiallyEvil p \<longrightarrow> \<not> universalGood p"
    "voluntarilyWrong spirit"
  shows "(universalGood spirit \<and> \<not> essentiallyEvil spirit) \<and> \<not> (\<forall> p. voluntarilyWrong p \<longrightarrow> essentiallyEvil p)"
  proof -
    have n: "\<not> essentiallyEvil spirit" using a_demon_is_not_evil_by_nature[where demon=demon and hasNature=intellect and naturalOrientation=universalGood and essentiallyEvil=essentiallyEvil, OF assms(2,3,4)] assms(1) by blast
    show ?thesis using n assms(1,2,3,5) by blast
  qed

lemma reporting_the_hypothesis_of_an_inherently_deceitful_kind_leaves_open_the_reporters_assent_to_it:
  fixes porphyry adherent :: "'person"
    and doctrine :: "'kind"
    and reports affirms :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and doubts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "reports porphyry doctrine"
    "doubts porphyry doctrine"
    "\<forall> p k. doubts p k \<longrightarrow> \<not> affirms p k"
    "affirms adherent doctrine"
  shows "(reports porphyry doctrine \<and> \<not> affirms porphyry doctrine) \<and> porphyry \<noteq> adherent \<and> \<not> (\<forall> p k. reports p k \<longrightarrow> affirms p k)"
  using assms by metis

lemma a_settled_habit_and_a_sensory_proclivity_are_two_grounds_for_natural_language_without_an_innately_evil_intellect:
  fixes habit temperament :: "'kind"
    and settled sensitive calledNatural intellectualFault :: "'kind \<Rightarrow> bool"
  assumes "settled habit \<and> \<not> intellectualFault habit"
    "sensitive temperament \<and> \<not> intellectualFault temperament"
    "\<forall> k. settled k \<or> sensitive k \<longrightarrow> calledNatural k"
  shows "(calledNatural habit \<and> calledNatural temperament) \<and> \<not> (\<forall> k. calledNatural k \<longrightarrow> intellectualFault k)"
  using assms by blast

lemma a_guard_dogs_welcome_to_its_owner_and_resistance_to_a_stranger_can_both_realize_the_same_protective_capacity:
  fixes owner stranger :: "'person"
    and welcomes repels :: "'person \<Rightarrow> bool"
  assumes "welcomes owner \<and> \<not> repels owner"
    "repels stranger"
    "\<forall> p. repels p \<longrightarrow> \<not> welcomes p"
  shows "(welcomes owner \<and> \<not> welcomes stranger) \<and> owner \<noteq> stranger \<and> \<not> (\<forall> p. welcomes p)"
  using assms by metis

end
