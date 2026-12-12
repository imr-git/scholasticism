theory Signs_Of_Honor_And_Excellence_In_A_Particular_Respect_Disputed
  imports Observance_The_Officeholder_And_The_Grounds_Of_Priority_Disputed Honor_And_Service
begin

lemma the_first_argument_identifies_the_reverence_motivating_honor_with_its_expression:
  fixes whollyInterior :: "'a \<Rightarrow> bool"
    and reverence expression :: "'a"
  assumes "whollyInterior reverence"
    "whollyInterior reverence \<longrightarrow> whollyInterior expression"
  shows "whollyInterior expression"
  using assms by blast

lemma the_objection_excludes_corporeal_honor_only_by_making_every_reward_greater_than_virtue:
  fixes calledReward fullyAdequate bodily :: "'a \<Rightarrow> bool"
    and honor :: "'a"
  assumes "calledReward honor"
    "\<forall> a. calledReward a \<longrightarrow> fullyAdequate a"
    "\<forall> a. fullyAdequate a \<longrightarrow> \<not> bodily a"
  shows "\<not> bodily honor"
  using assms by blast

lemma being_distinct_from_praise_and_glory_does_not_entail_being_interior:
  fixes exterior praise glory :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "exterior gesture"
    "\<not> praise gesture \<and> \<not> glory gesture"
  shows "\<not> (\<forall> a. exterior a \<longrightarrow> praise a \<or> glory a)"
  using assms by blast

lemma jeromes_reading_of_double_honor_in_first_timothy_supplies_a_material_instance_of_honor:
  fixes bodily isHonor :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "bodily gift"
    "isHonor gift"
  shows "\<not> (\<forall> a. isHonor a \<longrightarrow> \<not> bodily a)"
  using assms by blast

lemma reverence_can_be_the_motive_of_the_givers_honor_and_the_effect_sought_from_other_observers:
  fixes reveres :: "'p \<Rightarrow> bool"
    and makesSign :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and elicitsReverence :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and giver observer :: "'p"
    and sign :: "'a"
  assumes "reveres giver"
    "\<forall> p. reveres p \<longrightarrow> makesSign p sign"
    "elicitsReverence sign observer"
  shows "makesSign giver sign \<and> elicitsReverence sign observer"
  using assms by blast

lemma a_visible_sign_can_make_virtue_known_without_being_its_adequate_reward:
  fixes manifestsVirtue fullyRepaysVirtue :: "'a \<Rightarrow> bool"
    and bodilyHonor :: "'a"
  assumes "manifestsVirtue bodilyHonor"
    "\<not> fullyRepaysVirtue bodilyHonor"
  shows "\<not> (\<forall> a. manifestsVirtue a \<longrightarrow> fullyRepaysVirtue a)"
  using assms by blast

lemma wordless_honor_distinguishes_the_range_of_external_signs_from_the_range_of_verbal_praise:
  fixes honor verbal praise :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "honor gesture"
    "\<not> verbal gesture"
    "\<forall> a. praise a \<longrightarrow> verbal a"
  shows "honor gesture \<and> \<not> praise gesture"
  using assms by blast

lemma the_angels_refusal_in_revelation_would_exclude_every_honor_only_if_all_honor_were_of_the_refused_kind:
  fixes acceptedHonor refusedKind :: "'h \<Rightarrow> bool"
  assumes "\<forall> h. refusedKind h \<longrightarrow> \<not> acceptedHonor h"
    "\<forall> h. refusedKind h"
  shows "\<forall> h. \<not> acceptedHonor h"
  using assms by blast

lemma an_officeholder_can_lack_personal_virtue_without_losing_the_office_that_is_the_relevant_object_of_honor:
  fixes personallyVirtuous meritsHonor :: "'p \<Rightarrow> bool"
    and holder :: "'p"
  assumes "\<not> personallyVirtuous holder"
    "\<forall> p. meritsHonor p \<longrightarrow> personallyVirtuous p"
  shows "\<not> meritsHonor holder"
  using assms by blast

lemma reciprocal_honor_cannot_require_each_person_to_be_absolutely_superior_to_the_other:
  fixes honors greater :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "honors first second \<and> honors second first"
    "\<forall> x y. greater x y \<longrightarrow> \<not> greater y x"
  shows "\<not> (\<forall> x y. honors x y \<longrightarrow> greater y x)"
  using assms by blast

lemma royal_honor_given_to_mordecai_or_tobit_shows_that_the_recipient_need_not_outrank_the_king:
  fixes receivesRoyalHonor outranksKing :: "'p \<Rightarrow> bool"
    and mordecai :: "'p"
  assumes "receivesRoyalHonor mordecai"
    "\<not> outranksKing mordecai"
  shows "\<not> (\<forall> p. receivesRoyalHonor p \<longrightarrow> outranksKing p)"
  using assms by blast

lemma aristotles_assignment_of_honor_to_the_best_relies_on_a_dimension_of_excellence:
  fixes bestIn :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and meritsHonor :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and respect :: "'r"
  assumes "bestIn person respect"
    "\<forall> p r. bestIn p r \<longrightarrow> meritsHonor p"
  shows "meritsHonor person"
  using assms by blast

lemma declining_divine_worship_leaves_open_other_kinds_of_honor_in_the_angels_reply:
  fixes refused :: "'h \<Rightarrow> bool"
    and divineWorship otherHonor :: "'h"
  assumes "refused divineWorship"
    "\<not> refused otherHonor"
  shows "refused divineWorship \<and> \<not> (\<forall> h. refused h)"
  using assms by blast

lemma recognition_of_a_corrupt_officeholders_station_need_not_attest_the_holders_personal_virtue:
  fixes publicStanding personallyVirtuous owedOfficeHonor :: "'p \<Rightarrow> bool"
    and official :: "'p"
  assumes "publicStanding official"
    "\<not> personallyVirtuous official"
    "\<forall> p. publicStanding p \<longrightarrow> owedOfficeHonor p"
  shows "owedOfficeHonor official \<and> \<not> personallyVirtuous official"
  using assms by blast

lemma mutual_deference_in_philippians_can_concern_different_respects_for_the_two_people:
  fixes excels :: "'p \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> bool"
    and first second :: "'p"
    and wisdom generosity :: "'r"
  assumes "excels first second wisdom"
    "excels second first generosity"
    "\<forall> p q r. excels p q r \<longrightarrow> \<not> excels q p r"
  shows "wisdom \<noteq> generosity"
  using assms by blast

lemma a_private_person_honored_by_a_king_can_excel_in_one_respect_without_superior_station:
  fixes excelsInOneRespect meritsHonor superiorOverall :: "'p \<Rightarrow> bool"
    and subject :: "'p"
  assumes "excelsInOneRespect subject"
    "\<forall> p. excelsInOneRespect p \<longrightarrow> meritsHonor p"
    "\<not> superiorOverall subject"
  shows "\<not> (\<forall> p. meritsHonor p \<longrightarrow> superiorOverall p)"
  by (rule honor_for_a_particular_excellence_need_not_imply_superiority_in_every_respect[where excelsInOneRespect=excelsInOneRespect and neighbor=subject]) (use assms in auto)+

end
