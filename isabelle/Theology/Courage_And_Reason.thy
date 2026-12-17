theory Courage_And_Reason
  imports Decalogue_And_Justice
begin

lemma firmness_can_preserve_the_good_of_reason_against_an_obstacle:
  fixes resistsDisplacingFear preservesReasonedGood beneficialToAgent :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "resistsDisplacingFear act"
    "\<forall> a. resistsDisplacingFear a \<longrightarrow> preservesReasonedGood a"
    "\<forall> a. preservesReasonedGood a \<longrightarrow> beneficialToAgent a"
  shows "beneficialToAgent act"
  using assms by blast

lemma general_firmness_extends_beyond_fortitude_in_its_specific_matter:
  fixes firm graveDanger strictlyCourageous :: "'a \<Rightarrow> bool"
    and honestReturn :: "'a"
  assumes "firm honestReturn"
    "\<not> graveDanger honestReturn"
    "\<forall> a. strictlyCourageous a \<longrightarrow> graveDanger a"
  shows "\<exists> a. firm a \<and> \<not> strictlyCourageous a"
  using assms by blast

lemma fortitude_moderates_both_recoil_and_excessive_daring:
  fixes courageous restrainsFear moderatesDaring :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "courageous act"
    "\<forall> a. courageous a \<longrightarrow> restrainsFear a"
    "\<forall> a. courageous a \<longrightarrow> moderatesDaring a"
  shows "restrainsFear act \<and> moderatesDaring act"
  using assms by blast

lemma the_threat_of_death_falls_under_fortitudes_defense_of_rational_good:
  fixes destroysBodilyLife gravestBodilyLoss properTestOfCourage :: "'e \<Rightarrow> bool"
    and death :: "'e"
  assumes "destroysBodilyLife death"
    "\<forall> e. destroysBodilyLife e \<longrightarrow> gravestBodilyLoss e"
    "\<forall> e. gravestBodilyLoss e \<longrightarrow> properTestOfCourage e"
  shows "properTestOfCourage death"
  using assms by blast

lemma care_for_an_ill_friend_can_exemplify_courage_outside_war:
  fixes servesFriend facesMortalDanger forVirtuousEnd exemplifiesCourage :: "'a \<Rightarrow> bool"
    and care :: "'a"
  assumes "servesFriend care"
    "facesMortalDanger care"
    "\<forall> a. servesFriend a \<longrightarrow> forVirtuousEnd a"
    "\<forall> a. forVirtuousEnd a \<longrightarrow> facesMortalDanger a \<longrightarrow> exemplifiesCourage a"
  shows "exemplifiesCourage care"
  using assms by blast

lemma the_pressure_of_danger_explains_the_priority_of_endurance:
  fixes checksFear increasedByDanger harderPrincipalAct :: "'a \<Rightarrow> bool"
    and endurance :: "'a"
  assumes "checksFear endurance"
    "increasedByDanger endurance"
    "\<forall> a. checksFear a \<longrightarrow> increasedByDanger a \<longrightarrow> harderPrincipalAct a"
  shows "harderPrincipalAct endurance"
  using assms by blast

lemma a_proximate_virtuous_end_is_compatible_with_a_further_end_in_beatitude:
  fixes proximateEnd finalEnd :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and deed :: "'a"
    and fitness beatitude :: "'e"
  assumes "proximateEnd deed fitness"
    "finalEnd deed beatitude"
    "fitness \<noteq> beatitude"
  shows "\<exists> a x y. proximateEnd a x \<and> finalEnd a y \<and> x \<noteq> y"
  using assms by blast

lemma bodily_pain_can_coexist_with_adherence_to_a_virtuous_good:
  fixes suffersBodilyPain choosesReasonedGood :: "'a \<Rightarrow> bool"
    and endurance :: "'a"
  assumes "suffersBodilyPain endurance"
    "choosesReasonedGood endurance"
  shows "\<not> (\<forall> a. suffersBodilyPain a \<longrightarrow> \<not> choosesReasonedGood a)"
  using assms by blast

lemma prior_preparation_can_produce_firm_behavior_without_an_established_habit:
  fixes prepared behavesFirmly stableCourage :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "prepared person"
    "\<forall> p. prepared p \<longrightarrow> behavesFirmly p"
    "\<not> stableCourage person"
  shows "\<not> (\<forall> p. behavesFirmly p \<longrightarrow> stableCourage p)"
  using assms by blast

lemma reasoned_moderation_and_the_presence_of_anger_are_compatible:
  fixes angerPresent measuredByReason angerAsDisorder :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "angerPresent response"
    "measuredByReason response"
    "\<forall> a. angerAsDisorder a \<longrightarrow> \<not> measuredByReason a"
  shows "\<exists> a. angerPresent a \<and> \<not> angerAsDisorder a"
  using assms by blast

lemma fortitude_is_cardinal_through_a_characteristic_perfection_of_firmness:
  fixes preservesFirmnessInGravestCase exemplifiesGeneralCondition cardinal :: "'v \<Rightarrow> bool"
    and fortitude :: "'v"
  assumes "preservesFirmnessInGravestCase fortitude"
    "\<forall> v. preservesFirmnessInGravestCase v \<longrightarrow> exemplifiesGeneralCondition v"
    "\<forall> v. exemplifiesGeneralCondition v \<longrightarrow> cardinal v"
  shows "cardinal fortitude"
  using assms by blast

lemma producing_the_good_of_order_and_preserving_it_have_different_priority:
  fixes producesRightOrder protectsRightOrder :: "'v \<Rightarrow> bool"
    and priorInOrder :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice fortitude :: "'v"
  assumes "producesRightOrder justice"
    "protectsRightOrder fortitude"
    "\<forall> v w. producesRightOrder v \<longrightarrow> protectsRightOrder w \<longrightarrow> priorInOrder v w"
  shows "priorInOrder justice fortitude"
  using assms by blast

end
