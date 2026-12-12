theory Signs_Of_Dishonor_And_The_Aims_Of_Rebuke_Disputed
  imports Professional_Skill_Fidelity_And_Reasonable_Fees_Disputed Justice_And_Insult
begin

lemma the_first_objection_excludes_verbal_injustice_only_by_restricting_injury_to_body_or_possessions:
  fixes bodilyHarm propertyHarm injurious :: "'a \<Rightarrow> bool"
    and remark :: "'a"
  assumes "\<not> bodilyHarm remark"
    "\<not> propertyHarm remark"
    "\<forall> a. injurious a \<longrightarrow> bodilyHarm a \<or> propertyHarm a"
  shows "\<not> injurious remark"
  using assms by blast

lemma a_deed_that_inflicts_greater_dishonor_does_not_rule_out_a_lesser_dishonor_by_words:
  fixes verbal bodily :: "nat"
  assumes "0 < verbal"
    "verbal < bodily"
  shows "0 < verbal \<and> 0 < bodily"
  using assms by arith

lemma distinct_names_for_reproach_do_not_by_themselves_divide_their_underlying_medium:
  fixes medium :: "'k \<Rightarrow> 'm"
    and one other :: "'k"
    and speech :: "'m"
  assumes "one \<noteq> other"
    "medium one = speech"
    "medium other = speech"
  shows "one \<noteq> other \<and> medium one = medium other"
  using assms by metis

lemma jeremiahs_hearing_of_insults_supplies_an_instance_of_a_verbal_injury:
  fixes heardInsult verbalSign :: "'a \<Rightarrow> bool"
    and occasion :: "'a"
  assumes "heardInsult occasion"
    "\<forall> a. heardInsult a \<longrightarrow> verbalSign a"
  shows "\<exists> a. heardInsult a \<and> verbalSign a"
  using assms by blast

lemma the_harm_of_speech_as_a_sign_can_affect_honor_without_a_bodily_or_proprietary_loss:
  fixes conveysContempt withholdsReverence materialLoss :: "'a \<Rightarrow> bool"
    and remark :: "'a"
  assumes "conveysContempt remark"
    "\<forall> a. conveysContempt a \<longrightarrow> withholdsReverence a"
    "\<not> materialLoss remark"
  shows "withholdsReverence remark \<and> \<not> materialLoss remark"
  using assms by blast

lemma a_wordless_deed_can_enter_the_extended_sense_of_insult_through_what_it_signifies:
  fixes gesture spoken signifiesContempt :: "'a \<Rightarrow> bool"
    and sign :: "'a"
  assumes "gesture sign"
    "\<not> spoken sign"
    "signifiesContempt sign"
  shows "\<exists> a. gesture a \<and> signifiesContempt a \<and> \<not> spoken a"
  using assms by (rule a_gesture_can_have_the_dishonoring_significance_of_words)

datatype remark_ground = Alleged_Fault | Affliction | Former_Need
definition named_by_convicium :: "remark_ground \<Rightarrow> bool" where
  "named_by_convicium g = (g = Alleged_Fault \<or> g = Affliction)"
lemma the_three_deficiencies_in_the_reply_do_not_all_impute_a_moral_fault:
  "\<exists>g. named_by_convicium g \<and> g \<noteq> Alleged_Fault \<and> g \<noteq> Former_Need"
  by (rule exI[of _ Affliction], simp add: named_by_convicium_def)

lemma aristotles_eutrapelia_provides_a_case_against_identifying_every_jest_with_mortal_insult:
  fixes playful virtuous mortal :: "'a \<Rightarrow> bool"
    and jest :: "'a"
  assumes "playful jest"
    "virtuous jest"
    "\<forall> a. virtuous a \<longrightarrow> \<not> mortal a"
  shows "\<not> (\<forall> a. playful a \<longrightarrow> mortal a)"
  using assms by blast

lemma pauls_rebuke_in_galatians_and_christs_in_luke_challenge_a_classification_by_the_word_alone:
  fixes usesSevereExpression mortal :: "'a \<Rightarrow> bool"
    and rebuke :: "'a"
  assumes "usesSevereExpression rebuke"
    "\<not> mortal rebuke"
  shows "\<not> (\<forall> a. usesSevereExpression a \<longrightarrow> mortal a)"
  using assms by blast

lemma a_sudden_expression_in_a_grave_matter_can_lack_the_deliberation_required_for_full_imputation:
  fixes graveKind deliberate fullyMortal :: "'a \<Rightarrow> bool"
    and expression :: "'a"
  assumes "graveKind expression"
    "\<not> deliberate expression"
    "\<forall> a. fullyMortal a \<longrightarrow> deliberate a"
  shows "graveKind expression \<and> \<not> fullyMortal expression"
  using assms by (rule lack_of_deliberation_prevents_full_mortal_imputation)

lemma the_warning_in_matthew_five_supports_gravity_under_the_contrarys_theological_premise:
  fixes underWarning mortal :: "'a \<Rightarrow> bool"
    and insult :: "'a"
  assumes "underWarning insult"
    "\<forall> a. underWarning a \<longrightarrow> mortal a"
  shows "mortal insult"
  using assms by blast

lemma amusing_the_observers_does_not_excuse_a_jest_that_gravely_disregards_the_person_addressed:
  fixes intendedAsJoke gravelyCareless whollyExcused :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "intendedAsJoke speech"
    "gravelyCareless speech"
    "\<forall> a. whollyExcused a \<longrightarrow> \<not> gravelyCareless a"
  shows "intendedAsJoke speech \<and> \<not> whollyExcused speech"
  using assms by (rule a_joking_purpose_can_coexist_with_culpable_disregard_of_serious_harm)

lemma augustines_restriction_of_severe_rebuke_to_rare_necessity_qualifies_the_scriptural_examples:
  fixes corrective necessary justifiedSevereRebuke :: "'a \<Rightarrow> bool"
    and unnecessaryRebuke :: "'a"
  assumes "corrective unnecessaryRebuke"
    "\<not> necessary unnecessaryRebuke"
    "\<forall> a. justifiedSevereRebuke a \<longrightarrow> necessary a"
  shows "corrective unnecessaryRebuke \<and> \<not> justifiedSevereRebuke unnecessaryRebuke"
  using assms by blast

lemma a_slight_word_without_a_settled_intention_and_a_deliberate_dishonoring_have_different_conditions:
  fixes slightFault settledDishonor deliberateInsult :: "'a \<Rightarrow> bool"
    and remark :: "'a"
  assumes "slightFault remark"
    "\<not> settledDishonor remark"
    "\<forall> a. deliberateInsult a \<longrightarrow> settledDishonor a"
  shows "slightFault remark \<and> \<not> deliberateInsult remark"
  using assms by blast

end
