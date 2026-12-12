theory Virginity_And_Purpose
  imports Chastity_And_Signification
begin

lemma physical_condition_alone_does_not_determine_a_moral_purpose:
  fixes bodilyCondition enduringPurpose :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "bodilyCondition person"
    "\<not> enduringPurpose person"
  shows "\<not> (\<forall> p. bodilyCondition p \<longrightarrow> enduringPurpose p)"
  using assms by blast

lemma setting_aside_a_lesser_good_can_be_ordered_to_the_good_of_contemplation:
  fixes forDivineContemplation orderedToHigherGood praiseworthy :: "'a \<Rightarrow> bool"
    and dedication :: "'a"
  assumes "forDivineContemplation dedication"
    "\<forall> a. forDivineContemplation a \<longrightarrow> orderedToHigherGood a"
    "\<forall> a. orderedToHigherGood a \<longrightarrow> praiseworthy a"
  shows "praiseworthy dedication"
  using assms by blast

lemma a_special_purpose_can_distinguish_a_dedication_within_chastity:
  fixes chaste hasPerpetualPurpose specialDedication :: "'a \<Rightarrow> bool"
    and maritalAct :: "'a"
  assumes "chaste maritalAct"
    "\<not> hasPerpetualPurpose maritalAct"
    "\<forall> a. specialDedication a \<longrightarrow> hasPerpetualPurpose a"
  shows "\<exists> a. chaste a \<and> \<not> specialDedication a"
  using assms by blast

lemma the_comparison_of_states_depends_on_the_assigned_order_of_ends:
  fixes characteristicEnd :: "'s \<Rightarrow> 'e"
    and preferredEnd :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and higherOnThisGround :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and consecrated married :: "'s"
  assumes "preferredEnd (characteristicEnd consecrated) (characteristicEnd married)"
    "\<forall> s t. preferredEnd (characteristicEnd s) (characteristicEnd t) \<longrightarrow> higherOnThisGround s t"
  shows "higherOnThisGround consecrated married"
  using assms by blast

lemma preeminence_in_a_genus_does_not_entail_preeminence_among_all_virtues:
  fixes firstInClass firstAbsolutely :: "'v \<Rightarrow> bool"
    and virginity :: "'v"
  assumes "firstInClass virginity"
    "\<not> firstAbsolutely virginity"
  shows "\<not> (\<forall> v. firstInClass v \<longrightarrow> firstAbsolutely v)"
  using assms by blast

end
