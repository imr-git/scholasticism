theory Charity_And_Schism
  imports Charity_And_Contention
begin

lemma disrupting_unity_as_an_intended_end_differs_from_incidental_disagreement:
  fixes disruptsUnity intendsSeparation specificallySchismatic :: "'a \<Rightarrow> bool"
    and incident :: "'a"
  assumes "disruptsUnity incident"
    "\<not> intendsSeparation incident"
    "\<forall> a. specificallySchismatic a \<longrightarrow> intendsSeparation a"
  shows "disruptsUnity incident \<and> \<not> specificallySchismatic incident"
  using assms by blast

lemma rank_by_kind_does_not_fix_every_comparison_of_particular_faults:
  fixes graverInKind graverInCase :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and unbelief division :: "'f"
  assumes "graverInKind unbelief division"
    "graverInCase division unbelief"
    "\<forall> x y. graverInCase x y \<longrightarrow> \<not> graverInCase y x"
  shows "\<not> (\<forall> x y. graverInKind x y \<longrightarrow> graverInCase x y)"
  using assms by blast

lemma consecration_can_persist_when_lawful_exercise_is_lost:
  fixes consecrated retainsSacramentalPower lawfulExercise :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "consecrated minister"
    "\<forall> p. consecrated p \<longrightarrow> retainsSacramentalPower p"
    "\<not> lawfulExercise minister"
  shows "\<not> (\<forall> p. retainsSacramentalPower p \<longrightarrow> lawfulExercise p)"
  using assms by blast

lemma a_correspondence_argument_about_penalties_requires_a_shared_object:
  fixes objectOfFault :: "'f \<Rightarrow> 'o"
    and objectOfConsequence :: "'s \<Rightarrow> 'o"
    and fault :: "'f"
    and separation :: "'s"
    and communion :: "'o"
  assumes "objectOfFault fault = communion"
    "objectOfConsequence separation = communion"
  shows "objectOfFault fault = objectOfConsequence separation"
  using assms by metis

end
