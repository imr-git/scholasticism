theory Perseverance_And_Duration
  imports Patience_And_Sorrow
begin

lemma duration_can_add_a_difficulty_beyond_the_kind_of_act:
  fixes kind :: "'a \<Rightarrow> 'k"
    and prolonged :: "'a \<Rightarrow> bool"
    and brief extended :: "'a"
  assumes "kind brief = kind extended"
    "\<not> prolonged brief"
    "prolonged extended"
  shows "\<not> (\<forall> x y. kind x = kind y \<longrightarrow> (prolonged x \<longleftrightarrow> prolonged y))"
  using assms by blast

lemma perseverance_is_allied_to_fortitude_by_steadiness_under_difficulty:
  fixes maintainsFirmnessInDifficulty handlesDuration secondaryToCourage :: "'v \<Rightarrow> bool"
    and perseverance :: "'v"
  assumes "maintainsFirmnessInDifficulty perseverance"
    "handlesDuration perseverance"
    "\<forall> v. maintainsFirmnessInDifficulty v \<longrightarrow> handlesDuration v \<longrightarrow> secondaryToCourage v"
  shows "secondaryToCourage perseverance"
  using assms by blast

lemma constancy_and_perseverance_can_differ_in_the_source_of_the_hindrance:
  fixes difficultByDuration externallyOpposed :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "difficultByDuration work"
    "\<not> externallyOpposed work"
  shows "\<not> (\<forall> a. difficultByDuration a \<longrightarrow> externallyOpposed a)"
  using assms by blast

lemma choosing_to_continue_does_not_secure_the_whole_future_execution:
  fixes choosesToContinue securedByChoiceAlone canStillTurn :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "choosesToContinue person"
    "canStillTurn person"
    "\<forall> p. securedByChoiceAlone p \<longrightarrow> \<not> canStillTurn p"
  shows "\<exists> p. choosesToContinue p \<and> \<not> securedByChoiceAlone p"
  using assms by blast

end
