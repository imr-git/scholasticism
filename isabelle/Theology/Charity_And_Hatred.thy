theory Charity_And_Hatred
  imports Charity_And_Correction
begin

lemma hatred_under_a_perceived_effect_differs_from_hatred_of_goodness_as_good:
  fixes appearsHarmful hatedAsObstacle apprehendedAsPureGood :: "'d \<Rightarrow> bool"
    and effect :: "'d"
  assumes "appearsHarmful effect"
    "hatedAsObstacle effect"
    "\<forall> d. apprehendedAsPureGood d \<longrightarrow> \<not> appearsHarmful d"
  shows "hatedAsObstacle effect \<and> \<not> apprehendedAsPureGood effect"
  using assms by blast

lemma direct_rejection_and_aversion_by_consequence_are_distinct:
  fixes directlyRejects aversionFollows :: "'a \<Rightarrow> bool"
    and hatred pleasure :: "'a"
  assumes "directlyRejects hatred"
    "aversionFollows pleasure"
    "\<not> directlyRejects pleasure"
  shows "hatred \<noteq> pleasure \<and> aversionFollows pleasure"
  using assms by metis

lemma opposing_a_neighbors_fault_can_be_consistent_with_loving_the_person:
  fixes capable willsBeatitude :: "'p \<Rightarrow> bool"
    and impedes opposes :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
    and fault :: "'f"
  assumes "capable person"
    "impedes fault person"
    "\<forall> p. capable p \<longrightarrow> willsBeatitude p"
    "\<forall> f p. impedes f p \<longrightarrow> willsBeatitude p \<longrightarrow> opposes f p"
  shows "willsBeatitude person \<and> opposes fault person"
  using assms by (rule a_persons_capacity_for_beatitude_and_the_fault_have_distinct_objects)

lemma the_disorder_of_a_will_and_the_harm_suffered_follow_different_comparisons:
  fixes worseInWill greaterHarm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and hatred injury :: "'a"
  assumes "worseInWill hatred injury"
    "greaterHarm injury hatred"
    "\<forall> a b. greaterHarm a b \<longrightarrow> \<not> greaterHarm b a"
  shows "\<not> (\<forall> a b. worseInWill a b \<longrightarrow> greaterHarm a b)"
  using assms by blast

lemma what_is_lost_last_need_not_initiate_the_loss_of_virtue:
  fixes earlierInConstruction laterInCorruption :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and naturalLove lesserAttachment :: "'v"
  assumes "earlierInConstruction naturalLove lesserAttachment"
    "\<forall> x y. earlierInConstruction x y \<longrightarrow> laterInCorruption x y"
    "\<forall> x y. laterInCorruption x y \<longrightarrow> \<not> laterInCorruption y x"
  shows "\<not> laterInCorruption lesserAttachment naturalLove"
  using assms by blast

lemma envy_can_turn_anothers_good_into_an_object_of_hatred:
  fixes envied appearsEvil objectOfAversion :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "envied good"
    "\<forall> g. envied g \<longrightarrow> appearsEvil g"
    "\<forall> g. appearsEvil g \<longrightarrow> objectOfAversion g"
  shows "objectOfAversion good"
  using assms by blast

end
