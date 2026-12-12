theory Failures_Of_Temperance
  imports Temperance_And_Measure
begin

lemma a_reasoned_abstention_can_differ_from_refusal_of_what_life_requires:
  fixes abstains meetsNeed culpablyInsensible :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "abstains act"
    "meetsNeed act"
    "\<forall> a. culpablyInsensible a \<longrightarrow> \<not> meetsNeed a"
  shows "\<exists> a. abstains a \<and> \<not> culpablyInsensible a"
  using assms by blast

lemma unchecked_desire_can_grow_by_being_indulged:
  fixes indulgedWithoutMeasure strongerAppetite needsGuidance :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "indulgedWithoutMeasure desire"
    "\<forall> a. indulgedWithoutMeasure a \<longrightarrow> strongerAppetite a"
    "\<forall> a. strongerAppetite a \<longrightarrow> needsGuidance a"
  shows "needsGuidance desire"
  using assms by blast

lemma more_frequent_opportunity_for_practice_enters_the_comparison_with_fear:
  fixes ordinarySafeOccasionsForPractice rarerDangerousOccasions :: "'a \<Rightarrow> bool"
    and temptation mortalDanger :: "'a"
  assumes "ordinarySafeOccasionsForPractice temptation"
    "rarerDangerousOccasions mortalDanger"
    "\<forall> a. rarerDangerousOccasions a \<longrightarrow> \<not> ordinarySafeOccasionsForPractice a"
  shows "temptation \<noteq> mortalDanger"
  using assms by metis

lemma the_loss_of_rational_measure_explains_a_ground_of_reproach:
  fixes obscuresRationalMeasure lacksMoralBeauty reproachable :: "'a \<Rightarrow> bool"
    and excess :: "'a"
  assumes "obscuresRationalMeasure excess"
    "\<forall> a. obscuresRationalMeasure a \<longrightarrow> lacksMoralBeauty a"
    "\<forall> a. lacksMoralBeauty a \<longrightarrow> reproachable a"
  shows "reproachable excess"
  using assms by blast

end
