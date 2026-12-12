theory The_Two_Rules_And_The_Virtue_Of_An_Acquired_Habit
  imports Moral_Virtue_Origins Lombard_Object_Motive_And_Voluntariness_Arguments
begin

lemma inclusion_of_the_human_rule_in_divine_law_does_not_make_all_virtues_acquirable_by_practice:
  fixes acquired human divine :: "'h \<Rightarrow> bool"
  assumes ordinary: "acquired civic" and under_human: "\<forall>h. acquired h \<longrightarrow> human h"
    and included: "\<forall>h. human h \<longrightarrow> divine h" and higher: "divine infused \<and> \<not> human infused"
  shows "(acquired civic \<and> divine civic) \<and> (divine infused \<and> \<not> acquired infused) \<and> \<not> (\<forall>h. divine h \<longrightarrow> human h)"
proof -
  have beyond: "divine infused \<and> \<not> acquired infused"
    by (rule practice_cannot_exceed_the_measure_of_its_principle[where acquired=acquired and humanMeasure=human and divineMeasure=divine and h=infused, OF conjunct1[OF higher] conjunct2[OF higher] under_human])
  show ?thesis using beyond ordinary included under_human higher by blast
qed

lemma useful_relief_without_the_required_intention_tests_the_extension_of_the_gloss_to_ordinary_good:
  fixes meetsNeed useful directed merits :: "'a \<Rightarrow> bool"
  assumes neighbor: "meetsNeed gift" and service: "\<forall>a. meetsNeed a \<longrightarrow> useful a" and lack: "\<not> directed gift"
    and merit_rule: "\<forall>a. merits a \<longrightarrow> directed a"
  shows "(useful gift \<and> \<not> merits gift) \<and> \<not> (\<forall>a. useful a \<longrightarrow> merits a)"
proof -
  have res: "useful gift \<and> \<not> (\<forall>a. useful a \<longrightarrow> merits a)"
    by (rule a_useful_work_without_the_required_intention_is_not_thereby_meritorious[where relief=gift and meetsNeed=meetsNeed and useful=useful and faithDirected=directed and meritsLife=merits, OF neighbor service lack merit_rule])
  show ?thesis using res lack merit_rule by blast
qed

lemma one_contrary_act_can_leave_an_acquired_habit_in_place_while_excluding_perfected_infused_virtue:
  fixes acquired singleFault infused :: "'p \<Rightarrow> bool"
  assumes "acquired p" "singleFault p" "\<forall>x. infused x \<longrightarrow> \<not> singleFault x"
  shows "(singleFault p \<and> acquired p \<and> \<not> infused p) \<and> \<not> (\<forall>x. singleFault x \<longrightarrow> \<not> acquired x)"
  using assms by blast

lemma generally_avoiding_the_wrong_is_distinct_from_avoiding_it_on_every_occasion:
  defines "avoids \<equiv> (\<lambda>n::nat. n \<noteq> 1)"
  shows "(avoids 0 \<and> avoids 2 \<and> (\<forall>n. 1 < n \<longrightarrow> avoids n)) \<and> \<not> (\<forall>n. avoids n)"
  by (auto simp: avoids_def)

lemma a_higher_principle_can_supply_the_causal_power_of_an_act_preceding_virtue:
  fixes firstPrinciple immatureAct completed :: nat
  assumes "completed \<le> firstPrinciple" "immatureAct < completed"
  shows "(immatureAct < completed \<and> completed \<le> firstPrinciple) \<and> \<not> firstPrinciple \<le> immatureAct"
  using assms by arith

lemma the_comparison_of_good_and_bad_acts_requires_a_premise_about_the_power_to_form_a_habit:
  fixes evilPower goodPower threshold :: nat
  assumes "threshold \<le> evilPower" "evilPower \<le> goodPower"
  shows "threshold \<le> goodPower \<and> \<not> goodPower < threshold" using assms by arith

end
