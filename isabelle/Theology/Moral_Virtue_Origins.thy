theory Moral_Virtue_Origins
  imports Moral_Theological_Virtues
begin

lemma natural_aptitude_leaves_variable_action_to_formation:
  fixes naturalBeginning fixedMode complete :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "naturalBeginning h"
    "\<forall> x. naturalBeginning x \<longrightarrow> fixedMode x"
    "\<forall> x. complete x \<longrightarrow> \<not> fixedMode x"
  shows "naturalBeginning h \<and> \<not> complete h"
  using assms by blast

lemma practice_cannot_exceed_the_measure_of_its_principle:
  fixes acquired humanMeasure divineMeasure :: "'h \<Rightarrow> bool"
    and h :: "'h"
  assumes "divineMeasure h"
    "\<not> humanMeasure h"
    "\<forall> v. acquired v \<longrightarrow> humanMeasure v"
  shows "divineMeasure h \<and> \<not> acquired h"
  using assms by blast

lemma supernatural_principle_calls_for_proportionate_operative_habit:
  fixes theological :: "'p \<Rightarrow> bool"
    and corresponds :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
    and infused :: "'h \<Rightarrow> bool"
    and p :: "'p"
  assumes "theological p"
    "\<forall> x. theological x \<longrightarrow> (\<exists> h. corresponds h x)"
    "\<forall> h x. corresponds h x \<longrightarrow> theological x \<longrightarrow> infused h"
  shows "\<exists> h. corresponds h p \<and> infused h"
  using assms by blast

lemma different_rules_specify_two_temperances:
  fixes ruleOf :: "'h \<Rightarrow> 'r"
    and kind :: "'h \<Rightarrow> 's"
    and acquired infused :: "'h"
  assumes "ruleOf acquired \<noteq> ruleOf infused"
    "\<forall> x y. kind x = kind y \<longrightarrow> ruleOf x = ruleOf y"
  shows "kind acquired \<noteq> kind infused"
  using assms by (rule different_relations_to_reason_specify_habits)

end
