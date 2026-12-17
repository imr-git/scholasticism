theory The_Temperate_Person_The_Insensible_And_The_Hero
  imports Moral_Habit_Distinctions Moral_Virtue_Origins The_Eclipse_The_Falling_Stone_And_The_Payment_Of_A_Debt
begin

lemma being_about_both_contraries_differs_from_being_contrary_dispositions:
  fixes examines :: "medical_condition \<Rightarrow> bool" and kind :: "'h \<Rightarrow> 's" and fits :: "'s \<Rightarrow> bool"
  assumes "examines start" "\<forall>c. examines c \<longrightarrow> examines (opposite_condition c)"
    "fits (kind virtue)" "\<not> fits (kind vice)"
  shows "(examines HealthyCondition \<and> examines DiseasedCondition) \<and> kind virtue \<noteq> kind vice"
proof -
  have range: "examines HealthyCondition \<and> examines DiseasedCondition"
    using a_medical_inquiry_closed_under_the_opposed_condition_covers_both[OF assms(1,2)] by blast
  have species: "kind virtue \<noteq> kind vice" by (rule virtue_and_vice_diverge_in_species[where
    species=kind and rationallyFitting=fits and virtue=virtue and vice=vice, OF assms(3,4)])
  show ?thesis using range species by blast
qed

lemma a_transcendental_good_common_to_all_habits_cannot_replace_goodness_of_operation:
  fixes existsAsHabit goodAsBeing fits :: "'h \<Rightarrow> bool"
  assumes "existsAsHabit virtue \<and> existsAsHabit vice" "\<forall>h. existsAsHabit h = goodAsBeing h"
    "fits virtue \<and> \<not> fits vice"
  shows "goodAsBeing virtue \<and> goodAsBeing vice \<and> \<not> (\<forall>h. goodAsBeing h = fits h)"
  using assms by blast

lemma an_excess_and_a_defect_can_be_two_different_failures_about_one_appetite:
  fixes measure :: nat assumes "0 < measure"
  shows "\<exists>(deficient::nat) (excessive::nat). deficient < measure \<and> measure < excessive \<and>
    deficient \<noteq> measure \<and> excessive \<noteq> measure \<and> deficient \<noteq> excessive"
  apply (rule exI[where x="measure-1"])
  apply (rule exI[where x="Suc measure"])
  using assms by arith

datatype disposition_of_appetite = Unformed | Moderated | Indulgent | Insensible
fun ill_disposed :: "disposition_of_appetite \<Rightarrow> bool" where
  "ill_disposed Indulgent = True" | "ill_disposed Insensible = True" | "ill_disposed _ = False"

lemma a_subject_lacking_temperance_need_not_already_have_either_contrary_vice:
  shows "(\<exists>s. s \<noteq> Moderated \<and> \<not> ill_disposed s) \<and> (\<exists>a b. ill_disposed a \<and> ill_disposed b \<and> a \<noteq> b)"
proof -
  have none: "Unformed \<noteq> Moderated \<and> \<not> ill_disposed Unformed" by simp
  have two: "ill_disposed Indulgent \<and> ill_disposed Insensible \<and> Indulgent \<noteq> Insensible" by simp
  show ?thesis using none two by blast
qed

lemma two_good_habits_can_concern_the_same_matter_under_different_rules:
  fixes ruleOf :: "'h \<Rightarrow> 'r" and kind :: "'h \<Rightarrow> 's" and matter :: "'h \<Rightarrow> 'm" and suitable :: "'r \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "matter human = matter higher" "suitable (ruleOf human) human \<and> suitable (ruleOf higher) higher"
    "ruleOf human \<noteq> ruleOf higher" "\<forall>x y. kind x = kind y \<longrightarrow> ruleOf x = ruleOf y"
  shows "matter human = matter higher \<and> suitable (ruleOf human) human \<and> suitable (ruleOf higher) higher \<and> kind human \<noteq> kind higher"
proof -
  have kinds: "kind human \<noteq> kind higher"
    by (rule different_rules_specify_two_temperances[where ruleOf=ruleOf and kind=kind and
      acquired=human and infused=higher, OF assms(3,4)])
  show ?thesis using kinds assms(1,2) by blast
qed

lemma a_change_in_one_persons_disposition_does_not_join_good_and_bad_in_one_respect:
  shows "\<exists>conditionAt::bool \<Rightarrow> disposition_of_appetite. conditionAt False = Indulgent \<and> conditionAt True = Moderated \<and>
     \<not> (\<exists>t. conditionAt t = Indulgent \<and> conditionAt t = Moderated)"
  apply (rule exI[where x="\<lambda>t. if t then Moderated else Indulgent"])
  by auto

end
