theory The_Physicians_Apprentice_And_The_Inheritance_Of_The_Children
  imports Moral_Gifts
begin

lemma a_commanded_work_can_be_performed_under_a_higher_direction:
  fixes work :: "'w"
  shows "\<exists>(obligatory :: 'w \<Rightarrow> bool). \<exists>(directed :: 'w \<Rightarrow> bool \<Rightarrow> bool).
    obligatory work \<and> directed work True \<and> \<not> (\<forall>w. directed w True \<longrightarrow> \<not> obligatory w)"
  by (rule exI[where x="\<lambda>w. w = work"], rule exI[where x="\<lambda>w _. w = work"], auto)

lemma covering_every_object_does_not_entail_every_required_mode_of_action:
  shows "\<exists>(disposed :: bool \<Rightarrow> bool). \<exists>(canAct :: bool \<Rightarrow> bool \<Rightarrow> bool).
    (\<forall>ob. disposed ob) \<and> canAct True True \<and> \<not> canAct True False"
  by (rule exI[where x="\<lambda>_. True"], rule exI[where x="\<lambda>ob guided. ob = False \<or> guided = True"], simp)

lemma a_single_defect_beyond_human_knowledge_or_power_defeats_an_all_sufficient_remedy:
  fixes knows canRemove humanRemedy divineRemedy :: "'d \<Rightarrow> bool" and d :: "'d"
  assumes "\<not> knows d \<or> \<not> canRemove d" "\<And>x. humanRemedy x \<Longrightarrow> knows x \<and> canRemove x" "\<And>x. divineRemedy x"
  shows "(\<not> (\<forall>x. humanRemedy x)) \<and> (\<exists>x. divineRemedy x \<and> \<not> humanRemedy x)"
  using assms by blast

lemma necessity_at_both_ends_requires_a_further_rule_to_reach_the_middle_gifts:
  fixes necessary :: "nat \<Rightarrow> bool"
  assumes "necessary 0" "necessary 6" "\<And>i. necessary 0 \<Longrightarrow> necessary 6 \<Longrightarrow> i \<le> 6 \<Longrightarrow> necessary i"
  shows "(\<forall>i\<le>6. necessary i) \<and> (\<exists>profile :: nat \<Rightarrow> bool. profile 0 \<and> profile 6 \<and> \<not> profile 3)"
proof
  show "\<forall>i\<le>6. necessary i" using assms by blast
  show "\<exists>profile :: nat \<Rightarrow> bool. profile 0 \<and> profile 6 \<and> \<not> profile 3"
    by (rule exI[where x="\<lambda>i. i = 0 \<or> i = 6"], simp)
qed

lemma a_physicians_ability_and_an_apprentices_dependence_are_relative_to_the_art:
  fixes practises instructed :: "'p \<Rightarrow> bool" and physician pupil :: "'p"
  assumes "practises physician" "\<not> instructed pupil" "practises pupil \<Longrightarrow> instructed pupil"
  shows "(practises physician \<and> \<not> practises pupil) \<and> physician \<noteq> pupil"
  using assms by blast

lemma natural_action_without_special_prompting_can_still_depend_on_divine_operation:
  fixes acts concurs speciallyPrompted :: "'a \<Rightarrow> bool" and a :: "'a"
  assumes "acts a" "\<And>x. acts x \<Longrightarrow> concurs x" "\<not> speciallyPrompted a"
  shows "(acts a \<and> concurs a) \<and> \<not> (\<forall>x. acts x \<longrightarrow> speciallyPrompted x)"
  using assms by blast

lemma the_promise_to_children_requires_the_leading_premise_for_the_converse:
  fixes a :: "'a"
  assumes endAttained: "inherits a" and onlyLed: "\<And>x. inherits x \<Longrightarrow> led x" and gift: "\<And>x. led x \<Longrightarrow> receptive x"
  shows "(led a \<and> receptive a) \<and> (\<exists>(follows :: bool \<Rightarrow> bool) (heir :: bool \<Rightarrow> bool).
    (\<forall>x. follows x \<longrightarrow> heir x) \<and> \<not> (\<forall>x. heir x \<longrightarrow> follows x))"
proof -
  have ready: "receptive a" using divine_leading_requires_receptivity_to_the_spirit[where a=a and inherits=inherits and led=led and receptive=receptive] assms by blast
  have falseCase: "Ex Not" by (rule exI[where x=False], simp)
  have witness: "\<exists>(follows :: bool \<Rightarrow> bool) (heir :: bool \<Rightarrow> bool). (\<forall>x. follows x \<longrightarrow> heir x) \<and> \<not> (\<forall>x. heir x \<longrightarrow> follows x)"
    by (rule exI[where x="\<lambda>x. x = True"], rule exI[where x="\<lambda>_. True"], simp add: falseCase)
  from ready witness onlyLed[OF endAttained] show ?thesis by blast
qed

lemma excluding_unjust_anger_does_not_supply_a_universal_requirement_of_fear:
  shows "\<exists>(justified :: bool \<Rightarrow> bool) (fears :: bool \<Rightarrow> bool) (unjustAnger :: bool \<Rightarrow> bool).
    (\<forall>p. unjustAnger p \<longrightarrow> \<not> justified p) \<and> \<not> (\<forall>p. justified p \<longrightarrow> fears p)"
  by (rule exI[where x="\<lambda>p. p = True"], rule exI[where x="\<lambda>_. False"], rule exI[where x="\<lambda>p. p = False"], auto)

end
