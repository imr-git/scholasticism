theory The_Forgotten_Conclusion_And_The_Contrary_Judgment
  imports Moral_Habit_Loss Aquinas_ReflectiveKnowledge
begin

lemma resistance_to_a_lesser_change_does_not_make_a_habit_inseparable:
  fixes person :: "'s" and t :: nat
  shows "\<exists>(mild::'s \<times> nat) (severe::'s \<times> nat). fst mild = person \<and> fst severe = person \<and>
    snd mild < t+1 \<and> \<not> snd severe < t+1"
  apply (rule exI[where x="(person,t)"])
  apply (rule exI[where x="(person,Suc t)"])
  by simp

lemma death_and_recovery_end_the_same_disease_in_different_ways:
  defines "diseased \<equiv> (\<lambda>s::bool \<times> bool. fst s \<and> snd s)"
  shows "diseased (True, True) \<and> \<not> diseased (False, True) \<and> \<not> diseased (True, False) \<and>
    fst (False,True) \<noteq> fst (True,False)"
  unfolding diseased_def by simp

lemma the_absence_of_a_contrary_to_both_intelligible_form_and_agent_excludes_direct_loss:
  fixes lost bearerLost contraryForm contraryAgent :: "'h \<Rightarrow> bool"
  assumes alternatives: "\<forall>h. lost h \<longrightarrow> bearerLost h \<or> (contraryForm h \<or> contraryAgent h)"
    and subject: "\<not> bearerLost principle" and form: "\<not> contraryForm principle" and source: "\<not> contraryAgent principle"
  shows "\<not> lost principle"
proof -
  have noContra: "\<not> (\<lambda>h. contraryForm h \<or> contraryAgent h) principle" using form source by blast
  show ?thesis by (rule first_principles_resist_both_modes_of_loss[where loss=lost and subjectLost=bearerLost
    and contrary="\<lambda>h. contraryForm h \<or> contraryAgent h" and firstPrinciples=principle, OF alternatives subject noContra])
qed

lemma an_impeded_exercise_and_a_retained_intellectual_root_are_compatible:
  fixes intellectual bearerLost opposed lost :: "'h \<Rightarrow> bool"
  assumes "intellectual h" "\<forall>x. intellectual x \<longrightarrow> \<not> bearerLost x"
    "\<forall>x. lost x \<longrightarrow> bearerLost x \<or> opposed x" "\<not> opposed h" "thinking \<longrightarrow> images" "\<not> images"
  shows "\<not> lost h \<and> \<not> thinking"
proof -
  have root: "\<not> lost h" by (rule the_intellectual_component_of_science_survives_separation[OF assms(1-4)])
  show ?thesis using root assms(5,6) by blast
qed

lemma judging_a_good_to_be_good_and_denying_its_goodness_are_incompatible:
  fixes good :: "'t \<Rightarrow> bool" shows "\<not> (good g \<and> \<not> good g)" by simp

lemma a_figure_with_true_terms_and_a_true_major_can_still_reason_invalidly:
  shows "(\<forall>human animal. (human \<longrightarrow> animal) \<longrightarrow> human \<longrightarrow> animal) \<and>
    \<not> (\<forall>human animal. (human \<longrightarrow> animal) \<longrightarrow> animal \<longrightarrow> human)"
  by blast

datatype source_of_judgment = FromIgnorance | FromPassion | FromChoice

lemma the_three_sources_of_a_contrary_judgment_support_the_same_appetitive_conclusion:
  fixes opposes :: "source_of_judgment \<Rightarrow> bool"
  assumes "\<forall>cause. opposes cause \<longrightarrow> moved" "opposes FromIgnorance \<or> opposes FromPassion \<or> opposes FromChoice"
  shows moved using assms by blast

lemma a_difference_in_frequency_of_exercise_needs_no_difference_of_bearer:
  fixes bearer :: "'s"
  shows "\<exists>(moral::'s \<times> (bool \<Rightarrow> bool)) (study::'s \<times> (bool \<Rightarrow> bool)).
    fst moral = fst study \<and> (\<forall>t. snd moral t) \<and> snd study True \<and> \<not> snd study False"
  apply (rule exI[where x="(bearer,\<lambda>_::bool. True)"])
  apply (rule exI[where x="(bearer,\<lambda>t::bool. t)"])
  by simp

end
