theory The_Meal_The_Drop_And_The_Negligent_Act
  imports Moral_Habit_Growth The_Swallow_One_Demonstration_And_The_Return_To_An_Image
begin

lemma three_acts_of_one_kind_can_stand_differently_to_the_same_habit:
  fixes k :: "'k" and n :: nat
  shows "\<exists>(low::'k \<times> nat) (equal::'k \<times> nat) (high::'k \<times> nat).
    fst low = k \<and> fst equal = k \<and> fst high = k \<and> snd low < n+1 \<and> snd equal = n+1 \<and> n+1 < snd high"
  apply (rule exI[where x="(k,n)"])
  apply (rule exI[where x="(k,n+1)"])
  apply (rule exI[where x="(k,n+2)"])
  by simp

lemma the_first_meal_can_prepare_a_growth_which_the_last_completes:
  fixes needed :: nat assumes "1 < needed"
  shows "((0::nat) < 1 \<and> \<not> needed \<le> 1) \<and> (\<exists>before. before < needed \<and> needed \<le> before+1)"
proof -
  have prev: "\<not> needed \<le> 1 \<and> needed - 1 < needed \<and> needed \<le> needed - 1 + 1"
    by (rule the_last_of_several_equal_steps_can_complete_a_change_the_first_would_leave_unfinished[OF assms])
  show ?thesis using prev by auto
qed

lemma an_act_equal_to_the_habit_can_prepare_or_complete_depending_on_the_patient:
  fixes habit act :: nat assumes "act = habit"
  shows "\<exists>(first::nat) (last::nat). act = habit \<and> first+1 < 2 \<and> last < 2 \<and> 2 \<le> last+1"
  apply (rule exI[where x=0])
  apply (rule exI[where x=1])
  using assms by simp

lemma the_negligent_act_refutes_growth_from_specific_likeness_alone:
  fixes n :: nat shows "\<not> (\<forall>intensity::nat. True \<longrightarrow> n+1 \<le> intensity)"
proof -
  have kind: "(\<lambda>_::nat. True) n" by simp
  have short: "(\<lambda>x. x < n+1) n" by simp
  have incompatible: "\<forall>x. (\<lambda>t. t < n+1) x \<longrightarrow> \<not> (\<lambda>t. n+1 \<le> t) x" by simp
  show ?thesis by (rule exercise_can_fall_short_of_the_habit[where sameKind="\<lambda>_::nat. True"
    and deficient="\<lambda>x. x < n+1" and preparesGrowth="\<lambda>x. n+1 \<le> x" and a=n, OF kind short incompatible])
qed

lemma a_disposition_toward_loss_does_not_measure_an_immediate_loss:
  fixes n :: nat shows "\<exists>(act::nat) (current::nat) (subsequent::nat). act < current \<and> subsequent = current \<and> \<not> current \<le> act"
  apply (rule exI[where x=n])
  apply (rule exI[where x="Suc n"])
  apply (rule exI[where x="Suc n"])
  by simp

datatype habit_conduct = Inactive | Contrary | Exercise nat

lemma choosing_a_deficient_exercise_differs_from_nonuse_and_contrary_action:
  fixes n :: nat
  shows "\<exists>act. act = Exercise n \<and> act \<noteq> Inactive \<and> act \<noteq> Contrary \<and> n < n+1"
  by auto

lemma every_adequate_act_either_advances_the_disposition_or_completes_the_change:
  fixes effort habit reserve needed :: nat
  defines "completes \<equiv> habit \<le> effort \<and> needed \<le> reserve+1"
    and "prepares \<equiv> habit \<le> effort \<and> reserve+1 < needed"
  shows "(habit \<le> effort \<longrightarrow> completes \<or> prepares) \<and>
    (effort < habit \<longrightarrow> \<not> completes \<and> \<not> prepares)"
  unfolding completes_def prepares_def by arith

end
