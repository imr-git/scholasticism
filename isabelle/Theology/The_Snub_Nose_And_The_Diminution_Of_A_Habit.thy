theory The_Snub_Nose_And_The_Diminution_Of_A_Habit
  imports Moral_Habit_Loss Adding_A_Conclusion_And_Warming_What_Is_Already_Warm
begin

lemma the_same_pressure_can_weaken_a_habit_before_it_overcomes_it:
  fixes strength :: nat assumes "1 < strength"
  shows "(strength-1 < strength \<and> \<not> strength-1 = 0) \<and> strength-strength = 0"
proof -
  have pressure: "0 < (1::nat)" by simp
  have below: "\<not> strength \<le> 1" using assms by simp
  have effect: "\<forall>p::nat. 0 < p \<longrightarrow> \<not> strength \<le> p \<longrightarrow> strength-p < strength" by arith
  have total: "\<forall>p::nat. strength-p = 0 \<longrightarrow> strength \<le> p" by simp
  have weakened: "strength-1 < strength \<and> \<not> strength-1 = 0"
    by (rule diminution_is_on_the_way_to_loss[where opposed="\<lambda>p::nat. 0 < p" and weaker="\<lambda>p. strength-p < strength"
      and lost="\<lambda>p. strength-p = 0" and overcome="\<lambda>p. strength \<le> p" and h=1, OF pressure below effect total])
  show ?thesis using weakened by simp
qed

lemma fewer_conclusions_and_less_facility_are_independent_ways_of_having_less:
  fixes small :: "'c mastery" assumes "\<not> knows small p"
  shows "(\<exists>broad::'c mastery. (\<forall>q. knows small q \<longrightarrow> knows broad q) \<and> knows broad p \<and>
       \<not> knows small p \<and> readiness broad = readiness small) \<and>
    (\<exists>fluent::'c mastery. knows fluent = knows small \<and> readiness small < readiness fluent)"
  using one_science_can_gain_a_conclusion_or_gain_facility_at_fixed_extension[OF assms] assms by blast

lemma an_increasing_history_does_not_itself_contain_a_decrease:
  defines "degree \<equiv> (\<lambda>t::nat. t+1)"
  shows "(\<exists>t. degree t < degree (t+1)) \<and> \<not> (\<exists>t. degree (t+1) < degree t)"
  unfolding degree_def by simp

lemma conditional_diminution_of_a_received_habit_needs_no_separate_subjectless_form:
  fixes one :: "'f" and capacity :: nat assumes "0 < capacity"
  shows "\<exists>(before::'f \<times> nat) (after::'f \<times> nat). fst before = one \<and> fst after = one \<and>
    snd after < snd before \<and> 0 < snd after"
  apply (rule exI[where x="(one,Suc capacity)"])
  apply (rule exI[where x="(one,capacity)"])
  using assms by simp

lemma describing_the_curvature_of_a_nose_and_a_nose_with_curvature_preserves_incidence:
  fixes ofNose :: "'c \<Rightarrow> 'n \<Rightarrow> bool"
  shows "(\<exists>c n. ofNose c n) = (\<exists>n c. ofNose c n)"
  by blast

lemma either_part_alone_fails_to_characterize_a_snub_nose:
  defines "nose \<equiv> (\<lambda>s::bool \<times> bool. fst s)" and "curved \<equiv> (\<lambda>s::bool \<times> bool. snd s)"
  shows "(\<exists>s. nose s \<and> \<not> curved s) \<and> (\<exists>s. curved s \<and> \<not> nose s) \<and> (\<exists>s. nose s \<and> curved s)"
  unfolding nose_def curved_def by auto

end
