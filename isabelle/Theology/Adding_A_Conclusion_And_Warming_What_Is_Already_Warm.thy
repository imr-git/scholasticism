theory Adding_A_Conclusion_And_Warming_What_Is_Already_Warm
  imports The_Measure_Of_Health_And_The_Petition_For_Faith
begin

lemma a_larger_occupied_volume_does_not_entail_extra_matter:
  fixes matter volume :: nat
  shows "\<exists>(added:: nat \<times> nat) (rarefied:: nat \<times> nat). matter < fst added \<and> volume < snd added \<and>
    fst rarefied = matter \<and> volume < snd rarefied"
  apply (rule exI[where x="(Suc matter,Suc volume)"])
  apply (rule exI[where x="(matter,Suc volume)"])
  by simp

lemma stronger_heat_can_leave_exactly_the_same_parts_warm:
  fixes heat :: "'p \<Rightarrow> nat" assumes "\<forall>p. 0 < heat p"
  shows "\<exists>later. (\<forall>p. heat p < later p) \<and> (\<forall>p. (0 < later p) = (0 < heat p))"
  apply (rule exI[where x="\<lambda>p. Suc (heat p)"])
  using assms by simp

lemma extending_cold_to_a_further_part_can_leave_the_original_part_as_cold:
  fixes first second :: "'p" and degree :: nat assumes "first \<noteq> second" "0 < degree"
  shows "\<exists>(before::'p \<Rightarrow> nat) (after::'p \<Rightarrow> nat). before first = degree \<and> after first = degree \<and>
    before second = 0 \<and> 0 < after second"
  apply (rule exI[where x="\<lambda>p. if p = first then degree else 0"])
  apply (rule exI[where x="\<lambda>p. degree"])
  using assms by simp

lemma altering_what_defines_a_colour_cannot_yield_more_of_that_same_colour:
  fixes colour :: "'x \<Rightarrow> nat"
  assumes "colour stillPale = colour pale" "colour white \<noteq> colour pale"
  shows "\<not> colour white = colour stillPale"
proof -
  have original: "colour pale = colour pale" by simp
  show ?thesis using changing_the_specifying_number_loses_the_kind_while_other_changes_can_preserve_it[where mark=colour and x=pale and y=stillPale and z=white and n="colour pale", OF original assms] by auto
qed

lemma one_science_can_gain_a_conclusion_or_gain_facility_at_fixed_extension:
  fixes initial :: "'c mastery" assumes "\<not> knows initial newClaim"
  shows "(\<exists>after::'c mastery. (\<forall>p. knows initial p \<longrightarrow> knows after p) \<and> knows after newClaim \<and>
    readiness after = readiness initial) \<and>
    (\<exists>after::'c mastery. knows after = knows initial \<and> readiness initial < readiness after)"
proof -
  have extensive: "\<exists>after::'c mastery. (\<forall>p. knows initial p \<longrightarrow> knows after p) \<and> knows after newClaim \<and>
    readiness after = readiness initial"
    using enlargement_by_new_conclusion[OF assms] by auto
  have intensive: "\<exists>after::'c mastery. knows after = knows initial \<and> readiness initial < readiness after"
    using same_extension_different_readiness[of "knows initial" "readiness initial"] by auto
  show ?thesis using extensive intensive by blast
qed

lemma receiving_whiteness_and_deepening_it_begin_in_different_states:
  fixes degree :: nat
  shows "None \<noteq> Some degree \<and> Some degree \<noteq> Some (Suc degree) \<and>
    (Some degree \<noteq> None) = (Some (Suc degree) \<noteq> None)"
  by simp

lemma extending_health_to_one_part_cannot_compensate_for_another_unsound_part:
  fixes sound :: "'p \<Rightarrow> bool" assumes "sound well" "\<not> sound ill"
  shows "(\<exists>p. sound p) \<and> \<not> (\<forall>p. sound p)"
  using assms by blast

lemma a_longer_journey_and_a_quicker_journey_have_different_measures:
  fixes d t :: nat assumes "0 < d"
  shows "(d+d)*t = d*(t+t) \<and> d*t < d*(t+1)"
  using assms by (simp add: algebra_simps)

end
