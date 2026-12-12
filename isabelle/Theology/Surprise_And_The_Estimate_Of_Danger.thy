theory Surprise_And_The_Estimate_Of_Danger
  imports Moral_Fear_Objects Moral_Hope
begin

lemma a_greater_appearance_and_the_loss_of_preparation_can_concur_in_the_same_surprise:
  fixes unexpected prepared resists :: "'e \<Rightarrow> bool" and estimate :: "'e \<Rightarrow> nat"
  assumes arrival: "unexpected sudden" and noTime: "\<forall>e. unexpected e \<longrightarrow> \<not> prepared e" and remedy: "\<forall>e. resists e \<longrightarrow> prepared e"
    and ready: "resists familiar" and looksGreater: "estimate familiar < estimate sudden"
  shows "(estimate familiar < estimate sudden \<and> \<not> resists sudden) \<and> (prepared familiar \<and> resists familiar) \<and> \<not> (\<forall>e. \<not> prepared e \<longrightarrow> resists e)"
  using surprise_removes_time_to_prepare[where sudden=unexpected and prepared=prepared and readilyResisted=resists, OF arrival noTime remedy] ready remedy looksGreater noTime arrival by blast

lemma practice_can_aid_hope_and_remove_a_ground_of_fear_while_disappointment_can_reduce_hope:
  fixes trained failed able expects hopeful overmatched :: "'p \<Rightarrow> bool"
  assumes practice: "trained skilled" and learned: "\<forall>p. trained p \<longrightarrow> able p" and setback: "failed disappointed"
    and corrects: "\<forall>p. failed p \<longrightarrow> \<not> expects p" and obj: "\<forall>p. hopeful p \<longrightarrow> expects p" and opportunity: "\<forall>p. able p \<longrightarrow> hopeful p"
    and mismatch: "\<forall>p. overmatched p \<longrightarrow> \<not> able p"
  shows "(able skilled \<and> hopeful skilled \<and> \<not> overmatched skilled) \<and> \<not> hopeful disappointed \<and> skilled \<noteq> disappointed"
  using experience_changes_hope_in_two_ways[where trained=trained and failure=failed and actualPower=able and believesPossible=expects and hopeful=hopeful, OF practice learned setback corrects obj] opportunity mismatch by blast

lemma sudden_anger_can_be_recognized_while_an_unexpected_outcome_can_follow_an_unhurried_change:
  fixes rapid publiclyVisible foreseen :: "'e \<Rightarrow> bool"
  assumes "rapid abrupt \<and> publiclyVisible abrupt" "\<not> rapid quiet \<and> \<not> foreseen quiet" "\<forall>e. publiclyVisible e \<longrightarrow> foreseen e"
  shows "(rapid abrupt \<and> foreseen abrupt) \<and> (\<not> rapid quiet \<and> \<not> foreseen quiet) \<and> \<not> (\<forall>e. rapid e \<longrightarrow> \<not> foreseen e) \<and> \<not> (\<forall>e. \<not> foreseen e \<longrightarrow> rapid e)"
  using assms by blast

lemma reflection_can_reduce_the_first_estimate_in_one_case_and_reveal_greater_danger_in_another:
  fixes initial reconsidered :: "'e \<Rightarrow> nat"
  assumes known: "reconsidered familiar < initial familiar" and discovery: "initial newlyUnderstood < reconsidered newlyUnderstood"
  shows "\<not> (\<forall>e. reconsidered e \<le> initial e) \<and> \<not> (\<forall>e. initial e \<le> reconsidered e) \<and> familiar \<noteq> newlyUnderstood"
proof -
  have down: "\<not> initial familiar \<le> reconsidered familiar" using known by simp
  have up: "\<not> reconsidered newlyUnderstood \<le> initial newlyUnderstood" using discovery by simp
  have diff: "familiar \<noteq> newlyUnderstood" using known discovery by auto
  show ?thesis using down up diff by blast
qed

lemma one_level_of_resources_can_be_a_gain_or_a_loss_against_different_prior_conditions:
  fixes poor now rich :: nat
  assumes "poor < now" "now < rich"
  shows "(0 < now - poor \<and> 0 < rich - now) \<and> (\<exists>earlier. earlier < now) \<and> (\<exists>earlier. now < earlier) \<and> poor \<noteq> rich"
proof -
  have gaps: "0 < now - poor \<and> 0 < rich - now" using assms by simp
  have diff: "poor \<noteq> rich" using assms by auto
  show ?thesis using assms gaps diff by blast
qed

lemma equal_time_since_two_losses_need_not_give_equal_relief_from_grief:
  fixes elapsed :: "'p \<Rightarrow> nat" and revised eased :: "'p \<Rightarrow> bool"
  assumes "elapsed reconsidered = elapsed unchanged" "revised reconsidered \<and> \<not> revised unchanged" "\<forall>p. eased p \<longleftrightarrow> revised p"
  shows "(elapsed reconsidered = elapsed unchanged \<and> eased reconsidered \<and> \<not> eased unchanged) \<and> \<not> (\<forall>a b. elapsed a = elapsed b \<longrightarrow> eased a \<longrightarrow> eased b)"
  using assms by blast

lemma augustines_account_of_human_alarm_leaves_the_security_he_attributes_to_god_intact:
  fixes loves exposed :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and alarms :: "'p \<Rightarrow> bool"
  assumes "loves person beloved" "exposed person beloved" "\<forall>p g. loves p g \<longrightarrow> exposed p g \<longrightarrow> alarms p" "\<forall>g. \<not> exposed god g"
  shows "(alarms person \<and> exposed person beloved) \<and> \<not> exposed god beloved \<and> person \<noteq> god"
  using assms by blast

end
