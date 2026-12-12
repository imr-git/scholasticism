theory The_Archers_Target_And_The_Measure_Of_Grace
  imports Moral_Virtue_Comparisons
begin


lemma proportional_growth_need_not_make_the_magnitudes_equal:
  "\<exists> a b factor :: nat. 0 < a \<and> a < b \<and> 1 < factor \<and>
     a * (factor * b) = b * (factor * a) \<and> factor * a < factor * b"
  by (rule exI[where x=1], rule exI[where x=2], rule exI[where x=3], simp)

lemma the_order_of_the_four_cardinal_virtues_follows_from_their_relations_to_reason:
  assumes "nearer prudence justice" "nearer justice courage" "nearer courage temperance"
    "\<And>v w. nearer v w \<Longrightarrow> better v w" "\<And>v w z. better v w \<Longrightarrow> better w z \<Longrightarrow> better v z"
  shows "(better prudence justice \<and> better justice courage \<and> better courage temperance) \<and>
    better prudence temperance"
  using assms by blast

lemma a_complete_range_and_a_common_target_can_be_shared_by_unequally_ready_bearers:
  fixes rangeOfVirtue :: "'m \<Rightarrow> bool" and level :: nat
  shows "(\<exists>(a :: 'm mastery) (b :: 'm mastery). knows a = rangeOfVirtue \<and> knows b = rangeOfVirtue \<and> readiness a < readiness b) \<and>
    \<not> (\<forall>(a :: 'm mastery) (b :: 'm mastery). knows a = knows b \<longrightarrow> readiness a = readiness b)"
proof -
  obtain a :: "'m mastery" and b :: "'m mastery" where first: "knows a = rangeOfVirtue"
    and second: "knows b = rangeOfVirtue" and less: "readiness a < readiness b"
    using same_extension_different_readiness[where content=rangeOfVirtue and n=level] by blast
  have same: "knows a = knows b" using first second by simp
  have different: "readiness a \<noteq> readiness b" using less by simp
  have counter: "\<not> (\<forall>(x :: 'm mastery) (y :: 'm mastery). knows x = knows y \<longrightarrow> readiness x = readiness y)"
    by (rule sharing_a_target_allows_unequal_readiness[where target="\<lambda>x::'m mastery. knows x"
      and readiness="\<lambda>x::'m mastery. readiness x" and a=a and b=b, OF same different])
  from first second less counter show ?thesis by blast
qed

lemma hitting_the_exact_mark_is_stronger_than_being_within_an_allowed_distance:
  "\<exists>first second radius :: nat. first = 0 \<and> second \<noteq> 0 \<and>
    first < second \<and> first \<le> radius \<and> second \<le> radius"
  by (rule exI[where x=0], rule exI[where x=1], rule exI[where x=2], simp)

lemma achieved_excess_of_justice_excludes_equal_degrees_for_all_bearers:
  fixes enters :: "'p \<Rightarrow> bool" and degree :: "'p \<Rightarrow> nat" and disciple standard :: 'p
  assumes "enters disciple" "\<And>p. enters p \<Longrightarrow> degree standard < (degree p :: nat)"
  shows "degree standard < degree disciple \<and> \<not> (\<forall>p q. degree p = degree q)"
proof -
  have excess: "degree standard < degree disciple" using assms(2)[OF assms(1)] .
  have unequal: "degree standard \<noteq> degree disciple" using excess by simp
  with excess show ?thesis by blast
qed

lemma one_giver_can_distribute_different_measures_without_a_change_in_power:
  fixes giver :: "'p \<Rightarrow> 'd" and measure :: "'p \<Rightarrow> nat" and power :: "'d \<Rightarrow> 'w"
  assumes "giver p = giver q" "measure p < (measure q :: nat)"
  shows "power (giver p) = power (giver q) \<and> \<not> (\<forall>a b. giver a = giver b \<longrightarrow> measure a = measure b)"
proof -
  have identical: "power (giver p) = power (giver q)" using assms(1) by simp
  have unequal: "measure p \<noteq> measure q" using assms(2) by simp
  from identical unequal assms(1) show ?thesis by blast
qed

lemma grammar_can_extend_while_a_virtue_already_covers_every_proper_matter:
  fixes learner :: "'m mastery"
  assumes novel: "\<not> knows learner fresh"
    and covers: "\<And>m. proper m \<Longrightarrow> exercised m"
  shows "(\<exists>later :: 'm mastery. knows later fresh \<and>
      (\<forall>m. knows learner m \<longrightarrow> knows later m) \<and> readiness learner = readiness later) \<and>
    \<not> (\<exists>m. proper m \<and> \<not> exercised m)"
  using enlargement_by_new_conclusion[OF novel] covers by blast

lemma one_bearer_can_grow_in_readiness_across_times_with_the_same_proper_range:
  fixes proper :: "'m \<Rightarrow> bool" and initial :: nat
  shows "\<exists>history :: nat \<Rightarrow> 'm mastery. (\<forall>t. knows (history t) = proper) \<and>
    readiness (history 0) = initial \<and> (\<forall>s t. s < t \<longrightarrow> readiness (history s) < readiness (history t))"
  by (rule exI[where x="\<lambda>t. \<lparr>knows = proper, readiness = initial + t\<rparr>"], simp)

end
