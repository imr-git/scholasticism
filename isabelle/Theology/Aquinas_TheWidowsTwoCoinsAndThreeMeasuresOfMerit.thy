theory Aquinas_TheWidowsTwoCoinsAndThreeMeasuresOfMerit
  imports Aquinas_BrightnessInTheHomilyAndTheHabitsWhoseOccasionsWereAbsent
begin

lemma needing_grace_for_more_purposes_does_not_entail_a_higher_degree_of_grace_for_the_end_common_to_both_states:
  fixes original fallen :: "'state"
    and endOfLife healing :: "'purpose"
    and needs :: "'state \<Rightarrow> 'purpose \<Rightarrow> bool"
    and gift :: "'state \<Rightarrow> nat"
  assumes "needs original endOfLife \<and> needs fallen endOfLife"
    "needs fallen healing \<and> \<not> needs original healing"
    "gift fallen \<le> gift original"
  shows "(\<exists> p. needs fallen p \<and> \<not> needs original p) \<and> endOfLife \<noteq> healing \<and> \<not> (gift original < gift fallen)"
  using assms by auto

lemma a_crown_awarded_to_one_who_strives_lawfully_does_not_order_all_rewards_by_increasing_difficulty:
  fixes easier harder :: "'act"
    and lawful crowned :: "'act \<Rightarrow> bool"
    and difficulty charity :: "'act \<Rightarrow> nat"
  assumes "\<forall> x. crowned x \<longrightarrow> lawful x"
    "crowned easier \<and> crowned harder"
    "difficulty easier < difficulty harder"
    "charity easier = charity harder"
  shows "(lawful easier \<and> lawful harder) \<and> \<not> (\<forall> x y. difficulty x < difficulty y \<longrightarrow> charity x < charity y)"
  using assms by (metis less_irrefl)

lemma lombards_denial_of_merit_for_mere_original_resistance_turns_on_the_middle_step_from_resistance_to_merit:
  fixes first :: "'stage"
    and stands advances further merits resists :: "'stage \<Rightarrow> bool"
  assumes "stands first"
    "\<not> further first"
    "\<forall> s. advances s \<longrightarrow> further s"
    "\<forall> s. merits s \<longrightarrow> advances s"
    "\<forall> s. stands s \<longrightarrow> resists s"
  shows "(resists first \<and> \<not> merits first) \<and> \<not> (\<forall> s. resists s \<longrightarrow> merits s)"
  using the_objection_from_resistance_to_meritorious_progress_fails_at_the_claim_that_every_resistance_is_a_merit[where initial=first and stands=stands and advances=advances and further=further and merits=merits and resists=resists, OF assms] assms(4) by blast

lemma the_principal_comparison_rules_out_an_unqualified_superiority_of_the_fallen_state_without_settling_every_subordinate_measure:
  fixes original fallen :: "'state"
    and better principal relativeMerit :: "'state \<Rightarrow> 'state \<Rightarrow> bool"
  assumes "\<not> better fallen original"
    "\<forall> x y. principal x y \<longrightarrow> better x y"
    "relativeMerit fallen original"
  shows "(\<not> principal fallen original \<and> relativeMerit fallen original) \<and> \<not> (\<forall> x y. relativeMerit x y \<longrightarrow> better x y)"
  using assms by blast

lemma the_widows_smaller_gift_can_take_a_larger_share_of_what_she_has_than_a_greater_gift_takes_from_surplus:
  fixes widowGift widowMeans richGift richMeans :: "nat"
  assumes "widowGift = 2"
    "widowMeans = widowGift"
    "widowGift < richGift"
    "richGift < richMeans"
  shows "(widowGift < richGift \<and> richGift * widowMeans < widowGift * richMeans) \<and> \<not> (widowGift * richMeans \<le> richGift * widowMeans)"
  using assms by arith

lemma the_root_in_charity_the_size_of_the_act_and_its_relative_difficulty_can_yield_different_rankings_of_the_same_two_states:
  fixes original fallen :: "'state"
    and moreGrace harder rootRank relativeRank :: "'state \<Rightarrow> 'state \<Rightarrow> bool"
    and work :: "'state \<Rightarrow> nat"
  assumes "moreGrace original fallen"
    "harder fallen original"
    "\<forall> x y. moreGrace x y \<longrightarrow> rootRank x y"
    "\<forall> x y. harder x y \<longrightarrow> relativeRank x y"
    "work fallen < work original"
  shows "(rootRank original fallen \<and> work fallen < work original) \<and> relativeRank fallen original \<and> original \<noteq> fallen"
  using merit_can_be_compared_by_grace_and_by_relative_difficulty[where innocent=original and fallen=fallen and moreGrace=moreGrace and greaterDifficulty=harder and higherByGrace=rootRank and higherByEffort=relativeRank, OF assms(1,2,3,4)] assms(5) by auto

lemma remission_and_support_after_the_fall_extend_the_number_of_needs_without_displacing_eternal_life_as_the_principal_need:
  fixes life pardon support :: "'purpose"
    and before after :: "'purpose \<Rightarrow> bool"
  assumes "before life \<and> after life"
    "after pardon \<and> \<not> before pardon"
    "after support \<and> \<not> before support"
    "\<forall> p. before p \<longrightarrow> after p"
  shows "(\<forall> p. before p \<longrightarrow> after p) \<and> \<not> (\<forall> p. after p \<longrightarrow> before p) \<and> (life \<noteq> pardon \<and> life \<noteq> support)"
  using assms by blast

lemma equal_promptitude_in_an_easy_and_a_difficult_action_can_coexist_with_unequal_actual_cost:
  fixes readyAgent striver :: "'agent"
    and willingIfHard actualDifficulty :: "'agent \<Rightarrow> nat"
    and bearsPenalty :: "'agent \<Rightarrow> bool"
  assumes "willingIfHard readyAgent = willingIfHard striver"
    "actualDifficulty readyAgent < actualDifficulty striver"
    "bearsPenalty striver"
  shows "(willingIfHard readyAgent = willingIfHard striver \<and> bearsPenalty striver) \<and> \<not> (\<forall> x y. actualDifficulty x < actualDifficulty y \<longrightarrow> willingIfHard x < willingIfHard y)"
  using assms by (metis less_irrefl)

lemma greater_ease_of_resisting_a_temptation_without_grace_does_not_decide_whether_resistance_informed_by_grace_merits:
  fixes early later christ :: "'case"
    and lacksIncentive resists graced merits :: "'case \<Rightarrow> bool"
  assumes "(lacksIncentive early \<and> resists early \<and> \<not> graced early) \<and> (\<not> lacksIncentive later \<and> resists later)"
    "lacksIncentive christ \<and> resists christ \<and> merits christ"
    "\<forall> x. merits x \<longrightarrow> graced x"
  shows "(resists early \<and> \<not> merits early) \<and> (graced christ \<and> merits christ) \<and> \<not> (\<forall> c. lacksIncentive c \<longrightarrow> resists c \<longrightarrow> \<not> merits c)"
  using assms by blast

lemma the_mere_avoidance_of_a_fall_and_the_positive_will_to_persevere_remain_distinct_grounds_in_the_comparison_with_the_angels:
  fixes angel later :: "'case"
    and avoidance perseverance :: "'ground"
    and resists inclined escapes chosen :: "'case \<Rightarrow> bool"
    and credited :: "'case \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes "\<not> inclined angel"
    "resists angel"
    "\<forall> x. credited x avoidance \<longrightarrow> inclined x"
    "\<forall> x. resists x \<longrightarrow> escapes x"
    "chosen angel"
    "\<forall> x. chosen x \<longrightarrow> credited x perseverance"
    "resists later \<and> credited later avoidance"
  shows "(escapes angel \<and> credited angel perseverance \<and> \<not> credited angel avoidance) \<and> avoidance \<noteq> perseverance \<and> \<not> (\<forall> x. resists x \<longrightarrow> credited x avoidance)"
  using the_original_resistance_compared_with_the_angels_has_distinct_rewards_under_perseverance_and_under_the_mere_absence_of_a_fall[where angel=angel and struggle=later and bareAvoidance=avoidance and perseveringWill=perseverance and resists=resists and inclined=inclined and escapes=escapes and creditedForPersevering=chosen and credited=credited, OF assms] by blast

end
