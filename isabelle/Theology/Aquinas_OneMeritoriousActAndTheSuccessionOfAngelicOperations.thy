theory Aquinas_OneMeritoriousActAndTheSuccessionOfAngelicOperations
  imports Aquinas_TheWorkThePrizeAndTheTimeOfAngelicMerit Aquinas_SupplementSeparatedSouls
begin

lemma delaying_the_harder_human_case_entails_delaying_the_easier_angelic_case_only_if_greater_difficulty_cannot_lengthen_the_way:
  fixes human angel :: "'person"
    and burden :: "'person \<Rightarrow> nat"
    and firstActReward :: "'person \<Rightarrow> bool"
  assumes "burden angel < burden human"
    "\<not> firstActReward human"
    "\<forall> x y. burden x < burden y \<longrightarrow> firstActReward x \<longrightarrow> firstActReward y"
  shows "\<not> firstActReward angel \<and> \<not> firstActReward human"
  using assms by blast

lemma the_conclusion_of_glory_in_the_first_instant_requires_identifying_immediate_succession_with_the_very_date_of_the_first_act:
  fixes creation merit reward :: "nat"
    and withoutIntervening :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "merit = creation"
    "withoutIntervening merit reward"
    "\<forall> t s. withoutIntervening t s \<longrightarrow> t = s"
  shows "reward = creation"
  using assms by metis

lemma a_great_difference_of_states_requires_several_meritorious_acts_only_when_the_number_of_acts_must_track_the_difference:
  fixes distance acts :: "nat"
  assumes "1 < distance"
    "distance \<le> acts"
  shows "1 < acts \<and> acts \<noteq> 1"
  using assms by arith

lemma the_parity_with_a_separated_soul_requires_both_merit_and_the_absence_of_a_further_impediment:
  fixes soul angel :: "'person"
    and deserves owesPurification immediatelyReceives eventuallyReceives :: "'person \<Rightarrow> bool"
  assumes "deserves soul \<and> deserves angel"
    "owesPurification soul"
    "\<not> owesPurification angel"
    "\<forall> x. deserves x \<longrightarrow> eventuallyReceives x"
    "\<forall> x. owesPurification x \<longrightarrow> \<not> immediatelyReceives x"
    "\<forall> x. deserves x \<longrightarrow> \<not> owesPurification x \<longrightarrow> immediatelyReceives x"
  shows "(eventuallyReceives soul \<and> \<not> immediatelyReceives soul) \<and> immediatelyReceives angel \<and> \<not> (\<forall> x. deserves x \<longrightarrow> immediatelyReceives x)"
  proof -
    have m: "deserves soul" using assms(1) by blast
    have s: "eventuallyReceives soul \<and> \<not> immediatelyReceives soul" using an_outstanding_impediment_qualifies_immediate_reception[where soul=soul and deservesGlory=deserves and owesPurification=owesPurification and immediatelyReceives=immediatelyReceives and eventuallyReceives=eventuallyReceives, OF m assms(2,4,5)] .
    show ?thesis using s assms(1,3,6) by blast
  qed

lemma a_single_act_of_charity_can_merit_for_a_human_and_an_angel_even_if_the_human_does_not_immediately_receive_the_end:
  fixes angel human :: "'person"
    and firstAct :: "'kind"
    and charity merits rewardedAfter :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "charity angel firstAct \<and> charity human firstAct"
    "\<forall> x t. charity x t \<longrightarrow> merits x t"
    "\<forall> t. merits angel t \<longrightarrow> rewardedAfter angel t"
    "\<not> rewardedAfter human firstAct"
  shows "(merits angel firstAct \<and> rewardedAfter angel firstAct) \<and> (merits human firstAct \<and> \<not> rewardedAfter human firstAct)"
  proof -
    have a: "charity angel firstAct" using assms(1) by blast
    have r: "merits angel firstAct \<and> rewardedAfter angel firstAct" using one_act_of_charity_and_immediate_fruition[where angel=angel and firstAct=firstAct and charitable=charity and meritorious=merits and fruitionAfter=rewardedAfter, OF a assms(2,3)] .
    show ?thesis using r assms(1,2,4) by blast
  qed

lemma a_longer_way_for_the_human_recipient_can_follow_the_recipients_mode_without_requiring_more_than_one_act_for_merit:
  fixes human angel :: "'person"
    and requiredForMerit wayLength :: "'person \<Rightarrow> nat"
  assumes "requiredForMerit human = 1 \<and> requiredForMerit angel = 1"
    "wayLength angel < wayLength human"
  shows "requiredForMerit human = requiredForMerit angel \<and> wayLength human \<noteq> wayLength angel \<and> \<not> (\<forall> x y. requiredForMerit x = requiredForMerit y \<longrightarrow> wayLength x = wayLength y)"
  using assms by (metis less_irrefl)

lemma successive_angelic_acts_can_occupy_distinct_instants_without_any_intermediate_act_between_them:
  fixes act fruition :: "'kind"
    and position :: "'kind \<Rightarrow> nat"
    and merits enjoys initialGrace fullGrace :: "'kind \<Rightarrow> bool"
  assumes "merits act"
    "enjoys fruition"
    "\<forall> t. merits t \<longrightarrow> initialGrace t"
    "\<forall> t. enjoys t \<longrightarrow> fullGrace t"
    "\<forall> t. initialGrace t \<longrightarrow> \<not> fullGrace t"
    "position fruition = position act + 1"
  shows "(act \<noteq> fruition \<and> position act < position fruition) \<and> \<not> (\<exists> other. position act < position other \<and> position other < position fruition)"
  proof -
    have diff: "act \<noteq> fruition" using the_one_act_proposal_cannot_simultaneously_realize_both_merit_and_fruition_if_their_graced_principles_are_incompatible_at_one_stage[where before=act and finalStage=fruition and merits=merits and enjoys=enjoys and initialGrace=initialGrace and fullGrace=fullGrace, OF assms(1,2,3,4,5)] by blast
    have ordering: "position act < position fruition" using assms(6) by arith
    have noMid: "\<not> (\<exists> k. position act < position k \<and> position k < position fruition)" using assms(6) by auto
    show ?thesis using diff ordering noMid by blast
  qed

lemma a_single_intermediate_act_can_suffice_for_ordination_to_glory_without_another_intermediate_merit:
  fixes charity glory :: "'kind"
    and ordersTo immediatelyBefore :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and between :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "ordersTo charity glory"
    "immediatelyBefore charity glory"
    "\<forall> a e. immediatelyBefore a e \<longrightarrow> \<not> (\<exists> m. between a m e)"
  shows "(\<exists> a. ordersTo a glory) \<and> \<not> (\<exists> m. between charity m glory)"
  using assms by blast

end
