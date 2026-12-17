theory Aquinas_TheSerpentsWalkAndTheSuccessionOfAngelicChoices
  imports Aquinas_TheFirstInstantOfCreationAndTheTimeOfAFreeDefect
begin

lemma the_walking_of_ezekiels_oracle_implies_an_elapsed_interval_only_if_the_spiritual_subject_performs_a_continuous_motion:
  fixes walk :: "'kind"
    and spiritualReading continuous interiorTime :: "'kind \<Rightarrow> bool"
  assumes "spiritualReading walk"
    "\<forall> k. spiritualReading k \<longrightarrow> continuous k"
    "\<forall> k. continuous k \<longrightarrow> interiorTime k"
  shows "interiorTime walk"
  using assms by blast

lemma the_serpents_not_being_wicked_at_creation_excludes_a_fall_at_the_next_act_only_if_an_intervening_stage_is_required:
  fixes origin fall :: "'kind"
    and earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and innocent :: "'kind \<Rightarrow> bool"
  assumes "innocent origin"
    "\<not> innocent fall"
    "origin = fall \<or> earlier origin fall"
    "\<forall> x y. earlier x y \<longrightarrow> (\<exists> t. earlier x t \<and> earlier t y)"
  shows "earlier origin fall \<and> (\<exists> t. earlier origin t \<and> earlier t fall)"
  using assms by metis

lemma a_shared_capacity_for_sin_fixes_the_same_kind_of_delay_only_if_capacity_determines_the_timing_of_its_first_exercise:
  fixes angel human :: "'person"
    and canSin delay :: "'person \<Rightarrow> bool"
  assumes "canSin human \<and> canSin angel"
    "delay human"
    "\<forall> p q. canSin p \<longrightarrow> canSin q \<longrightarrow> delay p \<longrightarrow> delay q"
  shows "delay human \<and> delay angel"
  using assms by blast

lemma distinct_instants_have_an_intermediate_under_a_dense_temporal_order:
  fixes creation fall :: "'kind"
    and earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "earlier creation fall"
    "\<forall> x y. earlier x y \<longrightarrow> (\<exists> z. earlier x z \<and> earlier z y)"
  shows "\<exists> z. earlier creation z \<and> earlier z fall"
  using assms by blast

lemma having_been_in_the_truth_without_persevering_establishes_two_conditions_while_leaving_their_temporal_distance_undetermined:
  fixes origin :: "nat"
    and inTruth :: "nat \<Rightarrow> bool"
  assumes "inTruth origin"
    "\<not> inTruth (origin + 1)"
  shows "(\<exists> t. inTruth t) \<and> (\<exists> t. \<not> inTruth t) \<and> \<not> (\<exists> t. origin < t \<and> t < origin + 1)"
  using assms by auto

lemma an_unimpeded_meritorious_first_act_would_confirm_the_angel_at_the_next_stage_so_an_actual_fall_requires_an_immediate_obstacle:
  fixes fallen :: "'person"
    and initialGrace firstFree merit nextGlory immediateObstacle :: "'person \<Rightarrow> bool"
  assumes "initialGrace fallen"
    "firstFree fallen"
    "\<forall> p. initialGrace p \<longrightarrow> firstFree p \<longrightarrow> merit p"
    "\<forall> p. merit p \<longrightarrow> \<not> immediateObstacle p \<longrightarrow> nextGlory p"
    "\<not> nextGlory fallen"
  shows "(initialGrace fallen \<and> merit fallen) \<and> immediateObstacle fallen"
  proof -
    have m: "merit fallen" using assms(1,2,3) by blast
    have h: "immediateObstacle fallen" using the_early_fall_on_the_initial_grace_hypothesis[where a=fallen and firstMerit=merit and immediateGlory=nextGlory and obstacle=immediateObstacle, OF m assms(4,5)] .
    show ?thesis using m h assms(1) by blast
  qed

lemma without_either_initial_grace_or_the_first_free_act_the_rule_awarding_immediate_glory_can_hold_in_a_model_with_a_later_fall:
  fixes grace freeAct :: "bool"
    and onset :: "nat"
  assumes "\<not> grace \<or> \<not> freeAct"
    "onset = 2"
  shows "((grace \<and> freeAct) \<longrightarrow> onset = 1) \<and> (\<exists> t. 0 < t \<and> t < onset)"
  using assms by auto

lemma a_bodily_walk_and_an_instantaneous_turn_of_will_can_share_a_scriptural_image_without_sharing_a_temporal_measure:
  fixes bodily spiritual :: "'kind"
    and directed namedWalk extended :: "'kind \<Rightarrow> bool"
  assumes "directed bodily \<and> directed spiritual"
    "\<forall> k. directed k \<longrightarrow> namedWalk k"
    "extended bodily \<and> \<not> extended spiritual"
  shows "(namedWalk bodily \<and> namedWalk spiritual) \<and> \<not> (\<forall> k. namedWalk k \<longrightarrow> extended k)"
  using assms by blast

lemma the_first_innocent_stage_and_a_fault_at_its_successor_satisfy_origens_denial_that_the_serpent_was_created_an_enemy:
  fixes origin :: "nat"
    and enemy :: "nat \<Rightarrow> bool"
  assumes "\<not> enemy origin"
    "enemy (origin + 1)"
  shows "(\<exists> t. \<not> enemy t \<and> enemy (t + 1)) \<and> \<not> (\<exists> t. origin < t \<and> t < origin + 1)"
  using assms by auto

lemma both_one_tick_and_two_ticks_can_measure_the_same_two_endpoints_without_introducing_a_second_intermediate_angelic_operation:
  fixes creation fall :: "'kind"
    and good hostile :: "'kind \<Rightarrow> bool"
  assumes "good creation"
    "hostile fall"
    "\<forall> t. good t \<longrightarrow> \<not> hostile t"
  shows "creation \<noteq> fall \<and> (\<exists> (c1::'kind \<Rightarrow> nat) (c2::'kind \<Rightarrow> nat). c1 creation = 0 \<and> c1 fall = 1 \<and> c2 creation = 0 \<and> c2 fall = 2)"
  proof -
    have p1: "0 < (1::nat)" by simp
    have p2: "0 < (2::nat)" by simp
    note one = the_serpents_created_goodness_and_later_hostility_give_distinct_stages_without_fixing_the_measure_between_them[where creation=creation and fall=fall and good=good and hostile=hostile and ticks=1, OF assms p1]
    note two = the_serpents_created_goodness_and_later_hostility_give_distinct_stages_without_fixing_the_measure_between_them[where creation=creation and fall=fall and good=good and hostile=hostile and ticks=2, OF assms p2]
    show ?thesis using one two by blast
  qed

lemma when_a_right_angelic_election_confirms_the_agent_a_fall_later_than_the_next_election_conflicts_with_its_earlier_uprightness:
  fixes angel human :: "'person"
    and uprightAtNext confirmed laterFalls :: "'person \<Rightarrow> bool"
  assumes "uprightAtNext angel \<longrightarrow> confirmed angel"
    "\<forall> p. confirmed p \<longrightarrow> \<not> laterFalls p"
    "laterFalls angel"
    "uprightAtNext human \<and> laterFalls human"
  shows "\<not> uprightAtNext angel \<and> \<not> (\<forall> p. uprightAtNext p \<longrightarrow> confirmed p)"
  using assms by blast

lemma the_two_sequences_share_an_evening_act_and_diverge_at_the_next_act_without_an_intermediate_operation:
  fixes faithful rebel :: "'person"
    and first :: "nat"
    and knowsSelf praises dark :: "'person \<Rightarrow> nat \<Rightarrow> bool"
  assumes "knowsSelf faithful first \<and> knowsSelf rebel first"
    "praises faithful (first + 1) \<and> dark rebel (first + 1)"
    "\<forall> p t. praises p t \<longrightarrow> \<not> dark p t"
  shows "(knowsSelf faithful first \<and> knowsSelf rebel first) \<and> faithful \<noteq> rebel \<and> \<not> (\<exists> t. first < t \<and> t < first + 1)"
  using assms by auto

end
