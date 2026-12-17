theory Comparison_Emulation_And_Envy_Disputed
  imports Consent_And_The_Daughters_Of_Acedia_Disputed Charity_And_Envy
begin

lemma the_objection_from_gregory_treats_the_neighbors_good_and_the_envious_persons_apparent_evil_under_one_description:
  fixes hasObject :: "'a \<Rightarrow> 'g"
    and joyfulGood apparentEvil :: "'g \<Rightarrow> bool"
    and sorrow :: "'a \<Rightarrow> bool"
    and envy :: "'a"
    and prosperity :: "'g"
  assumes "hasObject envy = prosperity"
    "joyfulGood prosperity"
    "\<forall> g. joyfulGood g \<longrightarrow> \<not> apparentEvil g"
    "\<forall> a. sorrow a \<longrightarrow> apparentEvil (hasObject a)"
  shows "\<not> sorrow envy"
  using assms by metis

lemma the_objection_from_aristotle_treats_similarity_as_causing_only_pleasure_in_the_comparison_with_a_peer:
  fixes peerComparison pleasant sorrow :: "'a \<Rightarrow> bool"
    and comparison :: "'a"
  assumes "peerComparison comparison"
    "\<forall> a. peerComparison a \<longrightarrow> pleasant a"
    "\<forall> a. pleasant a \<longrightarrow> \<not> sorrow a"
  shows "\<not> sorrow comparison"
  using assms by blast

lemma a_small_shortfall_challenges_the_claim_that_sorrow_requires_a_great_deficiency:
  fixes envies gravelyDeficient grieves :: "'p \<Rightarrow> bool"
    and rival :: "'p"
  assumes "\<not> gravelyDeficient rival"
    "envies rival"
    "\<forall> p. grieves p \<longrightarrow> gravelyDeficient p"
  shows "\<exists> p. envies p \<and> \<not> grieves p"
  using assms by blast

lemma the_objection_from_memory_assumes_one_unchanging_description_of_the_previously_possessed_good:
  fixes recallsPossessed occasionsPleasure occasionsEnvy occasionsSorrow :: "'m \<Rightarrow> bool"
    and memory :: "'m"
  assumes "recallsPossessed memory"
    "occasionsEnvy memory"
    "\<forall> x. recallsPossessed x \<longrightarrow> occasionsPleasure x"
    "\<forall> x. occasionsPleasure x \<longrightarrow> \<not> occasionsSorrow x"
  shows "occasionsEnvy memory \<and> \<not> occasionsSorrow memory"
  using assms by blast

lemma damascenes_definition_places_sorrow_among_the_features_of_each_instance_of_envy:
  fixes envious sorrowAtAnothersGood sorrow :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. envious a \<longrightarrow> sorrowAtAnothersGood a"
    "\<forall> a. sorrowAtAnothersGood a \<longrightarrow> sorrow a"
  shows "\<forall> a. envious a \<longrightarrow> sorrow a"
  using assms by blast

lemma one_good_can_belong_to_a_neighbor_and_occasion_sorrow_under_an_appraisal_of_comparative_loss:
  fixes neighborGood seemsToReduceStanding occasionsSorrow :: "'g \<Rightarrow> bool"
    and honor :: "'g"
  assumes "neighborGood honor"
    "seemsToReduceStanding honor"
    "\<forall> g. seemsToReduceStanding g \<longrightarrow> occasionsSorrow g"
  shows "\<exists> g. neighborGood g \<and> occasionsSorrow g"
  using assms by (rule anothers_excellence_can_be_seen_as_a_loss_of_ones_own_standing)

lemma the_scope_of_rivalry_follows_the_scope_of_the_comparison_a_person_actually_seeks:
  fixes envies seeksToMatch :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and commoner king :: "'p"
  assumes "\<not> seeksToMatch commoner king"
    "\<forall> p q. envies p q \<longrightarrow> seeksToMatch p q"
  shows "\<not> envies commoner king"
  using assms by blast

lemma a_neighbors_gain_can_reverse_relative_precedence_while_ones_own_measure_remains_fixed:
  fixes n :: nat
  shows "let own = n + 1; rivalBefore = n; rivalAfter = n + 2 in rivalBefore < own \<and> own < rivalAfter"
  by (simp add: Let_def)

lemma the_same_past_good_can_occur_under_three_different_aspects_in_recollection:
  fixes formerlyHeld lost nowHeldByRival :: "'g \<Rightarrow> bool"
    and pleasantAsFormer sorrowfulAsLost enviedAsSurpassed :: "'g \<Rightarrow> bool"
    and prize :: "'g"
  assumes "formerlyHeld prize \<and> lost prize \<and> nowHeldByRival prize"
    "\<forall> g. formerlyHeld g \<longrightarrow> pleasantAsFormer g"
    "\<forall> g. lost g \<longrightarrow> sorrowfulAsLost g"
    "\<forall> g. nowHeldByRival g \<longrightarrow> enviedAsSurpassed g"
  shows "pleasantAsFormer prize \<and> sorrowfulAsLost prize \<and> enviedAsSurpassed prize"
  using assms by blast

lemma jeromes_educational_advice_would_give_a_counterexample_if_his_word_signified_envy_in_the_strict_sense:
  fixes recommends strictEnvy sinful :: "'a \<Rightarrow> bool"
    and schoolRivalry :: "'a"
  assumes "recommends schoolRivalry"
    "strictEnvy schoolRivalry"
    "\<forall> a. recommends a \<longrightarrow> \<not> sinful a"
  shows "\<exists> a. strictEnvy a \<and> \<not> sinful a"
  using assms by blast

lemma the_objection_from_proverbs_counts_concern_over_the_wickeds_rule_as_envy_under_a_broad_definition:
  fixes apprehendsOthersGood envious sinful :: "'a \<Rightarrow> bool"
    and lament :: "'a"
  assumes "apprehendsOthersGood lament"
    "\<not> sinful lament"
    "\<forall> a. apprehendsOthersGood a \<longrightarrow> envious a"
  shows "\<exists> a. envious a \<and> \<not> sinful a"
  using assms by blast

lemma the_argument_from_zeal_for_the_house_of_god_requires_the_good_zeal_to_be_an_instance_of_envy:
  fixes zeal praised envy :: "'a \<Rightarrow> bool"
    and devotion :: "'a"
  assumes "zeal devotion \<and> praised devotion"
    "\<forall> a. zeal a \<longrightarrow> envy a"
  shows "\<exists> a. envy a \<and> praised a"
  using assms by blast

lemma classifying_envys_bodily_affliction_as_a_penalty_excludes_fault_only_on_an_exclusive_reading:
  fixes hasPain punitive culpable :: "'a \<Rightarrow> bool"
    and envy :: "'a"
  assumes "hasPain envy"
    "\<forall> a. hasPain a \<longrightarrow> punitive a"
    "\<forall> a. punitive a \<longrightarrow> \<not> culpable a"
  shows "\<not> culpable envy"
  using assms by blast

lemma galatians_prohibits_mutual_envy_in_its_warning_against_the_desire_for_empty_glory:
  fixes mutualEnvy forbidden wrongful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. mutualEnvy a \<longrightarrow> forbidden a"
    "\<forall> a. forbidden a \<longrightarrow> wrongful a"
  shows "\<forall> a. mutualEnvy a \<longrightarrow> wrongful a"
  using assms by blast

lemma emulation_of_a_successful_fellow_student_can_aim_at_growth_without_regretting_the_students_success:
  fixes wantsProgress resentsSuccess strictEnvy :: "'a \<Rightarrow> bool"
    and emulation :: "'a"
  assumes "wantsProgress emulation"
    "\<not> resentsSuccess emulation"
    "\<forall> a. strictEnvy a \<longrightarrow> resentsSuccess a"
  shows "wantsProgress emulation \<and> \<not> strictEnvy emulation"
  using assms by blast

lemma the_concern_described_in_proverbs_can_be_about_harm_to_the_community:
  fixes fearsHarm resentsExcellence envious :: "'a \<Rightarrow> bool"
    and concern :: "'a"
  assumes "fearsHarm concern"
    "\<not> resentsExcellence concern"
    "\<forall> a. envious a \<longrightarrow> resentsExcellence a"
  shows "fearsHarm concern \<and> \<not> envious concern"
  using assms by (rule sorrow_at_someones_dangerous_power_need_not_be_envy)

lemma a_zeal_for_honorable_goods_supplies_a_counterexample_to_treating_all_zeal_as_envy:
  fixes zeal praiseworthy envy :: "'a \<Rightarrow> bool"
    and seeksWisdom :: "'a"
  assumes "zeal seeksWisdom"
    "praiseworthy seeksWisdom"
    "\<forall> a. envy a \<longrightarrow> \<not> praiseworthy a"
  shows "\<not> (\<forall> a. zeal a \<longrightarrow> envy a)"
  using assms by blast

lemma an_act_can_be_culpable_by_its_object_and_afflictive_by_a_concomitant_effect:
  fixes wrongfulObject painfulAdjunct culpable afflictive :: "'a \<Rightarrow> bool"
    and actOfEnvy :: "'a"
  assumes "wrongfulObject actOfEnvy"
    "painfulAdjunct actOfEnvy"
    "\<forall> a. wrongfulObject a \<longrightarrow> culpable a"
    "\<forall> a. painfulAdjunct a \<longrightarrow> afflictive a"
  shows "\<exists> a. culpable a \<and> afflictive a"
  using assms by blast

end
