theory Prudence_And_Its_Counterfeits
  imports Prudence_And_Negligence
begin

lemma treating_a_bodily_good_as_one_final_end_misorders_the_whole_life:
  fixes bodily adequate :: "'g \<Rightarrow> bool"
    and chosenAsUltimate :: "'g \<Rightarrow> bool"
    and endGood :: "'g"
  assumes "bodily endGood"
    "chosenAsUltimate endGood"
    "\<forall> g. bodily g \<longrightarrow> \<not> adequate g"
  shows "\<not> (\<forall> g. chosenAsUltimate g \<longrightarrow> adequate g)"
  using assms by blast

lemma care_for_the_body_can_be_subordinate_to_a_worthy_end:
  fixes bodilyCare subordinateToWorthyEnd makesBodyUltimate :: "'a \<Rightarrow> bool"
    and nourishment :: "'a"
  assumes "bodilyCare nourishment"
    "subordinateToWorthyEnd nourishment"
    "\<forall> a. subordinateToWorthyEnd a \<longrightarrow> \<not> makesBodyUltimate a"
  shows "\<not> (\<forall> a. bodilyCare a \<longrightarrow> makesBodyUltimate a)"
  using assms by blast

lemma a_bad_end_and_false_means_are_independent_sources_of_misjudgment:
  fixes goodEnd falseMeans soundPractice :: "'a \<Rightarrow> bool"
    and course :: "'a"
  assumes "goodEnd course"
    "falseMeans course"
    "\<forall> a. soundPractice a \<longrightarrow> \<not> falseMeans a"
  shows "goodEnd course \<and> \<not> soundPractice course"
  using assms by blast

lemma carrying_out_a_deceptive_plan_presupposes_but_exceeds_devising_it:
  fixes devised carriedOut :: "'a \<Rightarrow> bool"
    and plan :: "'a"
  assumes "devised plan"
    "\<not> carriedOut plan"
  shows "\<not> (\<forall> a. devised a \<longrightarrow> carriedOut a)"
  using assms by blast

lemma the_general_execution_of_deceit_is_broader_than_fraud_in_deeds:
  fixes deceitfulUtterance executedDeceit fraudByDeed :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "deceitfulUtterance utterance"
    "\<forall> a. deceitfulUtterance a \<longrightarrow> executedDeceit a"
    "\<not> fraudByDeed utterance"
  shows "\<not> (\<forall> a. executedDeceit a \<longrightarrow> fraudByDeed a)"
  using assms by blast

lemma trust_in_providence_is_compatible_with_due_temporal_care:
  fixes caresForTemporal displacesSpiritual :: "'a \<Rightarrow> bool"
    and duty :: "'a"
  assumes "caresForTemporal duty"
    "\<not> displacesSpiritual duty"
  shows "\<not> (\<forall> a. caresForTemporal a \<longrightarrow> displacesSpiritual a)"
  using assms by blast

lemma a_real_future_need_may_still_be_attended_to_at_the_wrong_time:
  fixes concern :: "'a \<Rightarrow> bool"
    and fittingAt :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and futureBusiness :: "'a"
    and today tomorrow :: "'t"
  assumes "concern futureBusiness"
    "fittingAt futureBusiness tomorrow"
    "\<not> fittingAt futureBusiness today"
  shows "concern futureBusiness \<and> today \<noteq> tomorrow"
  using assms by metis

lemma a_disordered_interest_in_external_goods_can_supply_a_motive_for_false_means:
  fixes desiredUnduly :: "'g \<Rightarrow> bool"
    and employsFalseMeans :: "'a \<Rightarrow> bool"
    and soughtBy :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and motiveOf :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and gain :: "'g"
    and act :: "'a"
  assumes "desiredUnduly gain"
    "employsFalseMeans act"
    "soughtBy gain act"
    "\<forall> g a. desiredUnduly g \<longrightarrow> soughtBy g a \<longrightarrow> motiveOf g a"
  shows "employsFalseMeans act \<and> (\<exists> g. desiredUnduly g \<and> motiveOf g act)"
  using assms by blast

end
