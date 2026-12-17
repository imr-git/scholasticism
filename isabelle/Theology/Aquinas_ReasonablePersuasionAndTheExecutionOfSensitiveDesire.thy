theory Aquinas_ReasonablePersuasionAndTheExecutionOfSensitiveDesire
  imports Aquinas_PleasureAvoidanceAndResistanceToAnObstacle
begin

lemma a_sensitive_impulse_can_arise_without_deliberation_while_later_deliberation_changes_its_intensity:
  fixes initial later :: "'kind"
    and intensity :: "'kind \<Rightarrow> nat"
    and considered :: "'kind \<Rightarrow> bool"
  assumes "\<not> considered initial"
    "considered later"
    "intensity later < intensity initial"
  shows "initial \<noteq> later \<and> intensity later \<noteq> intensity initial \<and> \<not> (\<forall> t. \<not> considered t)"
  using assms by auto

lemma resistance_to_the_law_of_the_mind_can_take_place_without_consent_or_outward_execution:
  fixes resisted indulged :: "'person"
    and felt consented executed :: "'person \<Rightarrow> bool"
  assumes "felt resisted \<and> felt indulged"
    "\<not> consented resisted"
    "consented indulged \<and> executed indulged"
    "\<forall> x. executed x \<longrightarrow> consented x"
  shows "(felt resisted \<and> \<not> executed resisted) \<and> (felt indulged \<and> executed indulged) \<and> resisted \<noteq> indulged"
  proof -
  have impulse: "felt resisted" using assms(1) by blast
  note h = sensitive_urge_alone_does_not_command_human_action[where urge=resisted and felt=felt and enacted=executed and consented=consented, OF impulse assms(2,4)]
  show ?thesis using h assms by metis
qed

lemma an_external_sense_cannot_be_exercised_at_will_when_its_object_is_absent:
  fixes now :: "'kind"
    and willsHearing sound hears :: "'kind \<Rightarrow> bool"
  assumes "willsHearing now"
    "\<not> sound now"
    "\<forall> t. hears t \<longrightarrow> sound t"
  shows "(willsHearing now \<and> \<not> hears now) \<and> \<not> (\<forall> t. willsHearing t \<longrightarrow> hears t)"
  using assms by blast

lemma the_fact_that_desire_and_anger_admit_persuasion_does_not_entail_that_every_instance_has_been_persuaded:
  fixes desire anger :: "'person"
    and disciplined unruly :: "'kind"
    and openTo persuaded :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "openTo anger disciplined \<and> persuaded anger disciplined"
    "openTo desire unruly \<and> \<not> persuaded desire unruly"
  shows "(\<exists> x t. openTo x t \<and> persuaded x t) \<and> \<not> (\<forall> x t. openTo x t \<longrightarrow> persuaded x t)"
  using assms by blast

lemma a_general_consideration_can_change_fear_through_a_revised_particular_estimate:
  fixes agent :: "'person"
    and encounter :: "'kind"
    and sheltered safer :: "'kind \<Rightarrow> bool"
    and recognizes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and fearBefore fearAfter :: "nat"
  assumes "\<forall> k. sheltered k \<longrightarrow> safer k"
    "sheltered encounter \<and> recognizes agent encounter"
    "\<forall> k. safer k \<longrightarrow> recognizes agent k \<longrightarrow> fearAfter < fearBefore"
  shows "safer encounter \<and> fearAfter < fearBefore"
  using assms by blast

lemma particular_application_explains_why_regulating_an_impulse_is_attributed_to_reason_in_its_discursive_office:
  fixes agent :: "'person"
    and deed :: "'kind"
    and hasRole :: "'person \<Rightarrow> bool"
    and appropriate :: "'kind \<Rightarrow> bool"
    and directs enactedVia :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p k. hasRole p \<longrightarrow> appropriate k \<longrightarrow> directs p k"
    "hasRole agent \<and> appropriate deed"
    "\<forall> p k. directs p k \<longrightarrow> enactedVia p k"
  shows "(directs agent deed \<and> enactedVia agent deed) \<and> (\<exists> k. appropriate k \<and> directs agent k)"
  proof -
  note h = a_universal_practical_rule_reaches_this_occasion_only_through_the_judgment_that_it_falls_under_the_rule[where agent=agent and deed=deed and hasRole=hasRole and appropriate=appropriate and directs=directs and executedVia=enactedVia, OF assms]
  show ?thesis using h assms by blast
qed

lemma an_impulse_that_moves_the_sheep_to_flight_can_be_felt_in_a_human_without_the_willed_execution_of_that_flight:
  fixes sheep human :: "'person"
    and felt flees consented :: "'person \<Rightarrow> bool"
  assumes "felt sheep \<and> flees sheep"
    "felt human \<and> \<not> consented human"
    "flees human \<longrightarrow> consented human"
  shows "(felt sheep \<and> flees sheep) \<and> (felt human \<and> \<not> flees human) \<and> \<not> (\<forall> a. felt a \<longrightarrow> flees a)"
  using assms by blast

lemma an_act_can_belong_to_a_sensitive_power_while_its_occurrence_is_partly_explained_by_reason:
  fixes courageousResponse :: "'kind"
    and sensitive reasonPrompts :: "'kind \<Rightarrow> bool"
  assumes "sensitive courageousResponse"
    "reasonPrompts courageousResponse"
  shows "(\<exists> x. sensitive x \<and> reasonPrompts x) \<and> \<not> (\<forall> x. sensitive x \<longrightarrow> \<not> reasonPrompts x)"
  using assms by blast

lemma a_power_can_follow_a_command_on_one_occasion_and_resist_it_on_another_because_it_has_an_additional_principle_of_motion:
  fixes compliant resistant :: "'kind"
    and counsel follows imagePulls :: "'kind \<Rightarrow> bool"
  assumes "counsel compliant \<and> follows compliant"
    "counsel resistant \<and> imagePulls resistant \<and> \<not> follows resistant"
  shows "(\<exists> k. counsel k \<and> follows k) \<and> (\<exists> k. counsel k \<and> imagePulls k \<and> \<not> follows k) \<and> compliant \<noteq> resistant"
  using assms by metis

lemma forming_an_internal_image_in_the_absence_of_a_sensible_object_does_not_amount_to_presently_perceiving_it:
  fixes tree :: "'kind"
    and image present sees :: "'kind \<Rightarrow> bool"
  assumes "image tree"
    "\<not> present tree"
    "\<forall> k. sees k \<longrightarrow> present k"
  shows "(image tree \<and> \<not> sees tree) \<and> \<not> (\<forall> k. image k \<longrightarrow> sees k)"
  using assms by blast

end
