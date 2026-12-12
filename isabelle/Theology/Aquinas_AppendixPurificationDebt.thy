theory Aquinas_AppendixPurificationDebt
  imports Aquinas_AppendixPurificationRemission
begin

lemma identifying_every_object_of_purification_with_intrinsic_defilement_would_exclude_penal_debt:
  fixes debt :: "'e"
    and intrinsicallyDefiled mayBePurged :: "'e \<Rightarrow> bool"
  assumes "\<not> intrinsicallyDefiled debt"
      "(\<forall> x. mayBePurged x \<longrightarrow> intrinsicallyDefiled x)"
  shows "\<not> mayBePurged debt"
  using assms by blast

lemma the_principle_that_only_contraries_purge_does_not_treat_two_penalties_as_contraries:
  fixes firstPenalty secondPenalty :: "'e"
    and opposed canPurge :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> opposed firstPenalty secondPenalty"
      "(\<forall> x y. canPurge x y \<longrightarrow> opposed x y)"
  shows "\<not> canPurge firstPenalty secondPenalty"
  using assms by blast

lemma the_earthly_tribulation_reading_needs_an_exclusivity_premise_to_rule_out_posthumous_purification:
  fixes fireText :: "'e"
    and signifiesEarthly signifiesLater :: "'e \<Rightarrow> bool"
  assumes "signifiesEarthly fireText"
      "(\<forall> x. signifiesEarthly x \<longrightarrow> \<not> signifiesLater x)"
  shows "\<not> signifiesLater fireText"
  using assms by blast

lemma the_stronger_purifying_penalty_can_discharge_a_debt_if_satisfaction_is_monotonic_in_its_measure:
  fixes earthly later :: "'e"
    and severity :: "'e \<Rightarrow> nat"
    and canDischarge :: "'e \<Rightarrow> bool"
  assumes "canDischarge earthly"
      "severity earthly \<le> severity later"
      "(\<forall> x y. canDischarge x \<longrightarrow> severity x \<le> severity y \<longrightarrow> canDischarge y)"
  shows "canDischarge later"
  using assms by blast

lemma liability_can_derive_from_a_defiled_cause_without_itself_being_intrinsically_defiled:
  fixes debt fault :: "'e"
    and intrinsicallyDefiled :: "'e \<Rightarrow> bool"
    and causedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "causedBy debt fault"
      "intrinsicallyDefiled fault"
      "\<not> intrinsicallyDefiled debt"
  shows "((\<exists> x. causedBy debt x \<and> intrinsicallyDefiled x)) \<and> \<not> intrinsicallyDefiled debt"
  using assms by blast

lemma fulfillment_excludes_the_outstanding_obligation_to_endure_the_same_due_penalty:
  fixes sentence :: "'e"
    and enduredStillDue outstanding :: "'e \<Rightarrow> bool"
  assumes "enduredStillDue sentence"
      "(\<forall> x. outstanding x \<longrightarrow> \<not> enduredStillDue x)"
  shows "\<not> outstanding sentence"
  using assms by blast

lemma the_same_scriptural_image_can_have_two_referents:
  fixes paulineFire :: "'e"
    and presentTrial futurePenalty :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "signifies paulineFire presentTrial"
      "signifies paulineFire futurePenalty"
      "presentTrial \<noteq> futurePenalty"
  shows "\<not> ((\<forall> x y. signifies paulineFire x \<longrightarrow> signifies paulineFire y \<longrightarrow> x = y))"
  using assms by blast

lemma the_same_duration_follows_if_two_debts_scale_by_the_same_factor_as_two_rates:
  fixes lowRate highRate days :: "nat"
  assumes "lowRate < highRate"
  shows "(lowRate * days) + ((highRate - lowRate) * days) = highRate * days"
  using assms by (simp add: add_mult_distrib[symmetric])

lemma the_parallel_with_the_two_final_states_requires_purgation_to_be_fixed_in_the_same_way:
  fixes purification :: "'e"
    and immovablyRooted equalDurationForAll :: "'e \<Rightarrow> bool"
  assumes "immovablyRooted purification"
      "(\<forall> x. immovablyRooted x \<longrightarrow> equalDurationForAll x)"
  shows "equalDurationForAll purification"
  using assms by blast

lemma pauls_different_combustibles_can_signify_unequal_times_of_purification:
  fixes wood straw :: "'e"
    and firstFault secondFault :: "'f"
    and burnsFor :: "'e \<Rightarrow> nat"
    and purgedFor :: "'f \<Rightarrow> nat"
  assumes "burnsFor straw < burnsFor wood"
      "purgedFor firstFault = burnsFor wood"
      "purgedFor secondFault = burnsFor straw"
  shows "purgedFor secondFault < purgedFor firstFault"
  using assms by simp

lemma inversely_ranked_severity_and_duration_block_a_single_ordering_of_the_two:
  fixes first second :: "'e"
    and severity duration :: "'e \<Rightarrow> nat"
  assumes "severity first < severity second"
      "duration second < duration first"
  shows "\<not> ((\<forall> x y. severity x < severity y \<longrightarrow> duration x \<le> duration y))"
  using assms by (metis not_less)

lemma a_venial_attachment_is_distinguished_from_the_immutable_conditions_of_the_final_states:
  fixes charity mortalFault venialAttachment :: "'e"
    and rootedImmovably :: "'e \<Rightarrow> bool"
  assumes "rootedImmovably charity"
      "rootedImmovably mortalFault"
      "\<not> rootedImmovably venialAttachment"
  shows "venialAttachment \<noteq> charity \<and> venialAttachment \<noteq> mortalFault"
  using assms by metis

end
