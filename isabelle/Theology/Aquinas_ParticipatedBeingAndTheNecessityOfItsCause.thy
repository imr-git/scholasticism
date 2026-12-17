theory Aquinas_ParticipatedBeingAndTheNecessityOfItsCause
  imports Aquinas_TheSourceOfAPersonAndTheSourceOfTheMissionsEffect
begin

lemma possibility_of_existence_without_a_cause_requires_more_than_conceiving_a_subject_without_mentioning_its_cause:
  fixes whiteness causedness :: "'kind"
    and omitted separable :: "'kind \<Rightarrow> bool"
  assumes "omitted whiteness \<and> omitted causedness"
    "separable whiteness"
  shows "((\<forall> f. omitted f \<longrightarrow> separable f) \<longrightarrow> separable causedness) \<and> (\<not> separable causedness \<longrightarrow> \<not> (\<forall> f. omitted f \<longrightarrow> separable f)) \<and> separable whiteness"
  using assms by blast

lemma the_existence_of_a_necessary_creature_refutes_universal_causation_only_if_every_caused_thing_can_fail_to_be:
  fixes necessaryThing :: "'kind"
    and existsNecessarily canFail caused :: "'kind \<Rightarrow> bool"
  assumes "existsNecessarily necessaryThing"
    "\<forall> x. existsNecessarily x \<longrightarrow> \<not> canFail x"
    "\<forall> x. caused x \<longrightarrow> canFail x"
  shows "(existsNecessarily necessaryThing \<and> \<not> caused necessaryThing) \<and> \<not> (\<forall> x. caused x)"
  using assms by blast

lemma an_agent_can_be_excluded_by_its_absence_from_a_mathematical_proof_only_if_every_cause_must_enter_that_proof:
  fixes magnitude :: "'kind"
    and hasAgent proofUsesAgent :: "'kind \<Rightarrow> bool"
  assumes "\<not> proofUsesAgent magnitude"
    "\<forall> x. hasAgent x \<longrightarrow> proofUsesAgent x"
  shows "\<not> hasAgent magnitude \<and> \<not> (\<forall> x. hasAgent x)"
  using assms by blast

lemma universal_derivation_in_romans_includes_every_created_good_without_treating_a_defect_as_an_additional_thing:
  fixes action defect :: "'kind"
    and positive fromGod merePrivation :: "'kind \<Rightarrow> bool"
  assumes "positive action"
    "merePrivation defect"
    "\<forall> x. merePrivation x \<longrightarrow> \<not> positive x"
    "\<forall> x. positive x \<longrightarrow> fromGod x"
  shows "(fromGod action \<and> \<not> positive defect) \<and> \<not> (\<forall> x. merePrivation x \<longrightarrow> positive x)"
  using assms by blast

lemma multiplication_through_receivers_precludes_two_distinct_subsistent_instances_of_being:
  fixes god :: "'kind"
    and subsists :: "'kind \<Rightarrow> bool"
    and receives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "subsists god"
    "\<forall> x r. subsists x \<longrightarrow> \<not> receives r x"
    "\<forall> x y. subsists x \<longrightarrow> subsists y \<longrightarrow> x \<noteq> y \<longrightarrow> (\<exists> r. receives r x \<or> receives r y)"
  shows "(\<forall> x. subsists x \<longrightarrow> x = god) \<and> \<not> (\<exists> x y. subsists x \<and> subsists y \<and> x \<noteq> y)"
  using assms by blast

lemma a_received_instance_cannot_be_the_unreceived_source_even_when_both_fall_under_the_name_of_being:
  fixes god creature recipient :: "'kind"
    and isBeing limited :: "'kind \<Rightarrow> bool"
    and receives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "isBeing god \<and> isBeing creature"
    "\<forall> k. \<not> receives k god"
    "receives recipient creature"
    "\<forall> k. limited k \<longrightarrow> (\<exists> r. receives r k)"
  shows "(god \<noteq> creature \<and> \<not> limited god) \<and> (isBeing god \<and> isBeing creature)"
  using unreceived_being_is_distinguishable_from_every_received_instance_without_a_further_recipient[where god=god and other=creature and recipient=recipient and receives=receives and limited=limited, OF assms(2,3,4)] assms(1) by blast

lemma the_unique_subsistent_source_causes_each_participant_by_the_principle_of_received_perfection:
  fixes god :: "'kind"
    and subsists participates :: "'kind \<Rightarrow> bool"
    and receives derives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "subsists god"
    "\<forall> x r. subsists x \<longrightarrow> \<not> receives r x"
    "\<forall> x y. subsists x \<longrightarrow> subsists y \<longrightarrow> x \<noteq> y \<longrightarrow> (\<exists> r. receives r x \<or> receives r y)"
    "\<forall> x. subsists x \<or> participates x"
    "\<forall> x. participates x \<longrightarrow> derives x god"
  shows "(\<forall> x. x \<noteq> god \<longrightarrow> participates x \<and> derives x god) \<and> (\<forall> x. subsists x \<longrightarrow> x = god)"
  proof -
  have uniq: "\<forall>x. subsists x \<longrightarrow> x = god" using multiplication_through_receivers_precludes_two_distinct_subsistent_instances_of_being[where god=god and subsists=subsists and receives=receives, OF assms(1,2,3)] by blast
  have first: "\<forall>x. x \<noteq> god \<longrightarrow> derives x god" using participated_existence_has_a_first_source[where god=god and subsistent=subsists and participated=participates and derives=derives, OF uniq assms(4,5)] .
  show ?thesis using uniq first assms(4) by blast
qed

lemma the_maximum_in_an_order_is_explanatory_only_with_a_causal_premise_about_the_other_members:
  fixes fire iron :: "'kind"
    and degree :: "'kind \<Rightarrow> nat"
    and heats :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "degree iron < degree fire"
    "heats fire iron"
  shows "(fire \<noteq> iron \<and> heats fire iron) \<and> (\<exists>relation. \<not> relation fire iron)"
  using assms by (auto intro!: exI[where x="\<lambda>_ _. False"])

lemma what_follows_from_a_received_mode_of_being_need_not_enter_the_definition_of_being_as_such:
  fixes god creature :: "'kind"
    and being participates caused :: "'kind \<Rightarrow> bool"
  assumes "being god \<and> \<not> caused god"
    "being creature \<and> participates creature"
    "\<forall> x. participates x \<longrightarrow> caused x"
  shows "(being creature \<and> caused creature) \<and> \<not> (\<forall> x. being x \<longrightarrow> caused x)"
  using assms by blast

lemma necessary_premises_can_explain_a_necessary_conclusion_even_where_both_hold_in_every_case:
  fixes premise conclusion :: "'kind"
    and holds :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and demonstrates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> w. holds premise w"
    "\<forall> w. holds premise w \<longrightarrow> holds conclusion w"
    "demonstrates premise conclusion"
  shows "((\<forall> w. holds conclusion w) \<and> demonstrates premise conclusion) \<and> \<not> (\<forall> p q. demonstrates p q \<longrightarrow> (\<exists> w. \<not> holds q w))"
  using assms by blast

lemma the_conditional_about_an_absent_cause_can_hold_even_when_neither_cause_nor_effect_can_be_absent:
  fixes cause effect :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. cause w"
    "\<forall> w. effect w"
  shows "(\<forall> w. \<not> cause w \<longrightarrow> \<not> effect w) \<and> \<not> (\<exists> w. \<not> cause w \<or> \<not> effect w)"
  using assms by blast

lemma abstraction_in_mathematical_demonstration_is_compatible_with_dependence_in_the_existence_of_its_subject:
  fixes magnitude :: "'kind"
    and separatedInThought separateInBeing dependsOnAgent proofUsesAgent :: "'kind \<Rightarrow> bool"
  assumes "separatedInThought magnitude \<and> \<not> separateInBeing magnitude"
    "dependsOnAgent magnitude"
    "\<forall> x. separatedInThought x \<longrightarrow> \<not> proofUsesAgent x"
  shows "(dependsOnAgent magnitude \<and> \<not> proofUsesAgent magnitude) \<and> \<not> (\<forall> x. separatedInThought x \<longrightarrow> separateInBeing x)"
  using assms by blast

lemma the_geometric_mean_of_four_and_nine_gives_the_equal_area_by_a_numerical_demonstration:
  shows "(6::nat) * 6 = 4 * 9 \<and> (6::nat) * 6 = 36 \<and> (4::nat) * 9 = 36"
  by simp

end
