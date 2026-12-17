theory Aquinas_SupplementMercyAndItsConditions
  imports Aquinas_SupplementThreatsMembershipAndPerseverance
begin

lemma a_promise_of_mercy_rules_out_everlasting_penalty_only_if_the_promised_mercy_always_entails_total_release:
  fixes gives receivesMercy released :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. gives p \<longrightarrow> receivesMercy p"
    "\<forall> p. receivesMercy p \<longrightarrow> released p"
  shows "\<forall> p. gives p \<longrightarrow> released p"
  using assms by auto

lemma a_judicial_discourse_naming_only_works_of_mercy_is_exhaustive_only_if_every_possible_ground_is_named:
  fixes ground named mercy :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. ground k \<longrightarrow> named k"
    "\<forall> k. named k \<longrightarrow> mercy k"
  shows "\<forall> k. ground k \<longrightarrow> mercy k"
  using assms by auto

lemma the_prayers_parallel_between_forgiving_and_being_forgiven_needs_the_petitioners_own_condition:
  fixes person :: "'person"
    and forgives asks released :: "'person \<Rightarrow> bool"
  assumes "forgives person \<and> asks person"
    "\<forall> p. asks p \<longrightarrow> forgives p \<longrightarrow> released p"
  shows "released person"
  using assms by auto

lemma the_glosss_promise_to_the_pious_applies_to_grave_fault_only_if_the_slip_in_its_wording_has_that_scope:
  fixes caseAtHand :: "'kind"
    and graveSlip namedByGloss eventuallyReleased :: "'kind \<Rightarrow> bool"
  assumes "graveSlip caseAtHand"
    "\<forall> k. graveSlip k \<longrightarrow> namedByGloss k"
    "\<forall> k. namedByGloss k \<longrightarrow> eventuallyReleased k"
  shows "eventuallyReleased caseAtHand"
  using assms by auto

lemma an_outwardly_generous_person_who_still_falls_under_a_pauline_exclusion_refutes_the_unconditional_rule:
  fixes donor :: "'person"
    and gives excludedCondition admitted :: "'person \<Rightarrow> bool"
  assumes "gives donor \<and> excludedCondition donor"
    "\<forall> p. excludedCondition p \<longrightarrow> \<not> admitted p"
  shows "\<not> (\<forall> p. gives p \<longrightarrow> admitted p)"
  using assms by auto

lemma fulfilling_one_part_of_the_law_does_not_entail_fulfilling_all_its_requirements:
  fixes person :: "'person"
    and mercy other complete :: "'person \<Rightarrow> bool"
  assumes "mercy person \<and> \<not> other person"
    "\<forall> p. complete p \<longrightarrow> other p"
  shows "mercy person \<and> \<not> complete person"
  using assms by auto

lemma a_donor_who_gives_part_of_unjust_gains_separates_the_outward_transfer_from_the_condition_ascribed_to_charity:
  fixes donor :: "'person"
    and gives hasCharity attains :: "'person \<Rightarrow> bool"
  assumes "gives donor"
    "\<not> hasCharity donor"
    "\<forall> p. attains p \<longrightarrow> hasCharity p"
  shows "\<not> (\<forall> p. gives p \<longrightarrow> attains p)"
  using external_works_of_mercy_need_not_suffice_without_charity[where donor=donor and givesAlms=gives and hasCharity=hasCharity and attainsLife=attains, OF assms] .

lemma the_earlier_account_of_almsgiving_identifies_the_further_relation_needed_between_mercy_and_charity:
  fixes gift mercy charity :: "'kind"
    and movedBy arisesFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "movedBy gift mercy"
    "arisesFrom mercy charity"
    "\<forall> a v w. movedBy a v \<longrightarrow> arisesFrom v w \<longrightarrow> movedBy a w"
  shows "movedBy gift charity"
  using mercy_mediates_the_reference_of_almsgiving_to_charity[where give=gift and mercy=mercy and charity=charity and movedBy=movedBy and springsFrom=arisesFrom, OF assms] .

lemma partial_mitigation_can_be_received_without_the_complete_release_reserved_for_ordered_mercy:
  fixes donor :: "'person"
    and mitigation orderedMercy completeRelease :: "'person \<Rightarrow> bool"
  assumes "mitigation donor \<and> \<not> orderedMercy donor"
    "\<forall> p. completeRelease p \<longrightarrow> orderedMercy p"
  shows "mitigation donor \<and> \<not> completeRelease donor"
  using assms by auto

lemma selection_of_works_that_obtained_forgiveness_does_not_identify_every_ground_of_judgment:
  fixes other :: "'kind"
    and judicialGround namedInScene :: "'kind \<Rightarrow> bool"
  assumes "judicialGround other \<and> \<not> namedInScene other"
  shows "\<not> (\<forall> k. judicialGround k \<longrightarrow> namedInScene k)"
  using assms by auto

lemma the_promise_to_penitent_petitioners_cannot_be_applied_from_forgiving_others_alone:
  fixes person :: "'person"
    and forgives penitent released :: "'person \<Rightarrow> bool"
  assumes "forgives person \<and> \<not> penitent person"
    "\<forall> p. released p \<longrightarrow> penitent p"
  shows "forgives person \<and> \<not> released person"
  using assms by auto

lemma the_venial_reading_of_the_gloss_leaves_grave_unremitted_fault_outside_its_promise:
  fixes grave :: "'kind"
    and venial withinGloss :: "'kind \<Rightarrow> bool"
  assumes "\<not> venial grave"
    "\<forall> k. withinGloss k \<longrightarrow> venial k"
  shows "\<not> withinGloss grave"
  using assms by auto

end
