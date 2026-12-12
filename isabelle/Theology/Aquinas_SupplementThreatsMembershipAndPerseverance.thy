theory Aquinas_SupplementThreatsMembershipAndPerseverance
  imports Aquinas_SupplementDurationIntensityAndRestoration Degrees_Of_Prophecy Lombard_Eucharistic_Signs_And_Participation_Arguments
begin

lemma the_reading_of_genesis_reaches_every_individual_only_if_the_temporal_limit_is_distributed_to_each_person:
  fixes human endsAnger endsPenalty :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. human k \<longrightarrow> endsAnger k"
    "\<forall> k. endsAnger k \<longrightarrow> endsPenalty k"
  shows "\<forall> k. human k \<longrightarrow> endsPenalty k"
  using assms by auto

lemma the_argument_from_intercession_to_release_needs_a_future_petition_in_addition_to_its_efficacy:
  fixes presentCharity futurePetition release :: "bool"
  assumes "presentCharity"
    "presentCharity \<longrightarrow> futurePetition"
    "futurePetition \<longrightarrow> release"
  shows "release"
  using assms by auto

lemma a_true_threat_can_be_conditional_without_becoming_an_unconditional_forecast:
  shows "\<exists>ruin :: bool \<Rightarrow> bool. (\<forall>persists. persists \<longrightarrow> ruin persists) \<and> \<not> (\<forall>persists. ruin persists)"
  using a_true_conditional_warning_need_not_be_an_unconditional_forecast .

lemma reading_the_psalms_question_as_a_universal_denial_of_everlasting_anger_requires_a_correspondence_with_all_penalty:
  fixes perpetualAnger perpetualPenalty :: "bool"
  assumes "\<not> perpetualAnger"
    "perpetualPenalty \<longrightarrow> perpetualAnger"
  shows "\<not> perpetualPenalty"
  using assms by auto

lemma an_if_clause_about_all_human_souls_does_not_independently_assert_that_its_antecedent_occurs:
  fixes humanRest excludedRest :: "bool"
  assumes "humanRest \<longrightarrow> \<not> excludedRest"
    "\<not> humanRest"
  shows "(humanRest \<longrightarrow> \<not> excludedRest) \<and> \<not> humanRest"
  using assms by auto

lemma the_parallel_terms_in_matthew_transfer_permanence_only_on_a_common_temporal_reading:
  fixes lifeEnds penaltyEnds :: "bool"
  assumes "penaltyEnds \<longrightarrow> lifeEnds"
    "\<not> lifeEnds"
  shows "\<not> penaltyEnds"
  using assms by auto

lemma damascenes_comparison_yields_irreparability_for_a_human_only_if_death_shares_the_relevant_fixity_of_the_angelic_fall:
  fixes human :: "'person"
    and terminal fixed restored :: "'person \<Rightarrow> bool"
  assumes "terminal human"
    "\<forall> p. terminal p \<longrightarrow> fixed p"
    "\<forall> p. fixed p \<longrightarrow> \<not> restored p"
  shows "\<not> restored human"
  using assms by auto

lemma the_objection_to_universal_human_release_uses_an_instance_dying_without_charity_and_the_stipulated_fixity:
  fixes human :: "'person"
    and diesWithoutCharity fixed released :: "'person \<Rightarrow> bool"
  assumes "diesWithoutCharity human"
    "\<forall> p. diesWithoutCharity p \<longrightarrow> fixed p"
    "\<forall> p. fixed p \<longrightarrow> \<not> released p"
  shows "\<not> (\<forall> p. released p)"
  using the_analogy_with_the_angelic_fall_depends_on_a_shared_fixity_of_choice[where person=human and diesWithoutCharity=diesWithoutCharity and fixedInAversion=fixed and finallyReleased=released, OF assms] by blast

lemma a_reconciliation_made_available_to_the_human_kind_does_not_identically_describe_every_members_response:
  fixes person :: "'person"
    and offered participates reconciled :: "'person \<Rightarrow> bool"
  assumes "offered person"
    "\<not> participates person"
    "\<forall> p. reconciled p \<longrightarrow> participates p"
  shows "offered person \<and> \<not> reconciled person"
  using assms by auto

lemma prayer_for_conversion_depends_on_the_continuing_possibility_of_its_object:
  fixes finalCase :: "'kind"
    and canConvert petition :: "'kind \<Rightarrow> bool"
  assumes "\<not> canConvert finalCase"
    "\<forall> k. petition k \<longrightarrow> canConvert k"
  shows "\<not> petition finalCase"
  using assms by auto

lemma one_city_can_remain_in_its_buildings_while_its_previous_moral_order_is_overturned:
  fixes walls practices :: "'kind"
    and preserved :: "'kind \<Rightarrow> bool"
  assumes "preserved walls \<and> \<not> preserved practices"
  shows "walls \<noteq> practices \<and> \<not> (\<forall> k. preserved k)"
  using assms by auto

lemma mercy_during_an_existing_penalty_can_lessen_its_measure_without_ending_it:
  fixes penalty :: "nat \<Rightarrow> nat"
    and desert :: "nat"
  assumes "\<forall> t. 0 < penalty t"
    "\<forall> t. penalty t < desert"
  shows "(\<forall> t. penalty t < desert) \<and> \<not> (\<exists> t. penalty t = 0)"
  using a_penalty_below_desert_at_every_stage_need_not_ever_reach_zero[where penalty=penalty and desert=desert, OF assms] .

lemma an_impossible_antecedent_cannot_supply_a_conclusion_that_a_prophetic_figure_was_asserted_to_occur:
  fixes supposition consequent :: "bool"
  assumes "\<not> supposition"
  shows "supposition \<longrightarrow> consequent"
  using assms by auto

lemma a_promise_to_those_who_believe_and_are_baptized_extends_to_all_christians_only_under_the_stated_membership_criterion:
  fixes christian believes baptized saved :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. christian p \<longrightarrow> believes p \<and> baptized p"
    "\<forall> p. believes p \<longrightarrow> baptized p \<longrightarrow> saved p"
  shows "\<forall> p. christian p \<longrightarrow> saved p"
  using assms by auto

lemma johns_promise_extends_to_all_who_receive_the_rite_only_if_the_promised_mode_is_the_outward_receiving:
  fixes receives shares life :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. receives p \<longrightarrow> shares p"
    "\<forall> p. shares p \<longrightarrow> life p"
  shows "\<forall> p. receives p \<longrightarrow> life p"
  using assms by auto

lemma pauls_image_of_a_surviving_builder_requires_a_definition_of_the_foundation_that_remains:
  fixes onceBelieved foundation saved :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. onceBelieved p \<longrightarrow> foundation p"
    "\<forall> p. foundation p \<longrightarrow> saved p"
  shows "\<forall> p. onceBelieved p \<longrightarrow> saved p"
  using assms by auto

lemma a_christian_falling_under_the_pauline_exclusion_is_a_counterexample_to_immunity_by_name_alone:
  fixes person :: "'person"
    and christian unjust admitted :: "'person \<Rightarrow> bool"
  assumes "christian person \<and> unjust person"
    "\<forall> p. unjust p \<longrightarrow> \<not> admitted p"
  shows "\<not> (\<forall> p. christian p \<longrightarrow> admitted p)"
  using assms by auto

lemma the_comparison_in_second_peter_requires_a_rule_relating_worse_condition_to_the_proposed_exemption:
  fixes unacquainted abandoned :: "nat"
    and exempt :: "nat \<Rightarrow> bool"
  assumes "unacquainted < abandoned"
    "\<not> exempt unacquainted"
    "\<forall> x y. x < y \<longrightarrow> exempt y \<longrightarrow> exempt x"
  shows "\<not> exempt abandoned"
  using assms by auto

lemma three_ever_narrower_membership_tests_have_distinct_counterexamples:
  fixes first second third :: "'person"
    and receives believedProfession continues charity :: "'person \<Rightarrow> bool"
  assumes "receives first \<and> \<not> believedProfession first"
    "believedProfession second \<and> \<not> continues second"
    "continues third \<and> \<not> charity third"
  shows "\<not> (\<forall> p. receives p \<longrightarrow> believedProfession p) \<and> \<not> (\<forall> p. believedProfession p \<longrightarrow> continues p) \<and> \<not> (\<forall> p. continues p \<longrightarrow> charity p)"
  using assms by auto

lemma interpreting_saving_faith_as_formed_by_charity_blocks_the_inference_from_profession_alone:
  fixes believer :: "'person"
    and professes loves immune :: "'person \<Rightarrow> bool"
  assumes "professes believer"
    "\<not> loves believer"
    "\<forall> p. immune p \<longrightarrow> loves p"
  shows "professes believer \<and> \<not> immune believer"
  using profession_of_faith_does_not_supply_a_missing_condition_of_charity[where person=believer and professesFaith=professes and charity=loves and immunityFromFinalLoss=immune, OF assms] .

lemma lombards_distinction_between_the_contained_body_and_the_signified_union_limits_the_scope_of_the_eucharistic_promise:
  fixes body unity :: "'kind"
    and signifies contains receives :: "'kind \<Rightarrow> bool"
  assumes "signifies body"
    "contains body"
    "signifies unity"
    "\<not> contains unity"
    "\<forall> k. contains k \<longrightarrow> receives k"
    "\<not> receives unity"
  shows "(receives body \<and> body \<noteq> unity) \<and> \<not> (\<forall> k. signifies k \<longrightarrow> receives k)"
  using an_unworthy_communicant_can_receive_the_contained_body_while_lacking_the_signified_union[where body=body and unity=unity and signifies=signifies and contains=contains and receives=receives, OF assms] .

lemma retaining_the_foundation_can_coexist_with_a_purifying_loss_of_what_was_built:
  fixes foundation lesserFault loss saved :: "bool"
  assumes "foundation \<and> lesserFault"
    "lesserFault \<longrightarrow> loss"
    "foundation \<longrightarrow> saved"
  shows "loss \<and> saved"
  using assms by auto

end
