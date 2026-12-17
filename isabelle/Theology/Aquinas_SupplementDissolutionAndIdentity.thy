theory Aquinas_SupplementDissolutionAndIdentity
  imports Aquinas_SupplementInstantAndDuration
begin

lemma a_distinction_between_living_and_dead_before_judgment_is_compatible_with_all_being_alive_at_judgment:
  fixes atSigns earlierDead :: "'e"
    and livingBefore livingAtJudgment :: "'e \<Rightarrow> bool"
  assumes "livingBefore atSigns \<and> \<not> livingBefore earlierDead"
      "(\<forall> x. livingAtJudgment x)"
  shows "((\<exists> x. livingBefore x \<and> livingAtJudgment x)) \<and> ((\<exists> x. \<not> livingBefore x \<and> livingAtJudgment x))"
  using assms by blast

lemma a_common_wish_conditional_on_possibility_does_not_ensure_that_someone_actually_obtains_its_object:
  fixes person :: "'e"
    and wishes obtainsOutcome :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. wishes x)"
      "(\<forall> x. \<not> obtainsOutcome x)"
  shows "wishes person \<and> \<not> ((\<exists> x. obtainsOutcome x))"
  using assms by blast

lemma from_an_answered_petition_for_release_one_cannot_infer_that_the_petitioner_never_contracted_the_debt:
  fixes debtor :: "'e"
    and incurred released :: "'e \<Rightarrow> bool"
  assumes "incurred debtor \<and> released debtor"
  shows "\<not> ((\<forall> x. released x \<longrightarrow> \<not> incurred x))"
  using assms by blast

lemma the_shortest_route_is_required_only_if_shortness_controls_the_comparison_of_fitness_for_the_end:
  fixes short long :: "'e"
    and lengthOf fitness :: "'e \<Rightarrow> nat"
  assumes "lengthOf short < lengthOf long"
      "fitness short < fitness long"
  shows "\<not> ((\<forall> x y. lengthOf x < lengthOf y \<longrightarrow> fitness y \<le> fitness x))"
  proof
    assume h: "\<forall>x y. lengthOf x < lengthOf y \<longrightarrow> fitness y \<le> fitness x"
    have "fitness long \<le> fitness short" using h assms(1) by blast
    with assms(2) show False by arith
  qed

lemma the_seed_analogy_supplies_a_prior_death_if_its_condition_is_taken_to_extend_to_bodily_rising:
  fixes person :: "'e"
    and rises previouslyDied :: "'e \<Rightarrow> bool"
  assumes "rises person"
      "(\<forall> x. rises x \<longrightarrow> previouslyDied x)"
  shows "previouslyDied person"
  using assms by blast

lemma universal_vivification_and_the_asserted_adam_christ_correspondence_give_universal_prior_death:
  fixes madeAlive died :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. madeAlive x)"
      "(\<forall> x. madeAlive x \<longrightarrow> died x)"
  shows "(\<forall> x. died x)"
  using assms by blast

lemma universal_prior_death_follows_on_the_proper_rising_reading_and_the_continuing_reliance_of_present_life_on_a_ceasing_source:
  fixes inGeneralRising properlyRises fallsBefore livesPresently mustLeavePresent :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. inGeneralRising x \<longrightarrow> properlyRises x \<and> livesPresently x)"
      "(\<forall> x. properlyRises x \<longrightarrow> fallsBefore x)"
      "(\<forall> x. livesPresently x \<longrightarrow> mustLeavePresent x)"
  shows "(\<forall> x. inGeneralRising x \<longrightarrow> fallsBefore x \<and> mustLeavePresent x)"
  using assms by blast

lemma the_same_person_can_be_living_at_the_appearance_of_signs_dead_in_an_intermediate_interval_and_living_at_judgment:
  fixes signs death rising verdict :: "nat"
  assumes "signs < death \<and> death < rising \<and> rising \<le> verdict"
  shows "signs < rising \<and> death < verdict"
  using assms by arith

lemma conditional_desire_can_remain_unsatisfied_if_its_condition_is_absent:
  fixes possible realized :: "bool"
  assumes "possible \<longrightarrow> realized"
      "\<not> realized"
  shows "\<not> possible"
  using assms by blast

lemma the_remission_of_a_penalty_need_not_entail_absence_of_prior_liability_to_that_penalty:
  fixes forgiven :: "'e"
    and liable punished :: "'e \<Rightarrow> bool"
  assumes "liable forgiven \<and> \<not> punished forgiven"
  shows "\<not> ((\<forall> x. \<not> punished x \<longrightarrow> \<not> liable x))"
  using assms by blast

lemma a_shorter_option_can_be_rejected_when_it_is_less_suitable_for_the_end:
  fixes shortFit longFit :: "nat"
  assumes "shortFit < longFit"
  shows "\<not> longFit \<le> shortFit"
  using assms by arith

lemma the_exemplar_of_the_end_need_not_share_the_starting_condition_of_all_who_follow_it:
  fixes christ other :: "'e"
    and incorruptStart restored :: "'e \<Rightarrow> bool"
  assumes "incorruptStart christ \<and> restored christ"
      "\<not> incorruptStart other \<and> restored other"
  shows "((\<exists> x. incorruptStart x \<and> restored x)) \<and> \<not> ((\<forall> x. restored x \<longrightarrow> incorruptStart x))"
  using assms by blast

lemma ashes_in_the_restricted_sense_of_cremated_matter_cannot_describe_every_body_when_some_bodies_were_not_cremated:
  fixes unburnt :: "'e"
    and ashes cremated :: "'e \<Rightarrow> bool"
  assumes "\<not> cremated unburnt"
      "(\<forall> x. ashes x \<longrightarrow> cremated x)"
  shows "\<not> ((\<forall> x. ashes x))"
  using assms by blast

lemma a_minimum_delay_to_disintegration_would_exclude_an_earlier_restoration_if_it_were_uniform_across_all_cases:
  fixes usual earliest :: "nat"
  assumes "earliest < usual"
  shows "\<not> usual \<le> earliest"
  using assms by arith

lemma a_rule_associating_one_end_with_each_origin_is_incompatible_with_two_different_ends_from_a_common_origin:
  fixes just unjust :: "'e"
    and origin destination :: "'e \<Rightarrow> nat"
  assumes "origin just = origin unjust"
      "destination just \<noteq> destination unjust"
  shows "\<not> ((\<forall> x y. origin x = origin y \<longrightarrow> destination x = destination y))"
  using assms by blast

lemma a_universal_return_to_earth_follows_only_for_the_population_to_which_the_given_genesis_sentence_is_applied:
  fixes counted hasOriginalDebt returnsToEarth :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. counted x \<longrightarrow> hasOriginalDebt x)"
      "(\<forall> x. hasOriginalDebt x \<longrightarrow> returnsToEarth x)"
  shows "(\<forall> x. counted x \<longrightarrow> returnsToEarth x)"
  using assms by blast

lemma removal_of_every_body_part_outside_the_required_integrity_presupposes_dissolution_only_under_the_stated_condition_on_removal:
  fixes body :: "'e"
    and containsExtraneous purged dissolves :: "'e \<Rightarrow> bool"
  assumes "containsExtraneous body"
      "(\<forall> x. containsExtraneous x \<longrightarrow> purged x)"
      "(\<forall> x. purged x \<longrightarrow> dissolves x)"
  shows "dissolves body"
  using assms by blast

lemma the_common_rule_about_prior_dissolution_leaves_logical_room_for_a_special_privilege:
  fixes participant privileged reformed dissolved :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. participant x \<longrightarrow> \<not> privileged x \<longrightarrow> reformed x)"
      "(\<forall> x. reformed x \<longrightarrow> dissolved x)"
  shows "(\<forall> x. participant x \<longrightarrow> \<not> privileged x \<longrightarrow> dissolved x)"
  using assms by blast

lemma matching_a_goal_is_compatible_with_unequal_initial_states:
  fixes exemplar follower :: "'e"
    and start finish :: "'e \<Rightarrow> nat"
  assumes "finish exemplar = finish follower"
      "start exemplar \<noteq> start follower"
  shows "\<not> ((\<forall> x y. finish x = finish y \<longrightarrow> start x = start y))"
  using assms by blast

lemma all_mortal_remains_can_fall_under_the_broader_use_of_ashes_while_only_some_are_products_of_cremation:
  fixes unburnt :: "'e"
    and remains burned namedAshes :: "'e \<Rightarrow> bool"
  assumes "remains unburnt \<and> \<not> burned unburnt"
      "(\<forall> x. remains x \<longrightarrow> namedAshes x)"
  shows "(\<exists> x. namedAshes x \<and> \<not> burned x)"
  using assms by blast

lemma an_extraordinary_case_of_rapid_dissolution_invalidates_a_universal_delay_taken_from_ordinary_decomposition:
  fixes finalCase :: "'e"
    and dissolves delayed :: "'e \<Rightarrow> bool"
  assumes "dissolves finalCase \<and> \<not> delayed finalCase"
  shows "\<not> ((\<forall> x. dissolves x \<longrightarrow> delayed x))"
  using assms by blast

lemma two_changes_can_have_one_initial_colour_and_different_final_colours:
  fixes pale white :: "'e"
    and origin destination :: "'e \<Rightarrow> nat"
  assumes "origin pale = origin white"
      "destination pale \<noteq> destination white"
  shows "((\<exists> x y. origin x = origin y \<and> destination x \<noteq> destination y))"
  using assms by blast

lemma the_choice_of_particular_material_requires_an_intrinsic_tendency_only_if_no_external_rule_can_select_it:
  fixes original replacement :: "'e"
    and selected intrinsic :: "'e \<Rightarrow> bool"
  assumes "selected original \<and> \<not> selected replacement"
      "(\<forall> x. selected x \<longrightarrow> intrinsic x)"
  shows "intrinsic original \<and> \<not> selected replacement"
  using assms by blast

lemma a_tendency_preserved_on_the_souls_side_transfers_to_the_materials_only_if_both_sides_retain_the_relevant_nature:
  fixes soul dust :: "'e"
    and sameNature inclined :: "'e \<Rightarrow> bool"
  assumes "sameNature soul \<and> inclined soul"
      "\<not> sameNature dust"
  shows "\<not> ((\<forall> x y. sameNature x \<longrightarrow> inclined x \<longrightarrow> sameNature y))"
  using assms by blast

lemma ascribing_a_persons_prior_vices_to_dust_does_not_entail_that_an_inanimate_subject_currently_has_a_vice:
  fixes dust :: "'e"
    and associated bearsVice :: "'e \<Rightarrow> bool"
  assumes "associated dust \<and> \<not> bearsVice dust"
  shows "\<not> ((\<forall> x. associated x \<longrightarrow> bearsVice x))"
  using assms by blast

lemma homogeneity_excludes_a_distinctive_tendency_in_a_part_if_its_homogeneous_comparator_has_none:
  fixes original other :: "'e"
    and likeInNature :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and tends :: "'e \<Rightarrow> bool"
  assumes "likeInNature original other"
      "(\<forall> x y. likeInNature x y \<longrightarrow> (tends x \<longleftrightarrow> tends y))"
      "\<not> tends other"
  shows "\<not> tends original"
  using assms by blast

lemma the_articles_correspondence_rule_and_absence_of_any_natural_agent_exclude_a_natural_inclination_toward_reunion:
  fixes dust :: "'e"
    and inclination :: "'e \<Rightarrow> bool"
    and naturallyReunites :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. inclination x \<longrightarrow> (\<exists> a. naturallyReunites a x))"
      "(\<forall> a. \<not> naturallyReunites a dust)"
  shows "\<not> inclination dust"
  using assms by blast

lemma two_homogeneous_portions_can_differ_in_providential_assignment_while_sharing_the_same_absence_of_an_intrinsic_individual_mark:
  fixes prior other :: "'e"
    and assigned naturalMark :: "'e \<Rightarrow> bool"
  assumes "assigned prior \<and> \<not> assigned other"
      "naturalMark prior \<longleftrightarrow> naturalMark other"
      "\<not> naturalMark other"
  shows "(assigned prior \<and> \<not> naturalMark prior) \<and> \<not> ((\<forall> x y. (naturalMark x \<longleftrightarrow> naturalMark y) \<longrightarrow> (assigned x \<longleftrightarrow> assigned y)))"
  using assms by blast

lemma the_persistence_of_the_souls_nature_and_the_change_of_the_bodys_nature_make_the_cases_asymmetrical:
  fixes soul remains :: "'e"
    and retains :: "'e \<Rightarrow> bool"
  assumes "retains soul \<and> \<not> retains remains"
  shows "soul \<noteq> remains \<and> \<not> ((\<forall> x. retains x))"
  using assms by auto

lemma material_prospectively_assigned_to_reconstitution_for_judgment_need_not_itself_be_the_subject_of_a_vice:
  fixes dust :: "'e"
    and appointed culpable :: "'e \<Rightarrow> bool"
  assumes "appointed dust"
      "\<not> culpable dust"
  shows "(\<exists> x. appointed x \<and> \<not> culpable x)"
  using assms by blast

end
