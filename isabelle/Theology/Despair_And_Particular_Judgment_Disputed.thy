theory Despair_And_Particular_Judgment_Disputed
  imports Reverence_And_Poverty_Of_Spirit_Disputed Hope_Despair
begin

lemma augustines_formula_excludes_despair_only_if_every_turning_to_a_changeable_good_must_be_an_immediate_aim:
  fixes immediatelySeeksMutableGood mortalFault :: "'a \<Rightarrow> bool"
    and despair :: "'a"
  assumes "\<not> immediatelySeeksMutableGood despair"
    "\<forall> a. mortalFault a \<longrightarrow> immediatelySeeksMutableGood a"
  shows "\<not> mortalFault despair"
  using assms by blast

lemma treating_an_occasion_as_a_good_roots_proper_effect_would_exclude_a_wrong_result:
  fixes occasionedByGood directlyFromVirtue wrong :: "'a \<Rightarrow> bool"
    and despair :: "'a"
  assumes "occasionedByGood despair"
    "\<forall> a. occasionedByGood a \<longrightarrow> directlyFromVirtue a"
    "\<forall> a. directlyFromVirtue a \<longrightarrow> \<not> wrong a"
  shows "\<not> wrong despair"
  using assms by blast

lemma an_argument_from_the_damned_to_a_pilgrim_requires_invariance_of_imputability_across_states:
  fixes failureImputable :: "'s \<Rightarrow> bool"
    and finalState way :: "'s"
  assumes "\<not> failureImputable finalState"
    "failureImputable way \<longrightarrow> failureImputable finalState"
  shows "\<not> failureImputable way"
  using assms by blast

lemma the_ephesians_passage_presents_despair_as_a_step_toward_other_faults:
  fixes despairs :: "'p \<Rightarrow> bool"
    and leadsToWrong :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person :: "'p"
    and subsequentAct :: "'a"
  assumes "despairs person"
    "leadsToWrong person subsequentAct"
  shows "\<exists> p. despairs p \<and> (\<exists> a. leadsToWrong p a)"
  using assms by blast

lemma an_aversion_can_be_primary_while_a_turning_to_a_mutable_good_follows_from_it:
  fixes turnsFromImmutable turnsToMutable primarilySeeksMutable :: "'a \<Rightarrow> bool"
    and despair :: "'a"
  assumes "turnsFromImmutable despair"
    "\<forall> a. turnsFromImmutable a \<longrightarrow> turnsToMutable a"
    "\<not> primarilySeeksMutable despair"
  shows "\<exists> a. turnsToMutable a \<and> \<not> primarilySeeksMutable a"
  using assms by blast

lemma pride_taken_in_a_good_deed_can_be_occasioned_by_it_without_being_its_virtuous_effect:
  fixes occasionedByGood properActOfVirtue wrong :: "'a \<Rightarrow> bool"
    and pride :: "'a"
  assumes "occasionedByGood pride"
    "wrong pride"
    "\<forall> a. properActOfVirtue a \<longrightarrow> \<not> wrong a"
  shows "\<not> (\<forall> a. occasionedByGood a \<longrightarrow> properActOfVirtue a)"
  using assms by blast

lemma the_absence_of_hope_for_an_unattainable_good_falls_outside_the_imputability_argued_here:
  fixes attainable culpablyAbandoned :: "'g \<Rightarrow> bool"
    and outcome :: "'g"
  assumes "\<not> attainable outcome"
    "\<forall> g. culpablyAbandoned g \<longrightarrow> attainable g"
  shows "\<not> culpablyAbandoned outcome"
  using assms by blast

lemma the_inference_from_preserved_faith_assumes_that_the_prior_cause_is_sufficient_by_itself:
  fixes faith hope despair :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. faith p \<longrightarrow> hope p"
    "\<forall> p. despair p \<longrightarrow> \<not> hope p"
  shows "\<forall> p. despair p \<longrightarrow> \<not> faith p"
  using assms by blast

lemma the_genesis_objection_needs_to_read_a_personal_judgment_as_denial_of_infinite_mercy:
  fixes despair judgesOwnFaultTooGreat deniesInfiniteMercy :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. despair p \<longrightarrow> judgesOwnFaultTooGreat p"
    "\<forall> p. judgesOwnFaultTooGreat p \<longrightarrow> deniesInfiniteMercy p"
  shows "\<forall> p. despair p \<longrightarrow> deniesInfiniteMercy p"
  using assms by blast

lemma the_novatian_objection_depends_on_attributing_a_general_denial_to_every_person_who_despairs:
  fixes despairs deniesPostbaptismalRemission rejectsArticle :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. despairs p \<longrightarrow> deniesPostbaptismalRemission p"
    "\<forall> p. deniesPostbaptismalRemission p \<longrightarrow> rejectsArticle p"
  shows "\<forall> p. despairs p \<longrightarrow> rejectsArticle p"
  using assms by blast

lemma the_priority_of_faith_is_consistent_with_a_case_of_faith_remaining_after_hope_fails:
  fixes faith hope :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "faith person"
    "\<not> hope person"
  shows "\<not> (\<forall> p. faith p \<longrightarrow> hope p)"
  using assms by blast

lemma the_failure_of_a_second_condition_can_prevent_hope_while_its_first_condition_persists:
  fixes universalAssent favorableParticularJudgment hopes :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "universalAssent person"
    "\<not> favorableParticularJudgment person"
    "\<forall> p. hopes p \<longrightarrow> favorableParticularJudgment p"
  shows "universalAssent person \<and> \<not> hopes person"
  using assms by blast

lemma an_erroneous_personal_estimate_does_not_entail_denial_of_a_universal_profession_of_mercy:
  fixes professesMercy hopesForOwnRemission :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "professesMercy person"
    "\<not> hopesForOwnRemission person"
  shows "\<not> (\<forall> p. professesMercy p \<longrightarrow> hopesForOwnRemission p)"
  using assms by (rule a_universal_profession_can_survive_a_mistaken_personal_estimate)

lemma the_novatian_universal_negation_is_refuted_by_one_accepted_case_of_remission:
  fixes postbaptismalSin acceptsPossibleRemission :: "'p \<Rightarrow> bool"
    and other :: "'p"
  assumes "postbaptismalSin other"
    "acceptsPossibleRemission other"
  shows "\<not> (\<forall> p. postbaptismalSin p \<longrightarrow> \<not> acceptsPossibleRemission p)"
  using assms by blast

lemma the_foundational_ranking_of_unbelief_excludes_despair_from_that_first_place_if_the_ranking_is_strict:
  fixes rankedAbove :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and greatest :: "'f \<Rightarrow> bool"
    and unbelief despair :: "'f"
  assumes "rankedAbove unbelief despair"
    "\<forall> x. greatest x \<longrightarrow> (\<forall> y. \<not> rankedAbove y x)"
  shows "\<not> greatest despair"
  using assms by blast

lemma pauls_order_of_charity_above_hope_yields_a_ranking_of_opposed_faults_under_the_objectors_rule:
  fixes higherGood :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and contrary :: "'g \<Rightarrow> 'f"
    and charity hope :: "'g"
    and hatred despair :: "'f"
  assumes "higherGood charity hope"
    "contrary charity = hatred"
    "contrary hope = despair"
    "\<forall> g h. higherGood g h \<longrightarrow> graver (contrary g) (contrary h)"
  shows "graver hatred despair"
  using assms by metis

lemma counting_two_disorders_in_one_fault_ranks_it_above_despair_only_if_gravity_tracks_that_count:
  fixes extraDisorderedTurning :: "'f \<Rightarrow> bool"
    and graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and other despair :: "'f"
  assumes "extraDisorderedTurning other"
    "\<not> extraDisorderedTurning despair"
    "\<forall> x y. extraDisorderedTurning x \<longrightarrow> \<not> extraDisorderedTurning y \<longrightarrow> graver x y"
  shows "graver other despair"
  using assms by blast

lemma the_two_jeremiah_passages_together_support_an_order_of_gravity_by_difficulty_of_healing:
  fixes resistsHealing difficultToCure graveByHealing :: "'f \<Rightarrow> bool"
    and despair :: "'f"
  assumes "resistsHealing despair"
    "\<forall> f. resistsHealing f \<longrightarrow> difficultToCure f"
    "\<forall> f. difficultToCure f \<longrightarrow> graveByHealing f"
  shows "graveByHealing despair"
  using assms by blast

lemma the_collective_reply_identifies_a_special_danger_to_the_agent_in_losing_a_motive_to_persevere:
  fixes continues reliesOnHope despairs :: "'p \<Rightarrow> bool"
    and worker :: "'p"
  assumes "despairs worker"
    "\<forall> p. despairs p \<longrightarrow> \<not> reliesOnHope p"
    "continues worker \<longrightarrow> reliesOnHope worker"
  shows "\<not> continues worker"
  using assms by (rule despair_can_remove_a_motive_to_persist_in_good_work)

lemma gregorys_attribution_to_lust_excludes_acedia_only_under_a_uniqueness_assumption_about_causes:
  fixes causes :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and lust acedia :: "'c"
    and despair :: "'e"
  assumes "causes lust despair"
    "lust \<noteq> acedia"
    "\<forall> x y e. causes x e \<longrightarrow> causes y e \<longrightarrow> x = y"
  shows "\<not> causes acedia despair"
  using assms by blast

lemma reversing_a_causal_direction_excludes_the_other_direction_only_if_feedback_is_impossible:
  fixes helpsCause :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and joy hope acedia despair :: "'a"
  assumes "helpsCause hope joy"
    "helpsCause hope joy \<longrightarrow> helpsCause despair acedia"
    "\<forall> x y. helpsCause x y \<longrightarrow> \<not> helpsCause y x"
  shows "\<not> helpsCause acedia despair"
  using assms by blast

lemma the_inference_from_the_incarnation_to_a_competing_cause_requires_exclusive_causal_attribution:
  fixes explains :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and neglect acedia :: "'c"
    and despair :: "'e"
  assumes "explains neglect despair"
    "neglect \<noteq> acedia"
    "\<forall> x y e. explains x e \<longrightarrow> explains y e \<longrightarrow> x = y"
  shows "\<not> explains acedia despair"
  using assms by blast

lemma gregory_includes_despair_among_the_effects_assigned_to_acedia:
  fixes listedAmongEffectsOfAcedia assignedToAcedia :: "'f \<Rightarrow> bool"
    and despair :: "'f"
  assumes "listedAmongEffectsOfAcedia despair"
    "\<forall> f. listedAmongEffectsOfAcedia f \<longrightarrow> assignedToAcedia f"
  shows "assignedToAcedia despair"
  using assms by blast

lemma lust_and_dejection_can_block_two_different_features_needed_for_hope:
  fixes desirable attainable hoped :: "'g \<Rightarrow> bool"
    and seenUnderDistraction seenUnderDejection :: "'g"
  assumes "\<not> desirable seenUnderDistraction"
    "\<not> attainable seenUnderDejection"
    "\<forall> g. hoped g \<longrightarrow> desirable g \<and> attainable g"
  shows "\<not> hoped seenUnderDistraction \<and> \<not> hoped seenUnderDejection"
  using assms by blast

lemma a_causal_influence_from_hope_to_joy_can_coexist_with_an_influence_of_joy_on_hope:
  fixes encourages :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and hope joy :: "'a"
  assumes "encourages hope joy"
    "encourages joy hope"
  shows "\<not> (\<forall> x y. encourages x y \<longrightarrow> \<not> encourages y x)"
  using assms by blast

lemma neglect_of_benefits_can_intervene_between_dejection_and_a_loss_of_hope:
  fixes dejected dwellsOnSorrow neglectsBenefits :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "dejected person"
    "\<forall> p. dejected p \<longrightarrow> dwellsOnSorrow p"
    "\<forall> p. dwellsOnSorrow p \<longrightarrow> neglectsBenefits p"
  shows "neglectsBenefits person"
  using assms by blast

end
