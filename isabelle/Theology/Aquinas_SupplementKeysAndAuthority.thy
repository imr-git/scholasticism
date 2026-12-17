theory Aquinas_SupplementKeysAndAuthority
  imports Aquinas_SupplementPenanceHabitAndSubject
begin

lemma an_open_door_would_make_keys_superfluous_if_opening_were_unqualified_for_every_entrant:
  fixes heaven :: "'e"
    and entrant :: "'f"
    and openInItself :: "'e \<Rightarrow> bool"
    and requiresKeyFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "openInItself heaven"
      "(\<forall> d x. openInItself d \<longrightarrow> \<not> requiresKeyFor d x)"
  shows "\<not> requiresKeyFor heaven entrant"
  using assms by blast

lemma exclusivity_would_rule_out_a_minister_only_if_every_opening_were_principal:
  fixes christ minister :: "'e"
    and opens principalOpener :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. principalOpener x \<longrightarrow> x = christ)"
      "minister \<noteq> christ"
      "(\<forall> x. opens x \<longrightarrow> principalOpener x)"
  shows "\<not> opens minister"
  using assms by blast

lemma absence_of_the_key_of_hell_entails_absence_of_the_key_of_heaven_only_under_the_proposed_implication:
  fixes church :: "'e"
    and hasKeyOfHell hasKeyOfHeaven :: "'e \<Rightarrow> bool"
  assumes "\<not> hasKeyOfHell church"
      "(\<forall> x. hasKeyOfHeaven x \<longrightarrow> hasKeyOfHell x)"
  shows "\<not> hasKeyOfHeaven church"
  using assms by blast

lemma peters_promised_keys_supply_a_scriptural_instance_of_a_human_recipient:
  fixes peter :: "'e"
    and human promisedKeys :: "'e \<Rightarrow> bool"
  assumes "human peter"
      "promisedKeys peter"
  shows "(\<exists> x. human x \<and> promisedKeys x)"
  using assms by blast

lemma stewardship_of_the_mysteries_entails_keys_for_those_mysteries_under_the_stewardship_principle:
  fixes minister :: "'e"
    and mysteries :: "'f"
    and dispenses shouldHaveKeyFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "dispenses minister mysteries"
      "(\<forall> x y. dispenses x y \<longrightarrow> shouldHaveKeyFor x y)"
  shows "shouldHaveKeyFor minister mysteries"
  using assms by blast

lemma removing_the_common_barrier_is_consistent_with_an_obstacle_in_an_individual:
  fixes entrant :: "'e"
    and commonBarrier :: "bool"
    and personalBarrier :: "'e \<Rightarrow> bool"
  assumes "\<not> commonBarrier"
      "personalBarrier entrant"
  shows "\<not> (\<not> commonBarrier \<longrightarrow> (\<forall> x. \<not> personalBarrier x))"
  using assms by blast

lemma the_passion_effects_the_unrepeatable_change_in_the_common_condition:
  fixes passion ministerialAct :: "'e"
    and closesLimbus opensParadise :: "'e \<Rightarrow> bool"
  assumes "closesLimbus passion \<and> opensParadise passion"
      "\<not> closesLimbus ministerialAct"
  shows "passion \<noteq> ministerialAct \<and> opensParadise passion"
  using assms by metis

lemma remission_of_eternal_penalty_with_temporal_debt_is_a_counterexample_to_immediate_admission:
  fixes penitent :: "'e"
    and releasedFromEternalDebt owesTemporalDebt immediatelyEnters :: "'e \<Rightarrow> bool"
  assumes "releasedFromEternalDebt penitent"
      "owesTemporalDebt penitent"
      "(\<forall> x. owesTemporalDebt x \<longrightarrow> \<not> immediatelyEnters x)"
  shows "\<not> ((\<forall> x. releasedFromEternalDebt x \<longrightarrow> immediatelyEnters x))"
  using assms by blast

lemma different_relations_to_god_and_subjects_would_distinguish_powers_only_if_each_power_had_just_one_reference:
  fixes character keys :: "'e"
    and god subjects :: "'f"
    and referredTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "referredTo character god"
      "referredTo keys subjects"
      "god \<noteq> subjects"
      "(\<forall> x y z. referredTo x y \<longrightarrow> referredTo x z \<longrightarrow> y = z)"
  shows "character \<noteq> keys"
  using assms by metis

lemma ordination_can_bring_the_keys_to_someone_who_does_not_yet_have_jurisdiction:
  fixes ordinand :: "'e"
    and hasKeys hasJurisdiction :: "'e \<Rightarrow> bool"
  assumes "hasKeys ordinand"
      "\<not> hasJurisdiction ordinand"
  shows "\<not> ((\<forall> x. hasKeys x \<longrightarrow> hasJurisdiction x))"
  using assms by blast

lemma automatic_admission_of_every_worthy_person_would_remove_a_role_for_an_additional_admitting_act:
  fixes candidate :: "'e"
    and worthy alreadyAdmitted needsAdmission :: "'e \<Rightarrow> bool"
  assumes "worthy candidate"
      "(\<forall> x. worthy x \<longrightarrow> alreadyAdmitted x)"
      "(\<forall> x. alreadyAdmitted x \<longrightarrow> \<not> needsAdmission x)"
  shows "\<not> needsAdmission candidate"
  using assms by blast

lemma prayer_for_a_sinners_future_admission_would_conflict_with_present_exclusion_only_under_a_time_independent_rule:
  fixes sinner :: "'e"
    and intercedesFor nowExcluded :: "'e \<Rightarrow> bool"
  assumes "intercedesFor sinner"
      "(\<forall> x. intercedesFor x \<longrightarrow> \<not> nowExcluded x)"
  shows "\<not> nowExcluded sinner"
  using assms by blast

lemma reserving_immediate_admission_to_the_principal_agent_is_compatible_with_a_ministers_action_on_other_terms:
  fixes minister divineAgent :: "'e"
    and actsImmediatelyOnEnd :: "'e \<Rightarrow> bool"
  assumes "minister \<noteq> divineAgent"
      "(\<forall> x. actsImmediatelyOnEnd x \<longrightarrow> x = divineAgent)"
  shows "\<not> actsImmediatelyOnEnd minister"
  using assms by blast

lemma two_operations_with_different_effects_can_share_one_operative_power:
  fixes consecration absolution :: "'e"
    and source :: "'e \<Rightarrow> 'f"
    and priestlyPower :: "'f"
  assumes "source consecration = priestlyPower"
      "source absolution = priestlyPower"
      "consecration \<noteq> absolution"
  shows "source consecration = source absolution \<and> consecration \<noteq> absolution"
  using assms by simp

lemma a_priest_without_assigned_subjects_can_hold_the_keys_while_lacking_their_judicial_exercise:
  fixes minister :: "'e"
    and keys :: "'e \<Rightarrow> bool"
    and subject exercisesOn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "keys minister"
      "(\<forall> y. \<not> subject minister y)"
      "(\<forall> x y. exercisesOn x y \<longrightarrow> subject x y)"
  shows "keys minister \<and> \<not> ((\<exists> y. exercisesOn minister y))"
  using assms by blast

lemma a_person_fit_for_a_gift_can_still_lack_the_entitlement_that_brings_immediate_admission:
  fixes candidate :: "'e"
    and fit entitled alreadyAdmitted :: "'e \<Rightarrow> bool"
  assumes "fit candidate"
      "\<not> alreadyAdmitted candidate"
      "(\<forall> x. entitled x \<longrightarrow> alreadyAdmitted x)"
  shows "fit candidate \<and> \<not> entitled candidate"
  using assms by blast

lemma dependence_on_prior_divine_removal_explains_why_prayer_can_accompany_present_nonabsolution:
  fixes candidate :: "'e"
    and divineRemoval priestRemoves intercedes :: "'e \<Rightarrow> bool"
  assumes "\<not> divineRemoval candidate"
      "(\<forall> x. priestRemoves x \<longrightarrow> divineRemoval x)"
      "intercedes candidate"
  shows "intercedes candidate \<and> \<not> priestRemoves candidate"
  using assms by blast

lemma the_sacrament_supplies_an_intermediate_term_between_the_priests_act_and_the_kingdom:
  fixes priest :: "'e"
    and sacrament :: "'f"
    and kingdom :: "'g"
    and administers :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and leadsTo :: "'f \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "administers priest sacrament"
      "leadsTo sacrament kingdom"
  shows "(\<exists> s. administers priest s \<and> leadsTo s kingdom)"
  using assms by blast

lemma a_single_lock_entails_a_single_key_only_if_all_relevant_keys_are_immediately_directed_to_it:
  fixes first second :: "'e"
    and lock :: "'f"
    and immediatelyOpens :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x y l. immediatelyOpens x l \<longrightarrow> immediatelyOpens y l \<longrightarrow> x = y)"
      "immediatelyOpens first lock"
      "immediatelyOpens second lock"
  shows "first = second"
  using assms by blast

lemma the_learned_layperson_and_unlearned_ordinand_rule_out_identity_of_learning_and_ordination:
  fixes scholar ordinand :: "'e"
    and learned ordained :: "'e \<Rightarrow> bool"
  assumes "learned scholar \<and> \<not> ordained scholar"
      "ordained ordinand \<and> \<not> learned ordinand"
  shows "\<not> ((\<forall> x. learned x \<longrightarrow> ordained x)) \<and> \<not> ((\<forall> x. ordained x \<longrightarrow> learned x))"
  using assms by blast

lemma a_single_source_entails_a_single_dependent_power_only_if_dependent_powers_are_determined_injectively_by_source:
  fixes discerning absolving :: "'e"
    and source :: "'e \<Rightarrow> 'f"
  assumes "source discerning = source absolving"
      "(\<forall> x y. source x = source y \<longrightarrow> x = y)"
  shows "discerning = absolving"
  using assms by blast

lemma requiring_willingness_to_act_would_add_a_key_only_if_every_necessary_condition_were_an_authority:
  fixes willingness :: "'e"
    and requiredForAct isKey :: "'e \<Rightarrow> bool"
  assumes "requiredForAct willingness"
      "(\<forall> x. requiredForAct x \<longrightarrow> isKey x)"
  shows "isKey willingness"
  using assms by blast

lemma three_persons_would_require_three_distinct_ministerial_keys_only_under_a_one_to_one_representation:
  fixes father son spirit :: "'e"
    and assignedKey :: "'e \<Rightarrow> 'f"
  assumes "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
      "(\<forall> x y. assignedKey x = assignedKey y \<longrightarrow> x = y)"
  shows "assignedKey father \<noteq> assignedKey son \<and> assignedKey son \<noteq> assignedKey spirit \<and> assignedKey father \<noteq> assignedKey spirit"
  using assms by blast

lemma the_prior_judgment_of_a_candidates_fitness_need_not_be_the_act_immediately_opening_the_lock:
  fixes discerning absolving :: "'e"
    and immediateOpening prerequisite :: "'e \<Rightarrow> bool"
  assumes "immediateOpening absolving"
      "prerequisite discerning \<and> \<not> immediateOpening discerning"
  shows "discerning \<noteq> absolving \<and> prerequisite discerning"
  using assms by metis

lemma an_ignorant_judge_and_a_knowledgeable_nonjudge_separate_judicial_authority_from_technical_learning:
  fixes judge scholar :: "'e"
    and hasAuthority hasLearning :: "'e \<Rightarrow> bool"
  assumes "hasAuthority judge \<and> \<not> hasLearning judge"
      "hasLearning scholar \<and> \<not> hasAuthority scholar"
  shows "\<not> ((\<forall> x. hasAuthority x \<longrightarrow> hasLearning x)) \<and> \<not> ((\<forall> x. hasLearning x \<longrightarrow> hasAuthority x))"
  using assms the_learned_layperson_and_unlearned_ordinand_rule_out_identity_of_learning_and_ordination by metis

lemma one_authority_can_support_two_ordered_acts_alongside_a_separate_act_of_consecration:
  fixes discern release consecrate :: "'e"
    and authority :: "'e \<Rightarrow> 'f"
    and office :: "'f"
    and priorTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "authority discern = office"
      "authority release = office"
      "priorTo discern release"
      "consecrate \<noteq> discern \<and> consecrate \<noteq> release"
  shows "authority discern = authority release \<and> priorTo discern release \<and> consecrate \<noteq> discern \<and> consecrate \<noteq> release"
  using assms by simp

lemma freedom_to_will_without_an_office_excludes_identification_of_willing_with_possession_of_a_key:
  fixes layperson :: "'e"
    and canWill holdsKey :: "'e \<Rightarrow> bool"
  assumes "canWill layperson"
      "\<not> holdsKey layperson"
  shows "\<not> ((\<forall> x. canWill x \<longrightarrow> holdsKey x))"
  using assms by blast

lemma a_common_act_of_remission_defeats_an_injective_assignment_of_remitting_acts_to_divine_persons:
  fixes father son :: "'e"
    and actOfRemission :: "'e \<Rightarrow> 'f"
  assumes "father \<noteq> son"
      "actOfRemission father = actOfRemission son"
  shows "\<not> ((\<forall> x y. actOfRemission x = actOfRemission y \<longrightarrow> x = y))"
  using assms by blast

end
