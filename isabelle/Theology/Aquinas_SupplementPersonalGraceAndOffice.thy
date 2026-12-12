theory Aquinas_SupplementPersonalGraceAndOffice
  imports Aquinas_SupplementKindsOfKeys
begin

lemma conformity_to_christs_passion_would_confer_use_of_the_keys_only_if_personal_likeness_constituted_the_instrument:
  fixes saint :: "'e"
    and resemblesPassion exercisesKeys :: "'e \<Rightarrow> bool"
  assumes "resemblesPassion saint"
      "(\<forall> x. resemblesPassion x \<longrightarrow> exercisesKeys x)"
  shows "exercisesKeys saint"
  using assms by blast

lemma an_order_of_charity_would_govern_sacramental_blessing_only_if_the_greater_in_every_blessing_meant_the_better_in_virtue:
  fixes saint other :: "'e"
    and charity :: "'e \<Rightarrow> nat"
    and mayAbsolve :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "charity other < charity saint"
      "(\<forall> x y. charity y < charity x \<longrightarrow> mayAbsolve x y)"
  shows "mayAbsolve saint other"
  using assms by blast

lemma the_act_requires_the_power_and_the_sacramental_power_requires_the_priestly_office:
  fixes saint :: "'e"
    and exercisesKey hasSacramentalKey priest :: "'e \<Rightarrow> bool"
  assumes "\<not> priest saint"
      "(\<forall> x. exercisesKey x \<longrightarrow> hasSacramentalKey x)"
      "(\<forall> x. hasSacramentalKey x \<longrightarrow> priest x)"
  shows "\<not> exercisesKey saint"
  using assms by blast

lemma saintly_conformity_without_appointment_is_insufficient_for_the_sacramental_use:
  fixes saint :: "'e"
    and resemblesChrist appointed exercisesKey :: "'e \<Rightarrow> bool"
  assumes "resemblesChrist saint"
      "\<not> appointed saint"
      "(\<forall> x. exercisesKey x \<longrightarrow> appointed x)"
  shows "resemblesChrist saint \<and> \<not> exercisesKey saint"
  using assms personal_grace_alone_does_not_appoint_an_instrumental_minister by metis

lemma blessing_by_congruous_merit_and_instrumental_absolution_have_distinct_conditions:
  fixes saint :: "'e"
    and intercedesFruitfully isOrdained canApplySacramentalBlessing :: "'e \<Rightarrow> bool"
  assumes "intercedesFruitfully saint"
      "\<not> isOrdained saint"
      "(\<forall> x. canApplySacramentalBlessing x \<longrightarrow> isOrdained x)"
  shows "intercedesFruitfully saint \<and> \<not> canApplySacramentalBlessing saint"
  using assms personal_grace_alone_does_not_appoint_an_instrumental_minister by metis

lemma the_promise_of_the_spirit_would_exclude_a_sinful_minister_only_if_personal_grace_were_a_condition_of_efficacy:
  fixes sinfulPriest :: "'e"
    and hasPersonalGift exercisesEffectively :: "'e \<Rightarrow> bool"
  assumes "\<not> hasPersonalGift sinfulPriest"
      "(\<forall> x. exercisesEffectively x \<longrightarrow> hasPersonalGift x)"
  shows "\<not> exercisesEffectively sinfulPriest"
  using assms by blast

lemma the_human_treasury_rule_would_exclude_the_kings_enemy_if_it_applied_to_the_heavenly_king_in_the_same_way:
  fixes priest :: "'e"
    and foe entrusted :: "'e \<Rightarrow> bool"
  assumes "foe priest"
      "(\<forall> x. foe x \<longrightarrow> \<not> entrusted x)"
  shows "\<not> entrusted priest"
  using assms by blast

lemma identifying_the_keys_with_personal_intercession_would_restrict_them_to_the_members_of_the_dove:
  fixes priest :: "'e"
    and memberOfDove remitsByIntercession exercisesKeys :: "'e \<Rightarrow> bool"
  assumes "\<not> memberOfDove priest"
      "(\<forall> x. remitsByIntercession x \<longrightarrow> memberOfDove x)"
      "(\<forall> x. exercisesKeys x \<longrightarrow> remitsByIntercession x)"
  shows "\<not> exercisesKeys priest"
  using assms by blast

lemma an_ineffective_private_intercession_would_disable_absolution_only_if_both_relied_on_the_same_private_merit:
  fixes priest :: "'e"
    and privatePrayerEffective absolutionEffective :: "'e \<Rightarrow> bool"
  assumes "\<not> privatePrayerEffective priest"
      "(\<forall> x. absolutionEffective x \<longrightarrow> privatePrayerEffective x)"
  shows "\<not> absolutionEffective priest"
  using assms by blast

lemma making_assurance_depend_on_another_persons_hidden_state_would_exclude_assurance_under_the_known_condition:
  fixes recipient :: "'e"
    and knowsMinisterState knowsAbsolved :: "'e \<Rightarrow> bool"
  assumes "\<not> knowsMinisterState recipient"
      "(\<forall> x. knowsAbsolved x \<longrightarrow> knowsMinisterState x)"
  shows "\<not> knowsAbsolved recipient"
  using assms by blast

lemma the_gift_of_a_principal_agent_can_reach_its_recipient_through_an_unworthy_minister:
  fixes giver minister :: "'e"
    and gift :: "'f"
    and givesThrough :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
    and delivered :: "'f \<Rightarrow> bool"
    and unworthy :: "'e \<Rightarrow> bool"
  assumes "givesThrough giver minister gift"
      "(\<forall> x y g. givesThrough x y g \<longrightarrow> delivered g)"
      "unworthy minister"
  shows "unworthy minister \<and> delivered gift"
  using assms by blast

lemma an_effective_ministerial_act_can_be_unfitting_for_the_person_exercising_it:
  fixes priest :: "'e"
    and effective hasPersonalGrace fitting :: "'e \<Rightarrow> bool"
  assumes "effective priest"
      "\<not> hasPersonalGrace priest"
      "(\<forall> x. fitting x \<longrightarrow> hasPersonalGrace x)"
  shows "effective priest \<and> \<not> fitting priest"
  using assms by blast

lemma absence_of_risk_of_fraud_undercuts_the_analogy_with_an_earthly_treasury:
  fixes earthly heavenly :: "'e"
    and canBeDefrauded :: "'e \<Rightarrow> bool"
  assumes "canBeDefrauded earthly"
      "\<not> canBeDefrauded heavenly"
  shows "earthly \<noteq> heavenly \<and> \<not> (canBeDefrauded earthly \<longrightarrow> canBeDefrauded heavenly)"
  using assms by metis

lemma sacramental_ministry_and_congruous_intercession_can_be_distinguished_in_one_minister:
  fixes priest :: "'e"
    and administersSacrament intercedesByOwnMerit memberInCharity :: "'e \<Rightarrow> bool"
  assumes "administersSacrament priest"
      "\<not> memberInCharity priest"
      "(\<forall> x. intercedesByOwnMerit x \<longrightarrow> memberInCharity x)"
  shows "administersSacrament priest \<and> \<not> intercedesByOwnMerit priest"
  using assms by blast

lemma a_prayer_offered_in_an_official_capacity_can_be_effective_where_personal_intercession_is_not:
  fixes priest :: "'e"
    and privateCapacity office :: "'f"
    and effectiveUnder :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> effectiveUnder priest privateCapacity"
      "effectiveUnder priest office"
  shows "privateCapacity \<noteq> office"
  using assms by metis

lemma continued_eucharistic_consecration_would_entail_continued_jurisdiction_only_if_their_exercise_shared_every_condition:
  fixes minister :: "'e"
    and canConsecrate canAbsolve :: "'e \<Rightarrow> bool"
  assumes "canConsecrate minister"
      "(\<forall> x. canConsecrate x \<longrightarrow> canAbsolve x)"
  shows "canAbsolve minister"
  using assms by blast

lemma retaining_a_power_and_willing_to_act_would_suffice_only_if_no_objective_condition_were_missing:
  fixes minister :: "'e"
    and retainsOrder willsExercise canExercise :: "'e \<Rightarrow> bool"
  assumes "retainsOrder minister"
      "willsExercise minister"
      "(\<forall> x. retainsOrder x \<longrightarrow> willsExercise x \<longrightarrow> canExercise x)"
  shows "canExercise minister"
  using assms by blast

lemma the_comparison_between_guilt_and_penalty_requires_a_single_mode_of_impediment:
  fixes fault censure :: "'e"
    and obstructs :: "'e \<Rightarrow> bool"
    and moreContraryToGrace :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "moreContraryToGrace fault censure"
      "\<not> obstructs fault"
      "(\<forall> x y. moreContraryToGrace x y \<longrightarrow> obstructs y \<longrightarrow> obstructs x)"
  shows "\<not> obstructs censure"
  using assms by blast

lemma separation_from_the_church_would_preclude_exercise_under_the_ecclesial_union_condition:
  fixes minister :: "'e"
    and ecclesiallyUnited canExercise :: "'e \<Rightarrow> bool"
  assumes "\<not> ecclesiallyUnited minister"
      "(\<forall> x. canExercise x \<longrightarrow> ecclesiallyUnited x)"
  shows "\<not> canExercise minister"
  using assms by blast

lemma a_request_that_is_itself_forbidden_cannot_as_such_be_the_act_by_which_the_requester_is_absolved:
  fixes request :: "'e"
    and sinsBy absolvedAsSuchBy :: "'e \<Rightarrow> bool"
  assumes "sinsBy request"
      "(\<forall> x. sinsBy x \<longrightarrow> \<not> absolvedAsSuchBy x)"
  shows "\<not> absolvedAsSuchBy request"
  using assms by blast

lemma a_human_recipient_and_a_juridically_assigned_subject_have_different_conditions_of_eligibility:
  fixes minister :: "'e"
    and recipient :: "'f"
    and retainsOrder :: "'e \<Rightarrow> bool"
    and subject canAbsolve :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and canBaptize :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "retainsOrder minister"
      "\<not> subject minister recipient"
      "(\<forall> x y. canAbsolve x y \<longrightarrow> subject x y)"
      "canBaptize minister recipient"
  shows "canBaptize minister recipient \<and> \<not> canAbsolve minister recipient"
  using assms loss_of_a_subject_can_prevent_exercise_while_the_power_remains by metis

lemma retained_power_with_absent_matter_limits_the_maxim_about_free_exercise:
  fixes minister :: "'e"
    and recipient :: "'f"
    and retainsOrder :: "'e \<Rightarrow> bool"
    and hasMatter canExercise :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "retainsOrder minister"
      "\<not> hasMatter minister recipient"
      "(\<forall> x y. canExercise x y \<longrightarrow> hasMatter x y)"
  shows "retainsOrder minister \<and> \<not> canExercise minister recipient"
  using assms loss_of_a_subject_can_prevent_exercise_while_the_power_remains by metis

lemma a_censure_can_block_the_act_through_its_jurisdictional_effect_without_being_more_contrary_to_grace_than_fault:
  fixes fault censure :: "'e"
    and withdrawsSubject blocksOnJurisdictionalGround :: "'e \<Rightarrow> bool"
  assumes "\<not> withdrawsSubject fault"
      "withdrawsSubject censure"
      "(\<forall> x. blocksOnJurisdictionalGround x \<longleftrightarrow> withdrawsSubject x)"
  shows "blocksOnJurisdictionalGround censure \<and> \<not> blocksOnJurisdictionalGround fault"
  using assms by blast

end
