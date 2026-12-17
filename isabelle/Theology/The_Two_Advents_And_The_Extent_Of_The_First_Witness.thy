theory The_Two_Advents_And_The_Extent_Of_The_First_Witness
  imports Aquinas_TheAssentOfFaithAndRevealedSigns Bethlehem_Nazareth_And_The_Measure_Of_Daylight
begin

lemma the_promise_of_an_open_coming_requires_identification_of_the_coming_with_the_nativity_to_entail_its_universal_manifestation:
  fixes promised nativity :: "'e"
    and openToAll :: "'e \<Rightarrow> bool"
  assumes "openToAll promised"
    "promised = nativity"
  shows "openToAll nativity"
  using assms by auto

lemma reading_the_open_coming_as_judgment_leaves_the_degree_of_publicity_at_birth_undetermined_by_that_verse:
  fixes promised judgmentDay nativity :: "'e"
    and openToAll :: "'e \<Rightarrow> bool"
  assumes "promised = judgmentDay"
    "openToAll promised"
    "\<not> openToAll nativity"
  shows "openToAll judgmentDay \<and> nativity \<noteq> judgmentDay"
  using assms by auto

lemma a_universal_salvific_purpose_would_require_universal_immediate_notice_if_no_other_mode_of_instruction_were_possible:
  fixes intended immediatelyTaught :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. intended p"
    "\<forall> p. intended p \<longrightarrow> immediatelyTaught p"
  shows "\<forall> p. immediatelyTaught p"
  using assms by blast

lemma a_mission_to_teach_every_nation_after_the_resurrection_does_not_require_everyone_to_have_been_instructed_at_birth:
  fixes aHearer :: "'p"
    and atBirth laterTaught :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. laterTaught p"
    "\<not> atBirth aHearer"
  shows "(\<forall> p. laterTaught p) \<and> \<not> (\<forall> p. laterTaught p \<longrightarrow> atBirth p)"
  using assms by blast

lemma mercy_being_preferred_to_judgment_yields_a_more_public_birth_only_if_publicity_is_monotone_in_that_preference:
  fixes birth judgmentDay :: "'e"
    and mercifulPriority :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and manifest :: "'e \<Rightarrow> bool"
  assumes "mercifulPriority birth judgmentDay"
    "manifest judgmentDay"
    "\<forall> a b. mercifulPriority a b \<longrightarrow> manifest b \<longrightarrow> manifest a"
  shows "manifest birth"
  using assms by blast

lemma public_recognition_of_a_judge_and_faith_in_what_is_unseen_supply_different_conditions_for_the_two_advents:
  fixes judgmentDay birth :: "'e"
    and adjudicates callsForFaith fullyPublic :: "'e \<Rightarrow> bool"
  assumes "adjudicates judgmentDay"
    "\<forall> e. adjudicates e \<longrightarrow> fullyPublic e"
    "callsForFaith birth"
    "\<forall> e. callsForFaith e \<longrightarrow> \<not> fullyPublic e"
  shows "(fullyPublic judgmentDay \<and> \<not> fullyPublic birth) \<and> judgmentDay \<noteq> birth"
  using assms by auto

lemma isaiahs_hidden_savior_is_a_counterexample_to_requiring_complete_visibility_of_every_salvific_appearance:
  fixes coming :: "'e"
    and saving publicToAll :: "'e \<Rightarrow> bool"
  assumes "saving coming \<and> \<not> publicToAll coming"
  shows "(\<exists> e. saving e \<and> \<not> publicToAll e) \<and> \<not> (\<forall> e. saving e \<longrightarrow> publicToAll e)"
  using assms by blast

lemma augustines_food_sleep_and_growth_sustain_a_distinct_evidential_ground_for_christs_true_humanity:
  fixes food sleep growth :: "'e"
    and observed ordinary humanEvidence :: "'e \<Rightarrow> bool"
  assumes "observed food \<and> ordinary food"
    "observed sleep \<and> ordinary sleep"
    "observed growth \<and> ordinary growth"
    "\<forall> e. observed e \<longrightarrow> ordinary e \<longrightarrow> humanEvidence e"
  shows "(humanEvidence food \<and> humanEvidence sleep \<and> humanEvidence growth) \<and> \<not> (\<forall> e. observed e \<longrightarrow> \<not> ordinary e)"
  using assms by blast

lemma the_absence_of_universal_notice_does_not_yield_no_notice_without_reading_the_hiddenness_as_a_condition_for_each_person:
  fixes intended receivesNotice :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. intended p"
    "\<forall> p. intended p \<longrightarrow> \<not> receivesNotice p"
  shows "\<not> (\<exists> p. receivesNotice p)"
  using assms by blast

lemma the_witnesses_knowledge_and_the_hearers_faith_exclude_both_total_secrecy_and_universal_direct_sight:
  fixes witness hearer :: "'p"
    and nativity :: "'k"
    and sees assents knows :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
    and trusts :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "sees witness nativity \<and> trusts hearer witness"
    "\<forall> p q k. trusts p q \<longrightarrow> sees q k \<longrightarrow> assents p k"
    "\<not> sees hearer nativity"
    "\<forall> p k. knows p k \<longrightarrow> sees p k"
  shows "(assents hearer nativity \<and> \<not> knows hearer nativity) \<and> (\<not> (\<forall> p. sees p nativity) \<and> \<not> (\<forall> p. \<not> sees p nativity))"
proof -
  have faith: "assents hearer nativity \<and> \<not> knows hearer nativity" by (rule the_witnesses_vision_can_explain_determinate_faith_without_conferring_the_believers_own_science[where witness=witness and believer=hearer and article=nativity and sees=sees and assents=assents and knowsScientifically=knows and trusts=trusts, OF assms])
  from faith assms(1,3) show ?thesis by blast
qed

lemma advance_notice_to_the_household_would_exclude_the_need_for_further_witnesses_only_if_the_household_witnesses_met_every_relevant_evidential_need:
  fixes mary joseph :: "'p"
    and informed :: "'p \<Rightarrow> bool"
    and outsideNeeded :: "bool"
  assumes "informed mary \<and> informed joseph"
    "informed mary \<longrightarrow> informed joseph \<longrightarrow> \<not> outsideNeeded"
  shows "\<not> outsideNeeded"
  using assms by blast

lemma the_households_need_to_care_for_the_child_and_the_hearers_need_for_an_outside_witness_are_different:
  fixes mary joseph witness :: "'p"
    and caresForChild informed household suspect :: "'p \<Rightarrow> bool"
  assumes "caresForChild mary \<and> caresForChild joseph"
    "\<forall> p. caresForChild p \<longrightarrow> informed p"
    "\<forall> p. household p \<longrightarrow> suspect p"
    "\<not> suspect witness"
  shows "(informed mary \<and> informed joseph) \<and> \<not> household witness"
  using assms by blast

lemma attributing_disturbance_and_harm_to_disclosure_yields_irresponsibility_only_under_the_objectors_unqualified_practical_rule:
  fixes announcement :: "'e"
    and disturbance harm wise :: "'e \<Rightarrow> bool"
  assumes "disturbance announcement \<and> harm announcement"
    "\<forall> e. disturbance e \<longrightarrow> harm e \<longrightarrow> \<not> wise e"
  shows "\<not> wise announcement"
  using assms by blast

lemma the_fear_of_losing_earthly_kingship_does_not_establish_that_the_child_comes_to_claim_the_earthly_scepter:
  fixes child :: "'p"
    and fearedAsEarthlyRival claimsHerodsThrone heavenlyKing :: "'p \<Rightarrow> bool"
  assumes "fearedAsEarthlyRival child"
    "heavenlyKing child"
    "\<forall> p. heavenlyKing p \<longrightarrow> \<not> claimsHerodsThrone p"
  shows "(fearedAsEarthlyRival child \<and> \<not> claimsHerodsThrone child) \<and> \<not> (\<forall> p. fearedAsEarthlyRival p \<longrightarrow> claimsHerodsThrone p)"
  using assms by blast

lemma a_providentially_fruitful_nativity_and_a_necessary_role_for_testimony_require_at_least_one_informed_person:
  fixes informed :: "'p \<Rightarrow> bool"
    and fruitful :: "bool"
  assumes "fruitful"
    "(\<forall> p. \<not> informed p) \<longrightarrow> \<not> fruitful"
  shows "\<exists> p. informed p"
  using assms by blast

end
