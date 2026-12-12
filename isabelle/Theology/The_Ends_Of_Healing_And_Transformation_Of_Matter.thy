theory The_Ends_Of_Healing_And_Transformation_Of_Matter
  imports Aquinas_Creation The_Beneficiaries_Of_Signs_And_The_Limits_Of_An_Eclipse_Inference
begin

lemma absence_of_a_visible_change_of_mind_does_not_establish_absence_of_an_interior_work_without_a_visibility_premise:
  fixes hearer :: "'p"
    and innerWork observed :: "'p \<Rightarrow> bool"
  assumes "\<not> observed hearer"
    "\<forall> p. innerWork p \<longrightarrow> observed p"
  shows "\<not> innerWork hearer"
  using assms by blast

lemma an_interior_justification_of_a_capable_person_need_not_coerce_the_will_to_be_effective:
  fixes hearer :: "'p"
    and justified capable moved accepts coerced :: "'p \<Rightarrow> bool"
  assumes "justified hearer"
    "capable hearer"
    "\<forall> p. justified p \<longrightarrow> moved p"
    "\<forall> p. moved p \<longrightarrow> capable p \<longrightarrow> accepts p"
    "\<forall> p. accepts p \<longrightarrow> \<not> coerced p"
  shows "(justified hearer \<and> accepts hearer) \<and> \<not> coerced hearer"
proof -
  have assent: "accepts hearer" by (rule a_capable_adult_is_moved_through_free_acceptance[where justified=justified and capableFree=capable and movedToJustice=moved and freeAcceptance=accepts and a=hearer, OF assms(1-4)])
  with assms(1,5) show ?thesis by blast
qed

lemma the_two_stages_in_marks_report_are_a_counterexample_to_uniform_instantaneous_recovery:
  fixes first later :: "'t"
    and partialSight clearSight :: "'t \<Rightarrow> bool"
  assumes "partialSight first \<and> \<not> clearSight first"
    "clearSight later"
  shows "(partialSight first \<and> clearSight later) \<and> first \<noteq> later"
  using assms by auto

lemma an_agent_able_to_restore_sight_in_one_act_may_choose_a_gradual_effect_to_signify_growth_in_understanding:
  fixes cure :: "'e"
    and canBeImmediate chosenGradual signifiesGrowth :: "'e \<Rightarrow> bool"
  assumes "canBeImmediate cure"
    "chosenGradual cure"
    "\<forall> e. chosenGradual e \<longrightarrow> signifiesGrowth e"
  shows "(canBeImmediate cure \<and> signifiesGrowth cure) \<and> \<not> (\<forall> e. chosenGradual e \<longrightarrow> \<not> canBeImmediate e)"
  using assms by blast

lemma johns_man_born_blind_precludes_a_universal_attribution_of_bodily_illness_to_the_individuals_sin:
  fixes man :: "'p"
    and blind causedByPersonalSin :: "'p \<Rightarrow> bool"
  assumes "blind man \<and> \<not> causedByPersonalSin man"
  shows "\<not> (\<forall> p. blind p \<longrightarrow> causedByPersonalSin p)"
  using assms by blast

lemma the_visible_cure_can_serve_as_evidence_for_unseen_forgiveness_even_if_forgiveness_is_the_greater_good:
  fixes work :: "'e"
    and patient :: "'p"
    and bodily :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and signifies visible :: "'e \<Rightarrow> bool"
  assumes "bodily work patient"
    "\<forall> e p. bodily e p \<longrightarrow> signifies e"
    "visible work"
  shows "((\<exists> p. bodily work p) \<and> signifies work) \<and> visible work"
proof -
  have sign: "(\<exists> p. bodily work p) \<and> signifies work" by (rule a_particular_bodily_healing_can_be_a_sign_of_a_universal_spiritual_end[where work=work and recipient=patient and healsBodily=bodily and signifiesSpiritualSalvation=signifies, OF assms(1,2)])
  with assms(3) show ?thesis by blast
qed

lemma a_command_of_silence_conflicts_with_the_evidential_purpose_only_if_each_individual_cure_must_be_published:
  fixes quiet :: "'e"
    and servesTeaching mustReport :: "'e \<Rightarrow> bool"
  assumes "servesTeaching quiet"
    "\<not> mustReport quiet"
  shows "\<not> (\<forall> e. servesTeaching e \<longrightarrow> mustReport e)"
  using assms by blast

lemma a_report_ordered_to_divine_praise_and_an_attempt_to_glorify_a_person_for_his_own_sake_are_different_cases:
  fixes home personal :: "'e"
    and honorsGod merelyPersonal reportDue :: "'e \<Rightarrow> bool"
  assumes "honorsGod home"
    "merelyPersonal personal"
    "\<forall> e. honorsGod e \<longrightarrow> reportDue e"
    "\<forall> e. merelyPersonal e \<longrightarrow> \<not> reportDue e"
  shows "(reportDue home \<and> \<not> reportDue personal) \<and> home \<noteq> personal"
  using assms by auto

lemma marks_report_of_restored_hearing_and_speech_supplies_concrete_instances_of_the_acclamation:
  fixes hearing speech :: "'e"
    and restoresSense restoresSpeech praised :: "'e \<Rightarrow> bool"
  assumes "restoresSense hearing \<and> praised hearing"
    "restoresSpeech speech \<and> praised speech"
  shows "(\<exists> e. restoresSense e \<and> praised e) \<and> (\<exists> e. restoresSpeech e \<and> praised e)"
  using assms by blast

lemma the_fig_tree_implies_a_required_work_on_every_nobler_animal_only_if_the_kinds_are_ranked_as_independent_demands:
  fixes plant animal :: "'k"
    and sign :: "'k \<Rightarrow> bool"
    and nobler :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "sign plant"
    "nobler animal plant"
    "\<forall> x y. nobler x y \<longrightarrow> sign y \<longrightarrow> sign x"
  shows "sign animal"
  using assms by blast

lemma an_abundant_catch_supplies_an_animal_example_without_classifying_the_swines_loss_as_a_direct_work_by_christ:
  fixes catchEvent swine :: "'e"
    and animal direct permitted :: "'e \<Rightarrow> bool"
  assumes "animal catchEvent \<and> direct catchEvent"
    "permitted swine \<and> \<not> direct swine"
  shows "(\<exists> e. animal e \<and> direct e) \<and> \<not> (\<forall> e. permitted e \<longrightarrow> direct e)"
  using assms by blast

lemma a_rule_requiring_fault_for_a_just_punishment_rules_out_punishing_the_fig_tree_for_its_own_fault:
  fixes fig :: "'t"
    and culpable justlyPunished :: "'t \<Rightarrow> bool"
  assumes "\<not> culpable fig"
    "\<forall> t. justlyPunished t \<longrightarrow> culpable t"
  shows "\<not> justlyPunished fig"
  using assms by blast

lemma an_event_involving_a_tree_can_signify_judgment_for_human_benefit_without_ascribing_guilt_to_the_tree:
  fixes tree :: "'s"
    and hearer :: "'p"
    and signFor :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
    and culpableTree :: "'s \<Rightarrow> bool"
  assumes "signFor tree hearer"
    "\<not> culpableTree tree"
  shows "(signFor tree hearer \<and> \<not> culpableTree tree) \<and> \<not> (\<forall> s p. signFor s p \<longrightarrow> culpableTree s)"
  using assms by blast

lemma coverage_of_water_and_air_requires_repetition_of_ancient_signs_only_if_the_range_of_subjects_fixes_the_mode_of_action:
  fixes calming parting :: "'e"
    and concernsWater :: "'e \<Rightarrow> bool"
  assumes "calming \<noteq> parting"
    "concernsWater calming"
  shows "(\<exists> e. concernsWater e) \<and> \<not> (\<forall> e. concernsWater e \<longrightarrow> e = parting)"
  using assms by blast

lemma stilling_the_water_and_wind_is_a_work_in_both_elements_and_fits_the_peacemaking_end:
  fixes calming :: "'e"
    and concernsAir concernsWater restoresPeace :: "'e \<Rightarrow> bool"
  assumes "concernsAir calming \<and> concernsWater calming"
    "restoresPeace calming"
  shows "\<exists> e. concernsAir e \<and> concernsWater e \<and> restoresPeace e"
  using assms by blast

lemma the_bread_question_depends_on_identifying_multiplication_with_originating_matter_without_a_prior_subject:
  fixes loaves :: "'e"
    and multiplication creation presupposesMatter :: "'e \<Rightarrow> bool"
  assumes "multiplication loaves"
    "\<forall> e. multiplication e \<longrightarrow> creation e"
    "\<forall> e. creation e \<longrightarrow> \<not> presupposesMatter e"
  shows "\<not> presupposesMatter loaves"
  using assms by blast

lemma conversion_of_prior_material_in_the_loaves_excludes_creation_from_nothing_in_that_operation:
  fixes loaves :: "'e"
    and conversion creation :: "'e \<Rightarrow> bool"
    and changes uses :: "'e \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "conversion loaves"
    "\<forall> e. conversion e \<longrightarrow> (\<exists> m. changes e m)"
    "\<forall> e m. changes e m \<longrightarrow> uses e m"
    "\<forall> e m. creation e \<longrightarrow> \<not> uses e m"
  shows "conversion loaves \<and> \<not> creation loaves"
proof -
  have difference: "\<forall> e. conversion e \<longrightarrow> \<not> creation e" by (rule natural_generation_presupposes_created_material[where generation=conversion and creation=creation and changesMaterial=changes and uses=uses, OF assms(2-4)])
  from difference assms(1) show ?thesis by blast
qed

lemma the_identification_with_divine_wisdom_connects_wisdoms_ordering_to_the_fittingness_question:
  fixes christ wisdom :: "'p"
    and ordersWell :: "'p \<Rightarrow> bool"
  assumes "christ = wisdom"
    "ordersWell wisdom"
  shows "ordersWell christ"
  using assms by simp

end
