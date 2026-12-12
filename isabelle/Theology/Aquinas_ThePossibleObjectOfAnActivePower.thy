theory Aquinas_ThePossibleObjectOfAnActivePower
  imports Lombard_Active_Power_Arguments Aquinas_UnboundedPowerAndFiniteEffects
begin

lemma counting_being_moved_as_a_required_performance_would_make_immobility_incompatible_with_omnipotence:
  fixes god :: "'person"
    and beingMoved :: "'kind"
    and omnipotent :: "'person \<Rightarrow> bool"
    and subjectTo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and required :: "'kind \<Rightarrow> bool"
  assumes "required beingMoved"
    "\<forall> p m. omnipotent p \<longrightarrow> required m \<longrightarrow> subjectTo p m"
    "\<not> subjectTo god beingMoved"
  shows "\<not> omnipotent god"
  using assms by auto

lemma the_objection_from_self_denial_requires_including_every_verb_of_action_among_possible_divine_performances:
  fixes selfDenial :: "'kind"
    and actionVerb available :: "'kind \<Rightarrow> bool"
  assumes "actionVerb selfDenial"
    "\<not> available selfDenial"
  shows "(\<exists> d. actionVerb d \<and> \<not> available d) \<and> \<not> (\<forall> d. actionVerb d \<longrightarrow> available d)"
  using assms by auto

lemma a_prayer_about_the_greatest_manifestation_restricts_all_power_only_if_manifestness_ranks_possible_works:
  fixes pardon world :: "'kind"
    and scale :: "'kind \<Rightarrow> nat"
    and possible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> w. possible w \<longrightarrow> scale w \<le> scale pardon"
    "scale pardon < scale world"
  shows "\<not> possible world"
  using assms by (meson leD)

lemma if_every_negation_were_possible_no_assertion_could_be_necessary:
  fixes negate :: "'kind \<Rightarrow> 'kind"
    and possible necessary :: "'kind \<Rightarrow> bool"
  assumes "\<forall> d. necessary d \<longrightarrow> \<not> possible (negate d)"
    "\<exists> d. necessary d"
  shows "(\<not> (\<forall> d. possible d)) \<and> (\<exists> d. \<not> possible d)"
  using assms by auto

lemma the_angels_assurance_about_elizabeth_is_a_counterexample_to_limiting_divine_power_to_ordinary_expectation:
  fixes conception :: "'kind"
    and announced possible ordinarilyExpected :: "'kind \<Rightarrow> bool"
  assumes "announced conception \<and> \<not> ordinarilyExpected conception"
    "\<forall> w. announced w \<longrightarrow> possible w"
  shows "possible conception \<and> \<not> (\<forall> w. possible w \<longrightarrow> ordinarilyExpected w)"
  using assms by auto

lemma the_subject_predicate_test_distinguishes_absolute_possibility_from_a_power_defined_in_terms_of_itself:
  fixes first limited :: "'person"
    and omitted :: "'kind"
    and compatible admitsBeing :: "'kind \<Rightarrow> bool"
    and achieves :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> d. compatible d \<longrightarrow> admitsBeing d"
    "\<forall> d. admitsBeing d \<longrightarrow> achieves first d"
    "\<forall> a d. achieves a d \<longrightarrow> compatible d"
    "compatible omitted \<and> \<not> achieves limited omitted"
  shows "(\<forall> d. achieves first d \<longleftrightarrow> compatible d) \<and> (\<forall> d. achieves limited d \<longrightarrow> achieves limited d) \<and> \<not> (\<forall> d. compatible d \<longrightarrow> achieves limited d)"
  using assms by auto

lemma a_realizable_seated_socrates_and_a_self_contradictory_description_have_different_status_under_the_same_power:
  fixes seated contradictoryCase :: "'kind"
    and clashes intelligible achievable :: "'kind \<Rightarrow> bool"
  assumes "intelligible seated"
    "clashes contradictoryCase"
    "\<forall> d. achievable d \<longrightarrow> intelligible d"
    "\<forall> d. clashes d \<longrightarrow> \<not> intelligible d"
    "\<forall> d. intelligible d \<longrightarrow> achievable d"
  shows "achievable seated \<and> \<not> achievable contradictoryCase \<and> seated \<noteq> contradictoryCase"
  using omnipotence_and_consistency_of_the_object[where contradictory=clashes and intelligible=intelligible and achievable=achievable, OF assms(3-5)] assms(1,2) by metis

lemma an_agent_can_reach_every_active_object_without_being_a_possible_patient_of_the_corresponding_change:
  fixes work :: "'kind"
    and possible canAct canReceive :: "'kind \<Rightarrow> bool"
  assumes "possible work"
    "\<forall> e. possible e \<longrightarrow> canAct e"
    "\<forall> e. \<not> canReceive e"
  shows "(canAct work \<and> \<not> canReceive work) \<and> \<not> (\<forall> e. canAct e \<longrightarrow> canReceive e)"
  using assms by auto

lemma the_incapacity_for_sin_follows_from_the_exclusion_of_failed_action_while_action_itself_remains_available:
  fixes god :: "'person"
    and work :: "'kind"
    and omnipotent :: "'person \<Rightarrow> bool"
    and available sins fails :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "omnipotent god"
    "\<forall> a d. sins a d \<longrightarrow> fails a d"
    "\<forall> a d. omnipotent a \<longrightarrow> available a d \<longrightarrow> \<not> fails a d"
    "available god work"
  shows "(available god work \<and> \<not> sins god work) \<and> \<not> (\<exists> d. available god d \<and> sins god d)"
  using a_capacity_for_a_fault_entails_the_ability_to_fail_in_acting_and_so_is_incompatible_with_omnipotence[where god=god and omnipotent=omnipotent and available=available and sins=sins and fails=fails, OF assms(1-3)] assms(4) by blast

lemma an_impossible_antecedent_sustains_a_conditional_without_making_its_consequent_possible:
  fixes admissible willsWrong doesWrong :: "'kind \<Rightarrow> bool"
  assumes "\<forall> c. admissible c \<longrightarrow> \<not> willsWrong c"
    "\<forall> c. doesWrong c \<longrightarrow> willsWrong c"
  shows "(\<forall> c. admissible c \<longrightarrow> willsWrong c \<longrightarrow> doesWrong c) \<and> \<not> (\<exists> c. admissible c \<and> doesWrong c)"
  using assms by auto

lemma appearance_of_wrongdoing_and_the_pagan_use_of_the_word_god_allow_two_different_qualified_readings:
  fixes god jupiter :: "'person"
    and deed :: "'kind"
    and appearsWrong fitting :: "'kind \<Rightarrow> bool"
    and titledGod isDivine :: "'person \<Rightarrow> bool"
  assumes "appearsWrong deed \<and> fitting deed"
    "titledGod jupiter \<and> \<not> isDivine jupiter"
    "isDivine god"
  shows "(\<not> (\<forall> d. appearsWrong d \<longrightarrow> \<not> fitting d)) \<and> \<not> (\<forall> p. titledGod p \<longrightarrow> isDivine p) \<and> jupiter \<noteq> god"
  using assms by auto

lemma free_pardon_excludes_subjection_to_a_superior_law_and_can_order_a_recipient_to_the_infinite_good:
  fixes god :: "'person"
    and beneficiary :: "'kind"
    and freelyPardons underLaw :: "'person \<Rightarrow> bool"
    and healed sharesEnd :: "'kind \<Rightarrow> bool"
  assumes "freelyPardons god"
    "\<forall> a. underLaw a \<longrightarrow> \<not> freelyPardons a"
    "healed beneficiary"
    "\<forall> x. healed x \<longrightarrow> sharesEnd x"
  shows "\<not> underLaw god \<and> (\<exists> x. healed x \<and> sharesEnd x)"
  using assms by auto

lemma mercy_at_the_origin_of_a_series_of_debts_can_manifest_the_institution_of_good_as_such:
  fixes claim :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and gratuitous mercy originated :: "'kind \<Rightarrow> bool"
  assumes "wfP prior"
    "\<forall> x. (\<not> (\<exists> p. prior p x)) \<longrightarrow> gratuitous x"
    "\<forall> x. gratuitous x \<longrightarrow> mercy x"
    "\<forall> x. gratuitous x \<longrightarrow> originated x"
  shows "\<exists> r. in_series prior r claim \<and> mercy r \<and> originated r"
  using a_claim_to_a_human_perfection_requires_an_unowed_ground_if_the_order_of_debts_is_well_founded[where claim=claim and prior=prior and gratuitous=gratuitous and fromMercy=mercy, OF assms(1-3)] assms(4) by blast

lemma a_created_cause_can_lack_an_effect_that_is_absolutely_possible_while_a_contradiction_remains_impossible:
  fixes extraordinary contradiction :: "'kind"
    and natural divine absolute :: "'kind \<Rightarrow> bool"
  assumes "\<not> natural extraordinary \<and> divine extraordinary"
    "\<forall> d. divine d \<longrightarrow> absolute d"
    "\<forall> d. natural d \<longrightarrow> absolute d"
    "\<not> absolute contradiction"
  shows "(absolute extraordinary \<and> \<not> natural extraordinary) \<and> (\<not> divine contradiction \<and> \<not> natural contradiction) \<and> \<not> (\<forall> d. (\<not> natural d) \<longrightarrow> \<not> divine d)"
  using assms by auto

end
