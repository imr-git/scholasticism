theory Passibility_Bodily_Pain_And_Sorrow
  imports Lombard_Passibility_And_Four_States_Arguments Sin_Disordered_Appetite_And_Privative_Ignorance
begin

lemma a_soul_superior_to_every_creature_cannot_be_acted_upon_if_every_acting_cause_must_be_superior_simpliciter:
  fixes christ :: "'p"
    and creature :: "'p \<Rightarrow> bool"
    and affects superior :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<forall> p. creature p \<longrightarrow> \<not> superior p christ"
    "\<forall> p q. affects p q \<longrightarrow> superior p q"
  shows "\<not> (\<exists> p. creature p \<and> affects p christ)"
  using assms by blast

lemma the_ability_to_resist_a_passion_can_coexist_with_freely_admitting_it:
  fixes affect :: "'e"
    and canResist allows undergoes :: "'e \<Rightarrow> bool"
  assumes "canResist affect \<and> allows affect"
    "\<forall> e. allows e \<longrightarrow> undergoes e"
  shows "(canResist affect \<and> undergoes affect) \<and> \<not> (\<forall> e. canResist e \<longrightarrow> \<not> undergoes e)"
  using assms by blast

lemma calling_all_passions_diseases_would_exclude_them_from_christ_if_soul_sickness_requires_sin:
  fixes passion sickness sinful :: "'m \<Rightarrow> bool"
  assumes "\<forall> m. passion m \<longrightarrow> sickness m"
    "\<forall> m. sickness m \<longrightarrow> sinful m"
    "\<forall> m. \<not> sinful m"
  shows "\<forall> m. \<not> passion m"
  using assms by blast

lemma the_stoic_ban_on_disordered_perturbations_can_hold_without_removing_an_ordered_sensitive_movement:
  fixes movement :: "'m"
    and sensitive disordered stoicPassion :: "'m \<Rightarrow> bool"
  assumes "sensitive movement"
    "\<not> disordered movement"
    "\<forall> m. stoicPassion m \<longrightarrow> disordered m"
  shows "(sensitive movement \<and> \<not> stoicPassion movement) \<and> \<not> (\<forall> m. sensitive m \<longrightarrow> stoicPassion m)"
  using assms by blast

lemma pauls_passions_of_sins_exclude_every_passion_only_if_all_sensory_affects_are_movements_of_the_fomes:
  fixes passion fomes :: "'m \<Rightarrow> bool"
  assumes "\<forall> m. passion m \<longrightarrow> fomes m"
    "\<forall> m. \<not> fomes m"
  shows "\<not> (\<exists> m. passion m)"
  using assms by blast

lemma the_psalms_human_evils_give_a_ground_for_passibility_without_attributing_moral_vice:
  fixes sorrow :: "'a"
    and borne sufferedEvil vice :: "'a \<Rightarrow> bool"
    and apparentOnly passible :: "bool"
  assumes "borne sorrow"
    "sufferedEvil sorrow"
    "\<not> vice sorrow"
    "apparentOnly \<longrightarrow> (\<forall> s. sufferedEvil s \<longrightarrow> \<not> borne s)"
    "(\<exists> s. borne s \<and> sufferedEvil s \<and> \<not> vice s) \<longrightarrow> passible"
  shows "passible \<and> \<not> apparentOnly \<and> \<not> (\<forall> s. sufferedEvil s \<longrightarrow> vice s)"
proof -
  note witness = the_psalms_evils_include_human_sorrows_without_entailing_moral_vices[where sorrow=sorrow and borne=borne and sufferedEvil=sufferedEvil and vice=vice and apparentOnly=apparentOnly, OF assms(1,2,3,4)]
  from witness assms(5) show ?thesis by blast
qed

lemma hilarys_distinction_of_the_impact_of_a_blow_and_the_pain_of_it_leaves_a_blow_without_inferred_pain:
  fixes blow :: "'e"
    and strikes bringsPain :: "'e \<Rightarrow> bool"
  assumes "strikes blow"
    "\<not> bringsPain blow"
  shows "\<not> (\<forall> e. strikes e \<longrightarrow> bringsPain e)"
  using assms by blast

lemma genuine_bodily_pain_can_have_a_proximate_natural_cause_in_the_absence_of_a_penal_debt_from_sinful_origin:
  fixes christ :: "'p"
    and naturallyAffected feels suffers owesPain ruledByPassion :: "'p \<Rightarrow> bool"
  assumes "naturallyAffected christ"
    "feels christ"
    "\<forall> p. naturallyAffected p \<longrightarrow> feels p \<longrightarrow> suffers p"
    "\<not> owesPain christ"
    "\<not> ruledByPassion christ"
  shows "suffers christ \<and> \<not> (\<forall> p. suffers p \<longrightarrow> owesPain p) \<and> \<not> (\<forall> p. suffers p \<longrightarrow> ruledByPassion p)"
proof -
  have h: "suffers christ" using assms(1,2,3) by blast
  note distinctions = excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone[where christ=christ and suffers=suffers and owesPain=owesPain and ruledByPassion=ruledByPassion, OF h assms(4,5)]
  from h distinctions show ?thesis by blast
qed

lemma exemption_from_sinful_conception_removes_all_necessity_of_pain_if_sinful_conception_is_its_only_source:
  fixes christ :: "'p"
    and conceivedInFault necessitated :: "'p \<Rightarrow> bool"
  assumes "\<not> conceivedInFault christ"
    "\<forall> p. necessitated p \<longrightarrow> conceivedInFault p"
  shows "\<not> necessitated christ"
  using assms by blast

lemma natural_necessity_and_obligation_arising_from_guilt_have_distinct_grounds_for_pain:
  fixes christ :: "'p"
    and passible naturallyLiable penalDebt guilty :: "'p \<Rightarrow> bool"
  assumes "passible christ"
    "\<forall> p. passible p \<longrightarrow> naturallyLiable p"
    "\<not> guilty christ"
    "\<forall> p. penalDebt p \<longrightarrow> guilty p"
  shows "(naturallyLiable christ \<and> \<not> penalDebt christ) \<and> \<not> (\<forall> p. naturallyLiable p \<longrightarrow> penalDebt p)"
  using assms by blast

lemma the_martyrs_example_eliminates_all_pain_only_if_relief_by_contemplation_at_its_maximum_is_complete:
  fixes christ :: "'p"
    and highestLove maximumRelief feelsPain :: "'p \<Rightarrow> bool"
  assumes "highestLove christ"
    "\<forall> p. highestLove p \<longrightarrow> maximumRelief p"
    "\<forall> p. maximumRelief p \<longrightarrow> \<not> feelsPain p"
  shows "\<not> feelsPain christ"
  using assms by blast

lemma mental_fruition_need_not_cancel_sensory_pain_when_the_delight_does_not_overflow_to_the_senses:
  fixes joy injury overflow pain :: "bool"
  assumes "joy"
    "injury"
    "\<not> overflow"
    "injury \<longrightarrow> \<not> overflow \<longrightarrow> pain"
  shows "(joy \<and> pain) \<and> \<not> (joy \<longrightarrow> \<not> pain)"
  using assms by blast

lemma isaiahs_sorrow_bearing_attests_real_pain_on_the_reading_that_the_burden_was_truly_understood_as_felt:
  fixes burden :: "'e"
    and borne painOfOthers trulyFelt :: "'e \<Rightarrow> bool"
  assumes "borne burden \<and> painOfOthers burden"
    "\<forall> e. borne e \<longrightarrow> painOfOthers e \<longrightarrow> trulyFelt e"
  shows "\<exists> e. trulyFelt e \<and> borne e"
  using assms by blast

lemma a_denial_of_all_sorrow_follows_from_isaiah_only_if_the_predicate_ranges_over_every_sensitive_beginning_of_sorrow:
  fixes sorrow troubling :: "'m \<Rightarrow> bool"
  assumes "\<forall> m. \<not> troubling m"
    "\<forall> m. sorrow m \<longrightarrow> troubling m"
  shows "\<not> (\<exists> m. sorrow m)"
  using assms by blast

lemma a_beginning_of_sorrow_in_matthew_can_be_true_without_its_domination_of_rational_judgment:
  fixes garden :: "'m"
    and beginning affect dominates :: "'m \<Rightarrow> bool"
  assumes "beginning garden"
    "\<forall> m. beginning m \<longrightarrow> affect m"
    "\<not> dominates garden"
  shows "(affect garden \<and> \<not> dominates garden) \<and> \<not> (\<forall> m. beginning m \<longrightarrow> dominates m)"
  using assms by blast

lemma the_just_person_can_never_grieve_if_only_inalienable_virtue_counts_as_his_good:
  fixes loss good virtue :: "'g \<Rightarrow> bool"
    and grieves :: "bool"
  assumes "grieves \<longrightarrow> (\<exists> g. good g \<and> loss g)"
    "\<forall> g. good g \<longrightarrow> virtue g"
    "\<forall> g. virtue g \<longrightarrow> \<not> loss g"
  shows "\<not> grieves"
  using assms by blast

lemma the_loss_of_a_secondary_bodily_good_can_be_grieved_while_the_primary_good_of_reason_is_undisturbed:
  fixes bodily :: "'g"
    and secondary lost :: "'g \<Rightarrow> bool"
    and sensoryGrief disturbsReason :: "bool"
  assumes "secondary bodily \<and> lost bodily"
    "\<forall> g. secondary g \<longrightarrow> lost g \<longrightarrow> sensoryGrief"
    "\<not> disturbsReason"
  shows "(sensoryGrief \<and> \<not> disturbsReason) \<and> \<not> (sensoryGrief \<longrightarrow> disturbsReason)"
  using assms by blast

lemma calling_every_sorrow_an_evil_excludes_it_from_christ_only_if_the_evil_is_of_the_sort_excluded:
  fixes sorrow evil admitted :: "'m \<Rightarrow> bool"
  assumes "\<forall> m. sorrow m \<longrightarrow> evil m"
    "\<forall> m. evil m \<longrightarrow> \<not> admitted m"
  shows "\<forall> m. sorrow m \<longrightarrow> \<not> admitted m"
  using assms by blast

lemma a_sorrow_that_follows_right_reason_can_be_an_affliction_without_being_a_fault:
  fixes grief :: "'m"
    and sorrow fitting affliction fault :: "'m \<Rightarrow> bool"
  assumes "sorrow grief \<and> fitting grief"
    "\<forall> m. sorrow m \<longrightarrow> affliction m"
    "\<forall> m. fitting m \<longrightarrow> \<not> fault m"
  shows "(affliction grief \<and> \<not> fault grief) \<and> \<not> (\<forall> m. sorrow m \<longrightarrow> fault m)"
  using assms by blast

lemma willing_the_passion_excludes_sorrow_if_the_same_respect_determines_every_relevant_volition:
  fixes passion :: "'e"
    and offeredWillingly unwilled sorrow :: "'e \<Rightarrow> bool"
  assumes "offeredWillingly passion"
    "\<forall> e. offeredWillingly e \<longrightarrow> \<not> unwilled e"
    "\<forall> e. sorrow e \<longrightarrow> unwilled e"
  shows "\<not> sorrow passion"
  using assms by blast

lemma the_passion_can_be_willed_for_redemption_while_in_itself_a_natural_object_of_aversion_and_sorrow:
  fixes passion :: "'e"
    and redemption :: "'g"
    and harmful recoils grieves :: "'e \<Rightarrow> bool"
    and leadsTo chosenFor :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "harmful passion"
    "\<forall> e. harmful e \<longrightarrow> recoils e"
    "\<forall> e. recoils e \<longrightarrow> grieves e"
    "leadsTo passion redemption"
    "\<forall> e. leadsTo e redemption \<longrightarrow> chosenFor e redemption"
  shows "grieves passion \<and> chosenFor passion redemption"
  using assms by blast

lemma the_garden_saying_and_ambroses_human_attribution_support_a_real_sorrow_in_the_assumed_soul:
  fixes christ :: "'p"
    and testifiesSorrow sorrowAsMan trulySorrowful :: "'p \<Rightarrow> bool"
  assumes "testifiesSorrow christ"
    "\<forall> p. testifiesSorrow p \<longrightarrow> sorrowAsMan p"
    "\<forall> p. sorrowAsMan p \<longrightarrow> trulySorrowful p"
  shows "sorrowAsMan christ \<and> trulySorrowful christ"
  using assms by blast

end
