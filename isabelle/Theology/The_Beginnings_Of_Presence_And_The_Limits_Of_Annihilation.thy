theory The_Beginnings_Of_Presence_And_The_Limits_Of_Annihilation
  imports Aquinas_TertiaEucharisticPresence Faith_In_The_Institution_And_The_Mode_Of_Bodily_Presence
begin

lemma conjoining_two_present_things_would_imply_remaining_bread_if_the_conjunction_itself_persisted_after_the_change:
  fixes afterward :: "'t"
    and joined bread body :: "'t \<Rightarrow> bool"
  assumes "joined afterward"
    "\<forall> t. joined t \<longrightarrow> bread t \<and> body t"
  shows "bread afterward \<and> body afterward"
  using assms by blast

lemma power_operative_upon_bread_can_produce_a_new_terminus_without_the_bread_remaining_afterward:
  fixes before after :: "'t"
    and divinePowerActsOnBread breadSubstance bodyPresent :: "'t \<Rightarrow> bool"
  assumes "divinePowerActsOnBread before"
    "\<forall> t. divinePowerActsOnBread t \<longrightarrow> breadSubstance t"
    "bodyPresent after"
    "\<forall> t. bodyPresent t \<longrightarrow> \<not> breadSubstance t"
  shows "(breadSubstance before \<and> \<not> breadSubstance after) \<and> before \<noteq> after"
  using assms by metis

lemma the_persistence_of_baptismal_water_implies_the_persistence_of_bread_only_if_all_the_rites_share_that_feature:
  fixes baptism confirmation eucharist :: "'r"
    and remains :: "'r \<Rightarrow> bool"
  assumes "remains baptism \<and> remains confirmation"
    "\<forall> x y. remains x \<longrightarrow> remains y"
  shows "remains eucharist"
  using assms by blast

lemma the_mode_of_containing_christ_can_distinguish_the_eucharist_from_rites_whose_earthly_materials_remain:
  fixes baptism eucharist :: "'r"
    and materialRemains containsChristInThisMode :: "'r \<Rightarrow> bool"
  assumes "materialRemains baptism"
    "containsChristInThisMode eucharist"
    "\<forall> r. containsChristInThisMode r \<longrightarrow> \<not> materialRemains r"
  shows "materialRemains baptism \<and> \<not> materialRemains eucharist \<and> \<not> (\<forall> x y. materialRemains x \<longrightarrow> materialRemains y)"
  using assms by blast

lemma the_many_grains_figure_would_require_remaining_bread_substance_if_only_that_substance_could_support_the_sign:
  fixes after :: "'t"
    and signifiesUnity breadRemains :: "'t \<Rightarrow> bool"
  assumes "signifiesUnity after"
    "\<forall> t. signifiesUnity t \<longrightarrow> breadRemains t"
  shows "breadRemains after"
  using assms by blast

lemma the_appearance_that_recalls_one_bread_can_sustain_the_unity_sign_without_entailing_remaining_bread_substance:
  fixes before after :: "'t"
    and substance appearance body signifiesUnity :: "'t \<Rightarrow> bool"
  assumes "substance before"
    "appearance after"
    "body after"
    "\<forall> t. body t \<longrightarrow> \<not> substance t"
    "\<forall> t. appearance t \<longrightarrow> signifiesUnity t"
  shows "signifiesUnity after \<and> \<not> (\<forall> t. appearance t \<longrightarrow> substance t)"
proof -
  have prior: "substance before \<and> \<not> (\<forall>t. appearance t \<longrightarrow> substance t)"
    by (rule the_enduring_appearance_after_consecration_does_not_make_bread_and_body_contemporaneous_substances[where before=before and after=after and breadSubstance=substance and breadAppearance=appearance and bodyPresent=body, OF assms(1-4)])
  from prior assms(2,5) show ?thesis by blast
qed

lemma an_outward_bread_figure_and_a_true_interior_gift_can_be_predicated_of_the_same_eucharistic_action:
  fixes rite :: "'r"
    and outward bySpirit figure trueGift :: "'r \<Rightarrow> bool"
  assumes "outward rite"
    "bySpirit rite"
    "\<forall> r. outward r \<longrightarrow> figure r"
    "\<forall> r. bySpirit r \<longrightarrow> trueGift r"
  shows "(figure rite \<and> trueGift rite) \<and> \<not> (\<forall> r. figure r \<longrightarrow> \<not> trueGift r)"
  by (rule the_interior_truth_and_the_outward_figure_of_one_eucharistic_action_can_coexist_on_radbertuss_account[where celebration=rite and outwardFigure=outward and bodyBySpirit=bySpirit and figure=figure and trueGift=trueGift, OF assms(1-4)])

lemma continued_presence_in_heaven_rules_out_the_local_arrival_branch_and_leaves_conversion:
  fixes altar :: "'e"
    and begins moves converts remains leavesHeaven :: "'e \<Rightarrow> bool"
  assumes "begins altar"
    "\<forall> e. begins e \<longrightarrow> moves e \<or> converts e"
    "\<forall> e. moves e \<longrightarrow> leavesHeaven e"
    "\<not> leavesHeaven altar"
    "\<forall> e. converts e \<longrightarrow> \<not> remains e"
  shows "converts altar \<and> \<not> remains altar"
proof -
  have noMove: "\<not> moves altar" using assms(3,4) by blast
  show ?thesis by (rule new_presence_without_local_arrival_requires_conversion_under_the_given_alternatives[where consecration=altar and beginsPresence=begins and localArrival=moves and conversion=converts and breadRemains=remains, OF assms(1,2) noMove assms(5)])
qed

lemma the_absence_of_any_place_for_bread_implies_it_no_longer_exists_as_bread_but_the_proposed_two_options_need_an_exhaustive_rule:
  fixes located :: "'p \<Rightarrow> bool"
    and persists annihilated resolved :: "bool"
  assumes "\<forall> p. \<not> located p"
    "persists \<longrightarrow> (\<exists> p. located p)"
    "\<not> persists \<longrightarrow> annihilated \<or> resolved"
  shows "\<not> persists \<and> (annihilated \<or> resolved)"
  using assms by blast

lemma loss_of_the_original_kind_at_every_location_is_compatible_with_a_positive_result_of_change:
  fixes change :: "'e"
    and formerKindPersists positiveTerm annihilated :: "'e \<Rightarrow> bool"
  assumes "\<not> formerKindPersists change"
    "positiveTerm change"
    "\<forall> e. annihilated e \<longrightarrow> \<not> positiveTerm e"
  shows "\<not> formerKindPersists change \<and> \<not> annihilated change \<and> \<not> (\<forall> e. \<not> formerKindPersists e \<longrightarrow> annihilated e)"
  using assms by blast

lemma ordinary_succession_of_forms_in_matter_reaches_this_change_only_if_it_is_of_the_same_kind:
  fixes altar :: "'e"
    and ordinaryFormalChange retainedPotentially :: "'e \<Rightarrow> bool"
  assumes "ordinaryFormalChange altar"
    "\<forall> e. ordinaryFormalChange e \<longrightarrow> retainedPotentially e"
  shows "retainedPotentially altar"
  using assms by blast

lemma successive_forms_in_a_common_subject_cannot_cover_a_change_that_lacks_such_a_subject:
  fixes altar :: "'e"
    and formSuccession commonSubject wholeConversion :: "'e \<Rightarrow> bool"
  assumes "wholeConversion altar"
    "\<forall> e. wholeConversion e \<longrightarrow> \<not> commonSubject e"
    "\<forall> e. formSuccession e \<longrightarrow> commonSubject e"
  shows "wholeConversion altar \<and> \<not> formSuccession altar"
  using assms by blast

lemma excluded_middle_on_the_former_bread_does_not_itself_say_whether_the_change_has_a_positive_terminus:
  fixes breadPersists annihilated :: "bool"
  assumes "\<not> breadPersists"
    "\<not> breadPersists \<longrightarrow> annihilated"
  shows "annihilated"
  using assms by blast

lemma the_positive_terminus_of_the_conversion_excludes_annihilation_even_when_the_former_bread_no_longer_exists:
  fixes change :: "'e"
    and converted annihilated positiveTerm breadPersists :: "'e \<Rightarrow> bool"
  assumes "converted change"
    "\<forall> e. converted e \<longrightarrow> positiveTerm e"
    "\<forall> e. annihilated e \<longrightarrow> \<not> positiveTerm e"
    "\<not> breadPersists change"
  shows "(\<not> breadPersists change \<and> positiveTerm change) \<and> \<not> annihilated change"
proof
  show "\<not> breadPersists change \<and> positiveTerm change" using assms(1,2,4) by blast
  show "\<not> annihilated change" by (rule conversion_into_a_positive_terminus_excludes_simple_annihilation[where change=change and convertsIntoBody=converted and simpleAnnihilation=annihilated and hasPositiveTerminus=positiveTerm, OF assms(1-3)])
qed

lemma augustines_account_of_divine_causation_is_applied_to_rule_out_an_act_terminating_in_nonbeing:
  fixes rite :: "'e"
    and divineAct tendencyToNonbeing annihilates :: "'e \<Rightarrow> bool"
  assumes "divineAct rite"
    "\<forall> e. divineAct e \<longrightarrow> \<not> tendencyToNonbeing e"
    "\<forall> e. annihilates e \<longrightarrow> tendencyToNonbeing e"
  shows "\<not> annihilates rite"
  using assms by blast

lemma the_absence_of_an_intermediate_state_blocks_a_resolution_into_elements_between_bread_and_body:
  fixes earlier complete bread body intermediate :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. earlier t \<or> complete t"
    "\<forall> t. earlier t \<longrightarrow> bread t"
    "\<forall> t. complete t \<longrightarrow> body t"
    "\<forall> t. intermediate t \<longrightarrow> \<not> bread t \<and> \<not> body t"
  shows "\<not> (\<exists> t. intermediate t)"
  using assms by blast

end
