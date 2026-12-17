theory Aquinas_TheLastAbstractionAndTheAngelsKnownThroughSigns
  imports Aquinas_TheLightInTheEyeAndTheProposedUnionWithASeparateIntellect
begin

lemma the_necessity_of_material_guidance_for_contemplation_does_not_make_every_material_light_a_complete_representation:
  fixes lamp :: "'sign"
    and instructs sufficesForEssence :: "'sign \<Rightarrow> bool"
    and ascends :: "bool"
  assumes "ascends"
    "ascends \<longrightarrow> instructs lamp"
    "\<not> sufficesForEssence lamp"
  shows "(instructs lamp \<and> \<not> sufficesForEssence lamp) \<and> \<not> (\<forall> s. instructs s \<longrightarrow> sufficesForEssence s)"
  using assms by blast

lemma the_damascenes_description_of_an_angel_is_available_to_a_human_while_he_reserves_knowledge_of_its_essential_limits_to_the_creator:
  fixes reader creator :: "'knower"
    and canDescribe comprehends :: "'knower \<Rightarrow> bool"
  assumes "reader \<noteq> creator"
    "canDescribe reader"
    "\<forall> k. comprehends k \<longrightarrow> k = creator"
  shows "(canDescribe reader \<and> \<not> comprehends reader) \<and> \<not> (\<forall> k. canDescribe k \<longrightarrow> comprehends k)"
  using assms by blast

lemma a_proper_act_distinguishing_one_soul_need_not_identify_the_angel_from_a_material_effect:
  fixes first second :: "'nature"
    and effect :: "'nature \<Rightarrow> 'effect"
  assumes "first \<noteq> second"
    "effect first = effect second"
  shows "\<not> (\<exists> recover. \<forall> x. recover (effect x) = x)"
  using assms by metis

lemma a_finite_excess_can_still_prevent_the_measure_of_an_effect_from_determining_the_measure_of_its_cause:
  fixes m :: "nat"
    and observed :: "nat \<Rightarrow> nat"
  assumes "observed (m + 1) = m"
    "observed (m + 2) = m"
  shows "(m < m + 1 \<and> m + 1 < m + 2) \<and> \<not> (\<forall> x y. observed x = observed y \<longrightarrow> x = y)"
  using assms by (auto, metis Suc_eq_plus1 Suc_inject n_not_Suc_n add.assoc one_add_one)

lemma the_three_comparisons_in_divine_names_limit_three_modes_of_direct_apprehension:
  fixes spirit :: "'object"
    and intelligible simple incorporeal graspBySense graspByComposition graspByShape :: "'object \<Rightarrow> bool"
  assumes "intelligible spirit \<and> simple spirit \<and> incorporeal spirit"
    "\<forall> x. intelligible x \<longrightarrow> \<not> graspBySense x"
    "\<forall> x. simple x \<longrightarrow> \<not> graspByComposition x"
    "\<forall> x. incorporeal x \<longrightarrow> \<not> graspByShape x"
  shows "\<not> (graspBySense spirit \<or> graspByComposition spirit \<or> graspByShape spirit)"
  using assms by blast

lemma avempaces_three_candidate_stopping_points_leave_a_simple_quiddity_when_the_other_two_are_excluded:
  fixes limitItem :: "'item"
    and simple inaccessible privation available separate :: "'item \<Rightarrow> bool"
  assumes "simple limitItem \<or> inaccessible limitItem \<or> privation limitItem"
    "available limitItem"
    "\<forall> x. available x \<longrightarrow> \<not> inaccessible x"
    "\<forall> x. available x \<longrightarrow> \<not> privation x"
  shows "simple limitItem \<and> ((\<forall> x. simple x \<longrightarrow> separate x) \<longrightarrow> separate limitItem)"
  using assms by blast

lemma a_kind_preserved_at_successive_abstractions_is_preserved_at_every_finite_stage_including_any_last_stage:
  fixes angel :: "'object"
    and atStage :: "nat \<Rightarrow> 'object"
    and kindOf :: "'object \<Rightarrow> 'nature"
  assumes "\<forall> n. kindOf (atStage (n + 1)) = kindOf (atStage n)"
    "kindOf angel \<noteq> kindOf (atStage 0)"
  shows "(\<forall> n. kindOf (atStage n) = kindOf (atStage 0)) \<and> (\<forall> n. atStage n \<noteq> angel)"
  proof -
  have fixed: "\<forall>n. kindOf (atStage n) = kindOf (atStage 0)"
  proof
    fix n show "kindOf (atStage n) = kindOf (atStage 0)" using assms(1) by (induction n) auto
  qed
  have preservation: "\<forall>x y. (\<exists>n. x = atStage n \<and> y = atStage 0) \<longrightarrow> kindOf x = kindOf y" using fixed by blast
  have no: "\<not> (\<exists>n. angel = atStage n \<and> atStage 0 = atStage 0)" using further_abstraction_does_not_cross_an_essential_kind_difference[OF preservation assms(2)] .
  show ?thesis using fixed no by blast
qed

lemma two_senses_of_extracting_a_quiddity_need_a_common_rule_to_carry_the_demonstration_across_them:
  fixes stone angel :: "'object"
    and materialQuiddity separateQuiddity extractable :: "'object \<Rightarrow> bool"
  assumes "materialQuiddity stone"
    "separateQuiddity angel \<and> \<not> extractable angel"
    "\<forall> x. materialQuiddity x \<longrightarrow> extractable x"
  shows "extractable stone \<and> \<not> (\<forall> x. separateQuiddity x \<longrightarrow> extractable x) \<and> \<not> materialQuiddity angel"
  using assms by blast

lemma a_likeness_can_communicate_something_true_about_an_angel_while_its_lions_shape_cannot_be_attributed_literally:
  fixes meaning lionsShape :: "'feature"
    and belongsToAngel inFigure :: "'feature \<Rightarrow> bool"
  assumes "inFigure meaning \<and> inFigure lionsShape"
    "belongsToAngel meaning"
    "\<not> belongsToAngel lionsShape"
  shows "(\<exists> x. inFigure x \<and> belongsToAngel x) \<and> (\<exists> x. inFigure x \<and> \<not> belongsToAngel x) \<and> meaning \<noteq> lionsShape"
  using assms by blast

lemma agreement_in_negative_and_relational_descriptions_can_leave_two_essential_accounts_undistinguished:
  fixes first second :: "'account"
    and reports :: "'account \<Rightarrow> 'description"
    and specific :: "'account \<Rightarrow> 'essence"
  assumes "reports first = reports second"
    "specific first \<noteq> specific second"
  shows "\<not> (\<exists> determine. \<forall> a. determine (reports a) = specific a)"
  using assms by metis

lemma awareness_of_the_soul_through_its_own_act_does_not_equally_measure_the_power_of_another_substance:
  fixes soul angel :: "'being"
    and thought :: "'act"
    and performs aware :: "'being \<Rightarrow> 'act \<Rightarrow> bool"
    and selfPresent :: "'being \<Rightarrow> bool"
    and adequate :: "'act \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "performs soul thought"
    "\<forall> x t. performs x t \<longrightarrow> aware x t"
    "\<forall> x t. performs x t \<longrightarrow> aware x t \<longrightarrow> selfPresent x"
    "adequate thought soul \<and> \<not> adequate thought angel"
  shows "selfPresent soul \<and> soul \<noteq> angel \<and> \<not> (\<forall> x. adequate thought soul \<longrightarrow> adequate thought x)"
  proof -
  have present: "selfPresent soul" using a_mind_perceives_its_existence_through_its_present_operation[OF assms(1-3)] .
  show ?thesis using present assms(4) by blast
qed

lemma the_category_of_substance_can_include_an_angel_and_a_material_thing_while_their_natural_kinds_differ_and_god_falls_outside_the_category:
  fixes stone angel god :: "'being"
    and essenceDiffers inSubstance :: "'being \<Rightarrow> bool"
    and naturalKind :: "'being \<Rightarrow> 'nature"
  assumes "essenceDiffers stone \<and> essenceDiffers angel"
    "\<forall> x. essenceDiffers x \<longrightarrow> inSubstance x"
    "naturalKind angel \<noteq> naturalKind stone"
    "\<not> inSubstance god"
  shows "(inSubstance stone \<and> inSubstance angel) \<and> naturalKind angel \<noteq> naturalKind stone \<and> angel \<noteq> god \<and> \<not> (\<forall> x. inSubstance x \<longrightarrow> naturalKind x = naturalKind stone)"
  using assms by blast

end
