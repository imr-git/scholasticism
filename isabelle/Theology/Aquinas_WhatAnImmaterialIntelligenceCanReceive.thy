theory Aquinas_WhatAnImmaterialIntelligenceCanReceive
  imports Aquinas_AnIntellectualCreatureAndTheLimitsOfItsNature
begin

lemma classifying_a_substance_by_genus_and_difference_gives_two_material_principles_only_under_a_uniform_constitutive_reading:
  fixes angel :: "'kind"
    and genusBasis differenceBasis :: "'kind \<Rightarrow> 'kind"
    and inGenus compound :: "'kind \<Rightarrow> bool"
  assumes "inGenus angel"
    "\<forall> x. inGenus x \<longrightarrow> genusBasis x \<noteq> differenceBasis x"
    "\<forall> x. inGenus x \<longrightarrow> genusBasis x \<noteq> differenceBasis x \<longrightarrow> compound x"
  shows "(genusBasis angel \<noteq> differenceBasis angel) \<and> compound angel"
  using assms by blast

lemma receiving_and_underlying_would_imply_matter_if_there_were_only_one_way_to_receive_a_form:
  fixes angel form :: "'kind"
    and receives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and underlies material :: "'kind \<Rightarrow> bool"
  assumes "receives angel form \<and> underlies angel"
    "\<forall> x q. receives x q \<longrightarrow> underlies x \<longrightarrow> material x"
  shows "material angel \<and> \<not> (\<forall> x. underlies x \<longrightarrow> \<not> material x)"
  using assms by blast

lemma if_matter_were_the_only_ground_of_potentiality_every_immaterial_form_would_be_pure_act:
  fixes angel god :: "'kind"
    and hasMatter pureAct :: "'kind \<Rightarrow> bool"
  assumes "angel \<noteq> god"
    "\<forall> x. pureAct x \<longrightarrow> x = god"
    "\<forall> x. \<not> hasMatter x \<longrightarrow> pureAct x"
  shows "\<not> pureAct angel \<and> \<not> (\<not> hasMatter angel)"
  using assms by blast

lemma a_finite_angel_would_require_matter_if_every_kind_of_limitation_were_material_contraction:
  fixes angel :: "'kind"
    and created finite receivedInMatter :: "'kind \<Rightarrow> bool"
  assumes "created angel"
    "\<forall> x. created x \<longrightarrow> finite x"
    "\<forall> x. finite x \<longrightarrow> receivedInMatter x"
  shows "finite angel \<and> receivedInMatter angel"
  using assms by blast

lemma the_dionysian_description_of_the_first_minds_excludes_matter_in_them_on_the_stated_reading_of_immaterial:
  fixes angel :: "'kind"
    and firstMind incorporeal immaterial hasMatter :: "'kind \<Rightarrow> bool"
  assumes "firstMind angel"
    "\<forall> x. firstMind x \<longrightarrow> incorporeal x \<and> immaterial x"
    "\<forall> x. immaterial x \<longrightarrow> \<not> hasMatter x"
  shows "(incorporeal angel \<and> immaterial angel) \<and> \<not> hasMatter angel"
  using assms by blast

lemma a_common_predicate_and_a_differentia_do_not_by_logic_alone_identify_two_distinct_constituents:
  fixes angel body ground :: "'person"
    and broad special :: "'kind"
    and applies :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and basis :: "'kind \<Rightarrow> 'person"
  assumes "(applies broad angel \<and> applies broad body) \<and> (applies special angel \<and> \<not> applies special body)"
    "basis broad = ground \<and> basis special = ground"
  shows "(broad \<noteq> special \<and> basis broad = basis special) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> basis x \<noteq> basis y)"
  using assms by metis

lemma the_same_piece_cannot_serve_as_the_subject_of_opposed_spiritual_and_bodily_forms_while_distinct_pieces_invoke_quantity:
  fixes spiritPart bodilyPart :: "'kind"
    and spiritual corporeal quantified :: "'kind \<Rightarrow> bool"
    and piecesOfOne :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "spiritual spiritPart \<and> corporeal bodilyPart"
    "\<forall> x. spiritual x \<longrightarrow> \<not> corporeal x"
    "\<forall> x y. piecesOfOne x y \<longrightarrow> x \<noteq> y \<longrightarrow> quantified x"
    "\<not> quantified spiritPart"
  shows "(spiritPart \<noteq> bodilyPart \<and> \<not> piecesOfOne spiritPart bodilyPart) \<and> \<not> (spiritPart = bodilyPart \<or> piecesOfOne spiritPart bodilyPart)"
  using assms by metis

lemma the_universal_object_of_an_intellectual_act_excludes_material_reception_under_the_rule_about_individuation:
  fixes mind :: "'person"
    and form :: "'kind"
    and understandsUniversally receivesAsIndividual :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intrinsicMatter :: "'person \<Rightarrow> bool"
  assumes "understandsUniversally mind form"
    "\<forall> x f. understandsUniversally x f \<longrightarrow> \<not> receivesAsIndividual x f"
    "\<forall> x f. intrinsicMatter x \<longrightarrow> understandsUniversally x f \<longrightarrow> receivesAsIndividual x f"
  shows "(understandsUniversally mind form \<and> \<not> receivesAsIndividual mind form) \<and> \<not> intrinsicMatter mind"
  using assms by blast

lemma one_mode_of_human_understanding_can_simplify_the_material_and_analyze_the_immaterial_without_mirroring_its_constitution:
  fixes material angel :: "'kind"
    and reallyComposite manyNotions :: "'kind \<Rightarrow> bool"
  assumes "reallyComposite material \<and> \<not> manyNotions material"
    "\<not> reallyComposite angel \<and> manyNotions angel"
  shows "(\<not> (\<forall> x. reallyComposite x \<longrightarrow> manyNotions x) \<and> \<not> (\<forall> x. manyNotions x \<longrightarrow> reallyComposite x)) \<and> material \<noteq> angel"
  using assms by metis

lemma a_single_determinate_grade_can_satisfy_both_a_general_and_a_specific_description:
  fixes lower :: "nat"
  shows "(lower+1 \<noteq> lower+2) \<and> ((0 < lower+1 \<and> 0 < lower+2) \<and> \<not> (\<forall>n::nat. 0 < n \<longrightarrow> n = lower+1))"
  proof -
    have d: "lower + 1 ~= lower + 2" by simp
    have p: "0 < lower + 2" by simp
    have no: "~ (ALL n::nat. 0 < n --> n = lower + 1)"
    proof
      assume general: "ALL n::nat. 0 < n --> n = lower + 1"
      have bad: "lower + 2 = lower + 1" using general[rule_format, OF p] .
      show False using d bad by simp
    qed
    show ?thesis using d no by simp
  qed

lemma knowing_fire_through_its_intelligible_form_does_not_make_the_knower_an_instance_of_fire:
  fixes thinker :: "'person"
    and fire :: "'kind"
    and knows materialReception instanceOf :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knows thinker fire"
    "\<not> instanceOf thinker fire"
    "\<forall> x f. materialReception x f \<longrightarrow> instanceOf x f"
  shows "(knows thinker fire \<and> \<not> materialReception thinker fire) \<and> \<not> (\<forall> x f. knows x f \<longrightarrow> materialReception x f)"
  using assms by blast

lemma a_subsistent_form_can_be_immaterial_yet_receptive_with_respect_to_its_own_act_of_being:
  fixes angel god :: "'kind"
    and essence existence :: "'kind \<Rightarrow> 'kind"
    and withoutMatter receivesBeing pureAct receptive potential :: "'kind \<Rightarrow> bool"
  assumes "withoutMatter angel \<and> essence angel \<noteq> existence angel"
    "essence god \<noteq> existence god \<longrightarrow> receptive (essence god)"
    "\<forall> e. receptive e \<longrightarrow> potential e"
    "\<not> potential (essence god)"
    "\<forall> x. essence x \<noteq> existence x \<longrightarrow> receivesBeing x"
    "\<forall> x. pureAct x \<longrightarrow> \<not> receivesBeing x"
  shows "(withoutMatter angel \<and> receivesBeing angel) \<and> (\<not> pureAct angel \<and> angel \<noteq> god)"
  using pure_act_excludes_an_essence_receptive_of_a_distinct_act_of_being[where essence="essence god" and being="existence god" and receptive=receptive and potential=potential] assms by metis

lemma a_form_unrestricted_by_an_individual_material_bearer_can_still_have_a_determinate_created_nature:
  fixes whiteness :: "'kind"
    and unconstrainedByBearer hasNature finiteInBeing :: "'kind \<Rightarrow> bool"
  assumes "unconstrainedByBearer whiteness \<and> hasNature whiteness"
    "\<forall> f. hasNature f \<longrightarrow> finiteInBeing f"
  shows "(unconstrainedByBearer whiteness \<and> finiteInBeing whiteness) \<and> \<not> (\<forall> f. unconstrainedByBearer f \<longrightarrow> \<not> finiteInBeing f)"
  using assms by blast

lemma power_to_continue_producing_effects_and_freedom_from_a_material_bearer_give_two_different_lower_comparisons:
  fixes sun intellect :: "'kind"
    and receivedPower continuedEffects freeOfMatter :: "'kind \<Rightarrow> bool"
  assumes "receivedPower sun \<and> continuedEffects sun"
    "\<not> freeOfMatter sun"
    "receivedPower intellect \<and> freeOfMatter intellect"
  shows "(receivedPower sun \<and> receivedPower intellect) \<and> ((continuedEffects sun \<and> \<not> freeOfMatter sun) \<and> \<not> (\<forall> x. continuedEffects x \<longrightarrow> freeOfMatter x))"
  using assms by blast

end
