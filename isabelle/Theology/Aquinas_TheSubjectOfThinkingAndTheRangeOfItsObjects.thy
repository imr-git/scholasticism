theory Aquinas_TheSubjectOfThinkingAndTheRangeOfItsObjects
  imports Aquinas_TheFirstPrincipleOfLifeAndTheInstrumentsOfItsActs
begin

lemma reserving_this_particular_thing_to_the_complete_composite_rules_out_the_soul_under_that_description:
  fixes soul human :: "'kind"
    and complete subsists :: "'kind \<Rightarrow> bool"
  assumes "complete human"
    "\<not> complete soul"
    "\<forall> x. subsists x \<longrightarrow> complete x"
  shows "human \<noteq> soul \<and> \<not> subsists soul"
  using assms by metis

lemma withholding_all_operations_from_the_soul_would_exclude_subsistence_if_every_subsistent_has_an_operation:
  fixes soul :: "'person"
    and subsists :: "'person \<Rightarrow> bool"
    and exercises :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. subsists x \<longrightarrow> (\<exists> f. exercises x f)"
    "\<forall> f. \<not> exercises soul f"
  shows "\<not> subsists soul \<and> \<not> (\<exists> f. exercises soul f)"
  using assms by blast

lemma requiring_a_bodily_image_for_every_human_understanding_would_exclude_subsistence_if_every_such_requirement_were_organic_execution:
  fixes thinking needsImage usesBody independentlyExercised :: "'kind \<Rightarrow> bool"
    and subsists :: "bool"
  assumes "\<forall> f. thinking f \<longrightarrow> needsImage f"
    "\<forall> f. needsImage f \<longrightarrow> usesBody f"
    "\<forall> f. usesBody f \<longrightarrow> \<not> independentlyExercised f"
    "subsists \<longrightarrow> (\<exists> f. thinking f \<and> independentlyExercised f)"
  shows "(\<forall> f. thinking f \<longrightarrow> usesBody f) \<and> \<not> subsists"
  using assms by blast

lemma requiring_an_image_in_ones_conception_of_the_mind_does_not_add_extension_to_the_mind_itself:
  fixes mind :: "'kind"
    and presentToItself imaginedWithBulk bodily :: "'kind \<Rightarrow> bool"
  assumes "presentToItself mind"
    "imaginedWithBulk mind"
    "\<not> bodily mind"
  shows "(presentToItself mind \<and> imaginedWithBulk mind \<and> \<not> bodily mind) \<and> \<not> (\<forall> x. imaginedWithBulk x \<longrightarrow> bodily x)"
  using assms by blast

lemma a_fixed_bitter_taste_or_a_coloured_glass_can_obscure_a_difference_in_what_is_presented:
  fixes sweet bitter :: "'kind"
    and appearance :: "'kind \<Rightarrow> 'person"
  assumes "sweet \<noteq> bitter"
    "appearance sweet = appearance bitter"
  shows "\<not> (\<exists>recover :: 'person \<Rightarrow> 'kind. (\<forall> x. recover (appearance x) = x))"
  using assms by metis

lemma knowing_every_bodily_nature_excludes_both_a_determinate_bodily_organ_and_a_bodily_intellect_under_the_obstruction_principle:
  fixes mind :: "'person"
    and bodily byOrgan :: "'person \<Rightarrow> bool"
    and canKnow :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. canKnow mind x"
    "\<forall> p. bodily p \<or> byOrgan p \<longrightarrow> (\<exists> x. \<not> canKnow p x)"
  shows "\<not> bodily mind \<and> \<not> byOrgan mind"
  using assms by blast

lemma the_way_of_operating_supports_subsistence_when_intellect_has_an_act_which_the_body_does_not_share_as_its_organ:
  fixes mind :: "'person"
    and bodily byOrgan ownAct subsists :: "'person \<Rightarrow> bool"
    and canKnow :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. canKnow mind x"
    "\<forall> p. bodily p \<or> byOrgan p \<longrightarrow> (\<exists> x. \<not> canKnow p x)"
    "\<forall> p. \<not> byOrgan p \<longrightarrow> ownAct p"
    "\<forall> p. ownAct p \<longrightarrow> subsists p"
  shows "\<not> bodily mind \<and> ownAct mind \<and> subsists mind"
  proof -
  note h = knowing_every_bodily_nature_excludes_both_a_determinate_bodily_organ_and_a_bodily_intellect_under_the_obstruction_principle[where mind=mind and bodily=bodily and byOrgan=byOrgan and canKnow=canKnow, OF assms(1,2)]
  show ?thesis using h assms(3,4) by blast
qed

lemma a_part_with_its_own_subsistence_still_falls_short_of_completeness_in_the_human_species:
  fixes soul :: "'kind"
    and subsists fitted part complete :: "'kind \<Rightarrow> bool"
  assumes "subsists soul"
    "fitted soul"
    "\<forall> x. fitted x \<longrightarrow> part x"
    "\<forall> x. part x \<longrightarrow> \<not> complete x"
  shows "(subsists soul \<and> part soul \<and> \<not> complete soul) \<and> \<not> (\<forall> x. subsists x \<longrightarrow> complete x)"
  using assms by blast

lemma an_operation_assigned_to_the_person_through_a_part_can_also_be_predicated_derivatively_of_that_part:
  fixes eye heat :: "'kind"
    and byMeans partActs :: "'kind \<Rightarrow> bool"
  assumes "byMeans eye \<and> byMeans heat"
    "partActs eye \<and> \<not> partActs heat"
  shows "(eye \<noteq> heat \<and> byMeans eye \<and> byMeans heat) \<and> \<not> (\<forall> x. byMeans x \<longrightarrow> partActs x)"
  using assms by metis

lemma a_subsistent_animal_needing_an_external_sensible_object_refutes_the_inference_from_object_dependence_to_nonsubsistence:
  fixes animal :: "'person"
    and colour :: "'kind"
    and subsists :: "'person \<Rightarrow> bool"
    and needsExternal :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "subsists animal"
    "needsExternal animal colour"
  shows "(\<exists> p x. subsists p \<and> needsExternal p x) \<and> \<not> (\<forall> p x. needsExternal p x \<longrightarrow> \<not> subsists p)"
  using assms by blast

end
