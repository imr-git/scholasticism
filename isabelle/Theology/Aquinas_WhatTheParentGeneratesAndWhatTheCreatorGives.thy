theory Aquinas_WhatTheParentGeneratesAndWhatTheCreatorGives
  imports Aquinas_TheGenerationOfTheAnimalAndThePowerOfItsInstrument Lombard_Rib_And_Immortality_Arguments
begin

lemma counting_jacobs_descendants_under_the_name_souls_need_not_ascribe_their_intellective_principles_to_him:
  fixes child :: "'human"
    and counted descended intellectualOriginInJacob :: "'human \<Rightarrow> bool"
  assumes "counted child"
    "\<forall> x. counted x \<longrightarrow> descended x"
    "\<not> intellectualOriginInJacob child"
  shows "(counted child \<and> descended child) \<and> \<not> (\<forall> x. counted x \<longrightarrow> intellectualOriginInJacob x)"
  using assms by blast

lemma a_sensory_operation_at_an_earlier_stage_does_not_fix_the_origin_of_the_intellectual_principle_present_at_completion:
  fixes early finalForm :: "'form"
    and senses thinks :: "'form \<Rightarrow> bool"
  assumes "senses early \<and> \<not> thinks early"
    "senses finalForm \<and> thinks finalForm"
  shows "(senses early \<and> senses finalForm \<and> early \<noteq> finalForm) \<and> \<not> (\<forall> f g. senses f \<longrightarrow> senses g \<longrightarrow> f = g)"
  using assms by metis

lemma the_unity_of_the_living_product_does_not_require_that_independent_and_instrumental_causes_supply_the_same_form:
  fixes lower higher :: "'agent"
    and child :: "'product"
    and prepares confers :: "'agent \<Rightarrow> 'product \<Rightarrow> bool"
  assumes "prepares lower child"
    "confers higher child"
    "\<not> confers lower child"
  shows "(\<exists> x y. prepares x child \<and> confers y child \<and> x \<noteq> y) \<and> \<not> (\<forall> a p. prepares a p \<longrightarrow> confers a p)"
  using assms by metis

lemma a_parents_having_a_child_of_the_same_species_does_not_settle_which_agent_creates_the_childs_intellective_soul:
  fixes parent offspring :: "'human"
    and species :: "'human \<Rightarrow> 'kind"
    and generates createsSoul :: "'human \<Rightarrow> 'human \<Rightarrow> bool"
  assumes "generates parent offspring"
    "\<forall> p c. generates p c \<longrightarrow> species p = species c"
    "\<not> createsSoul parent offspring"
  shows "(generates parent offspring \<and> species parent = species offspring) \<and> \<not> (\<forall> p c. generates p c \<longrightarrow> createsSoul p c)"
  using assms by blast

lemma the_objection_about_an_unlawful_union_requires_that_creating_a_child_entail_endorsement_of_the_parents_fault:
  fixes givingLife wrongAct :: "'deed"
    and causes approves :: "'deed \<Rightarrow> bool"
  assumes "causes givingLife"
    "\<not> approves wrongAct"
  shows "\<not> (causes givingLife \<longrightarrow> approves wrongAct) \<and> (causes givingLife \<and> \<not> approves wrongAct)"
  using assms by blast

lemma gennadiuss_denial_of_seminal_propagation_of_the_rational_soul_is_compatible_with_the_bodys_derivation_from_the_parents:
  fixes child :: "'human"
    and bodily inheritedSoul immediate :: "'human \<Rightarrow> bool"
  assumes "bodily child"
    "immediate child"
    "\<forall> p. immediate p \<longrightarrow> \<not> inheritedSoul p"
  shows "(bodily child \<and> \<not> inheritedSoul child) \<and> \<not> (\<forall> p. bodily p \<longrightarrow> inheritedSoul p)"
  using derivation_of_the_body_does_not_entail_derivation_of_the_soul[where eve=child and derivedBody=bodily and derivedSoul=inheritedSoul and immediate=immediate, OF assms] assms by blast

lemma an_immaterial_operation_blocks_seminal_production_and_the_subsistence_premise_specifies_the_mode_of_origin:
  fixes soul :: "'principle"
    and subsists immaterial seminal created :: "'principle \<Rightarrow> bool"
  assumes "subsists soul"
    "\<forall> x. subsists x \<longrightarrow> immaterial x"
    "\<forall> x. seminal x \<longrightarrow> \<not> immaterial x"
    "\<forall> x. subsists x \<longrightarrow> seminal x \<or> created x"
  shows "(immaterial soul \<and> \<not> seminal soul \<and> created soul) \<and> \<not> (\<forall> x. subsists x \<longrightarrow> seminal x)"
  using the_subsistent_intellectual_soul_exceeds_the_power_of_bodily_generation[where soul=soul and subsistentIntellect=subsists and immaterial=immaterial and generatedByBodilyPower=seminal, OF assms(1-3)] assms by blast

lemma synecdoche_can_count_the_whole_person_by_a_part_name_without_assigning_every_part_the_origin_predicated_of_the_person:
  fixes person soul :: "'referent"
    and genealogical namedSoul :: "'referent \<Rightarrow> bool"
  assumes "namedSoul person \<and> namedSoul soul"
    "genealogical person"
    "\<not> genealogical soul"
  shows "(person \<noteq> soul \<and> namedSoul person \<and> genealogical person) \<and> \<not> (\<forall> x. namedSoul x \<longrightarrow> genealogical x)"
  using assms by metis

lemma an_immanent_operation_requires_a_principle_in_its_living_subject_but_does_not_establish_three_simultaneous_souls:
  fixes first last :: "'stage"
    and lower higher :: "'form"
    and principle :: "'stage \<Rightarrow> 'form"
    and operates :: "'stage \<Rightarrow> bool"
  assumes "operates first \<and> operates last"
    "principle first = lower"
    "principle last = higher"
    "lower \<noteq> higher"
  shows "(operates first \<and> operates last \<and> first \<noteq> last) \<and> \<not> (\<exists> t. principle t = lower \<and> principle t = higher)"
  using assms by metis

lemma a_single_numerical_form_cannot_first_be_of_one_substantial_species_and_then_of_another_if_its_species_is_invariant:
  fixes early late :: "'form"
    and kind :: "'form \<Rightarrow> 'species"
  assumes "kind early \<noteq> kind late"
  shows "early \<noteq> late \<and> \<not> (early = late \<and> kind early \<noteq> kind late)"
  using assms by metis

lemma continuous_improvement_of_an_already_actual_subject_satisfies_the_alteration_account_and_excludes_substantial_generation_on_the_stated_criteria:
  fixes growth :: "'change"
    and gradual sameActual alters losesForm substantial :: "'change \<Rightarrow> bool"
  assumes "gradual growth \<and> sameActual growth"
    "\<forall> x. gradual x \<longrightarrow> sameActual x \<longrightarrow> alters x"
    "\<not> losesForm growth"
    "\<forall> x. substantial x \<longrightarrow> losesForm x"
  shows "(alters growth \<and> \<not> substantial growth) \<and> \<not> (\<forall> x. alters x \<longrightarrow> substantial x)"
  using assms by blast

lemma a_later_subsisting_intellective_form_and_a_prior_nonsubsistent_form_cannot_be_identical_or_both_remain_as_one_form:
  fixes early last :: "'form"
    and subsists lasts feeds senses thinks :: "'form \<Rightarrow> bool"
  assumes "\<not> subsists early"
    "subsists last \<and> feeds last \<and> senses last \<and> thinks last"
    "lasts last"
    "\<forall> x y. lasts x \<longrightarrow> lasts y \<longrightarrow> x = y"
  shows "(early \<noteq> last \<and> \<not> lasts early) \<and> (feeds last \<and> senses last \<and> thinks last)"
  using assms by metis

lemma an_added_perfection_that_depends_entirely_on_a_perishing_subject_cannot_account_for_the_survival_of_the_intellect:
  fixes later :: "'time"
    and subject intellect :: "'time \<Rightarrow> bool"
  assumes "\<not> subject later"
    "intellect later"
  shows "(intellect later \<and> \<not> subject later) \<and> \<not> (\<forall> t. intellect t \<longrightarrow> subject t)"
  using assms by blast

lemma higher_and_subordinate_causes_can_converge_on_one_product_while_reaching_its_form_and_its_material_disposition_by_different_acts:
  fixes lower higher :: "'agent"
    and child :: "'product"
    and serves :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and disposes confers :: "'agent \<Rightarrow> 'product \<Rightarrow> bool"
  assumes "serves lower higher"
    "disposes lower child"
    "confers higher child"
    "\<not> confers lower child"
  shows "(\<exists> a b. serves a b \<and> disposes a child \<and> confers b child) \<and> lower \<noteq> higher"
  using assms by metis

lemma the_generation_of_a_child_in_the_parents_species_can_be_explained_through_preparation_for_the_form_of_that_species:
  fixes parent child :: "'human"
    and prepares :: "'human \<Rightarrow> 'human \<Rightarrow> bool"
    and receives human :: "'human \<Rightarrow> bool"
  assumes "prepares parent child"
    "receives child"
    "\<forall> p c. human p \<longrightarrow> prepares p c \<longrightarrow> receives c \<longrightarrow> human c"
    "human parent"
  shows "human child \<and> (\<exists> p. human p \<and> prepares p child)"
  using assms by blast

lemma creating_the_childs_nature_and_withholding_approval_from_the_parents_fault_give_two_separate_objects_of_judgment:
  fixes parent child :: "'human"
    and wrong givingLife :: "'work"
    and responsible :: "'human \<Rightarrow> 'work \<Rightarrow> bool"
    and authors approves :: "'work \<Rightarrow> bool"
    and blame :: "'human \<Rightarrow> bool"
  assumes "responsible parent wrong"
    "\<not> responsible child wrong"
    "\<forall> p. blame p \<longleftrightarrow> responsible p wrong"
    "authors givingLife"
    "\<not> approves givingLife"
  shows "(blame parent \<and> \<not> blame child) \<and> (authors givingLife \<and> \<not> approves givingLife) \<and> \<not> (\<forall> a. authors a \<longrightarrow> approves a)"
  using divine_formation_of_the_child_and_the_fault_attributed_to_the_parents_action_have_distinct_objects[where parent=parent and child=child and adultery=wrong and formation=givingLife and responsible=responsible and authorOfNature=authors and endorsesFault=approves and blame=blame, OF assms] by blast

end
