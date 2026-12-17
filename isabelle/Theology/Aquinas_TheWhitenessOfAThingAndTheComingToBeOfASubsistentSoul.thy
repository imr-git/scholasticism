theory Aquinas_TheWhitenessOfAThingAndTheComingToBeOfASubsistentSoul
  imports Aquinas_TheBreathOfLifeAndTheDifferenceBetweenMakingAndMaterialOrigin
begin

lemma receptivity_to_existence_is_material_in_one_respect_without_proving_that_a_substrate_existed_before_the_soul:
  fixes soul :: "'thing"
    and receptive pureAct previousMaterial :: "'thing \<Rightarrow> bool"
  assumes "receptive soul"
    "\<forall> x. pureAct x \<longrightarrow> \<not> receptive x"
    "\<not> previousMaterial soul"
  shows "(\<not> pureAct soul \<and> receptive soul) \<and> \<not> (\<forall> x. receptive x \<longrightarrow> previousMaterial x)"
  using assms by blast

lemma matter_can_be_in_potency_to_a_living_composite_without_containing_the_power_to_produce_every_form_that_actualizes_it:
  fixes body :: "'matter"
    and soul :: "'form"
    and receives activelyProduces :: "'matter \<Rightarrow> 'form \<Rightarrow> bool"
    and actualizes :: "'form \<Rightarrow> 'matter \<Rightarrow> bool"
  assumes "actualizes soul body"
    "\<forall> f m. actualizes f m \<longrightarrow> receives m f"
    "\<not> activelyProduces body soul"
  shows "(receives body soul \<and> \<not> activelyProduces body soul) \<and> \<not> (\<forall> m f. receives m f \<longrightarrow> activelyProduces m f)"
  using assms by blast

lemma extending_creation_from_one_form_to_every_form_would_remove_generated_forms_only_under_two_further_assumptions:
  fixes soul other :: "'thing"
    and form created generated :: "'thing \<Rightarrow> bool"
  assumes "form soul \<and> created soul"
    "form other \<and> generated other"
    "\<forall> x. generated x \<longrightarrow> \<not> created x"
  shows "(created soul \<and> \<not> created other) \<and> soul \<noteq> other \<and> \<not> (\<forall> x. form x \<longrightarrow> created x)"
  using assms by blast

lemma the_creation_of_the_human_in_the_image_reaches_the_intellectual_principle_under_the_stated_interpretation_of_genesis:
  fixes human soul :: "'thing"
    and imageBy createdAsImage made :: "'thing \<Rightarrow> bool"
    and principleOf :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "createdAsImage human"
    "principleOf soul human \<and> imageBy soul"
    "\<forall> x p. createdAsImage x \<longrightarrow> principleOf p x \<longrightarrow> imageBy p \<longrightarrow> made p"
  shows "(createdAsImage human \<and> made soul) \<and> (\<exists> p. principleOf p human \<and> imageBy p \<and> made p)"
  using assms by blast

lemma whiteness_begins_in_the_subject_that_becomes_white_while_the_subsistent_soul_has_its_own_act_of_being:
  fixes whiteness soul subject :: "'thing"
    and subsists properBeginning dependentBeginning :: "'thing \<Rightarrow> bool"
    and comesToHave :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "comesToHave subject whiteness \<and> \<not> subsists whiteness"
    "\<forall> x f. comesToHave x f \<longrightarrow> \<not> subsists f \<longrightarrow> dependentBeginning f"
    "\<forall> x. properBeginning x \<longleftrightarrow> subsists x"
    "subsists soul"
  shows "(dependentBeginning whiteness \<and> \<not> properBeginning whiteness) \<and> properBeginning soul \<and> whiteness \<noteq> soul"
  using assms by blast

lemma excluding_bodily_formation_and_the_transmutation_of_a_spirit_supplies_the_missing_disjunction_in_the_creation_proof:
  fixes soul :: "'thing"
    and produced bodilyOrigin spiritualOrigin created corporeal transformedSpirit :: "'thing \<Rightarrow> bool"
  assumes "produced soul"
    "\<forall> x. produced x \<longrightarrow> bodilyOrigin x \<or> spiritualOrigin x \<or> created x"
    "\<forall> x. bodilyOrigin x \<longrightarrow> corporeal x"
    "\<forall> x. spiritualOrigin x \<longrightarrow> transformedSpirit x"
    "\<not> corporeal soul"
    "\<not> transformedSpirit soul"
  shows "created soul \<and> \<not> bodilyOrigin soul \<and> \<not> spiritualOrigin soul"
  proof -
  have noBody: "\<not> bodilyOrigin soul" using assms(3,5) by blast
  have noSpirit: "\<not> spiritualOrigin soul" using assms(4,6) by blast
  have made: "created soul" using a_subsistent_soul_comes_to_be_without_preexisting_matter[where soul=soul and produced=produced and generatedBodily=bodilyOrigin and transformedSpiritually=spiritualOrigin and created=created, OF assms(1,2) noBody noSpirit] .
  show ?thesis using made noBody noSpirit by blast
qed

lemma the_souls_essence_and_its_participated_existence_can_be_simultaneous_under_a_relation_of_reception:
  fixes essence existence :: "'thing"
    and firstAt :: "'thing \<Rightarrow> nat"
    and receives :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "receives essence existence"
    "firstAt essence = firstAt existence"
  shows "(receives essence existence \<and> \<not> firstAt essence < firstAt existence) \<and> \<not> (\<forall> x y. receives x y \<longrightarrow> firstAt x < firstAt y)"
  using assms by (metis less_irrefl)

lemma even_a_hypothesized_spiritual_matter_of_the_soul_would_require_a_different_form_to_ground_transmutation:
  fixes present :: "'form"
    and replaceableBy :: "'form \<Rightarrow> bool"
    and corruptible :: "bool"
  assumes "\<forall> f. f \<noteq> present \<longrightarrow> replaceableBy f \<longrightarrow> corruptible"
    "\<not> corruptible"
  shows "(\<forall> f. replaceableBy f \<longrightarrow> f = present) \<and> \<not> (\<exists> f. f \<noteq> present \<and> replaceableBy f)"
  using assms by blast

lemma a_form_whose_being_exceeds_bodily_capacity_cannot_be_educed_from_that_bodys_own_potential:
  fixes soul :: "'form"
    and educed withinCapacity dependsOnBody subsistsApart receivable :: "'form \<Rightarrow> bool"
  assumes "\<forall> f. educed f \<longrightarrow> withinCapacity f"
    "\<forall> f. withinCapacity f \<longrightarrow> dependsOnBody f"
    "\<forall> f. dependsOnBody f \<longrightarrow> \<not> subsistsApart f"
    "subsistsApart soul"
    "receivable soul"
  shows "(\<not> educed soul \<and> \<not> withinCapacity soul) \<and> \<not> (\<forall> f. receivable f \<longrightarrow> educed f)"
  using assms by blast

lemma the_subsistent_form_and_the_form_that_only_begins_with_its_composite_do_not_satisfy_the_equal_reason_premise:
  fixes soul ordinary :: "'thing"
    and form subsists properlyBecomes :: "'thing \<Rightarrow> bool"
  assumes "form soul \<and> form ordinary"
    "subsists soul \<and> \<not> subsists ordinary"
    "\<forall> x. properlyBecomes x \<longleftrightarrow> subsists x"
  shows "(properlyBecomes soul \<and> \<not> properlyBecomes ordinary) \<and> \<not> (\<forall> x y. form x \<longrightarrow> form y \<longrightarrow> (properlyBecomes x \<longleftrightarrow> properlyBecomes y))"
  using assms by blast

end
