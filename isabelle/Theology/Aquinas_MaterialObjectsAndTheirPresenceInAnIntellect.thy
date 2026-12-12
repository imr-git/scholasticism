theory Aquinas_MaterialObjectsAndTheirPresenceInAnIntellect
  imports Aquinas_NaturalKnowledgeByACreatedImageAndTheVisionOfGod
begin

lemma a_lower_object_is_excluded_only_if_knowing_it_requires_its_natural_substance_to_perfect_the_higher_knower:
  fixes material known perfectsBySubstance :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. material x \<longrightarrow> \<not> perfectsBySubstance x"
    "\<forall> x. known x \<longrightarrow> perfectsBySubstance x"
  shows "(\<forall> x. material x \<longrightarrow> \<not> known x) \<and> \<not> (\<exists> x. material x \<and> known x)"
  using assms by blast

lemma identifying_intellectual_vision_with_substantial_presence_would_leave_an_immaterial_knower_no_route_to_material_objects:
  fixes material intellectual imaginary sensory known subsistsInMind :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. material x \<longrightarrow> \<not> subsistsInMind x"
    "\<forall> x. intellectual x \<longrightarrow> subsistsInMind x"
    "\<forall> x. \<not> imaginary x \<and> \<not> sensory x"
    "\<forall> x. known x \<longrightarrow> intellectual x \<or> imaginary x \<or> sensory x"
  shows "\<forall> x. material x \<longrightarrow> \<not> known x"
  using assms by blast

lemma the_letters_the_imagined_neighbour_and_the_love_grasped_in_one_command_are_three_distinct_objects_of_attention:
  fixes letters neighbour love :: "'kind"
    and presentToEye pictured understood :: "'kind \<Rightarrow> bool"
  assumes "presentToEye letters"
    "\<not> presentToEye neighbour \<and> pictured neighbour"
    "understood love \<and> \<not> pictured love"
  shows "(letters \<noteq> neighbour \<and> neighbour \<noteq> love) \<and> \<not> (\<forall> x. understood x \<longrightarrow> pictured x) \<and> \<not> (\<forall> x. pictured x \<longrightarrow> presentToEye x)"
  using assms by metis

lemma the_absence_of_sense_and_imagination_excludes_knowledge_of_materials_only_if_their_mode_in_nature_exhausts_the_sources_of_intelligibility:
  fixes material actualInNature sensed pictured known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. material x \<longrightarrow> \<not> actualInNature x"
    "\<forall> x. \<not> sensed x \<and> \<not> pictured x"
    "\<forall> x. known x \<longrightarrow> actualInNature x \<or> sensed x \<or> pictured x"
  shows "\<not> (\<exists> x. material x \<and> known x)"
  using assms by blast

lemma an_inclusion_of_the_objects_of_human_intellect_in_angelic_range_transfers_the_material_witness_without_transferring_a_human_faculty:
  fixes thing :: "'kind"
    and material human angelic byHumanAbstraction byAngelicAbstraction :: "'kind \<Rightarrow> bool"
  assumes "material thing \<and> human thing"
    "\<forall> x. human x \<longrightarrow> angelic x"
    "byHumanAbstraction thing"
    "\<not> byAngelicAbstraction thing"
  shows "(material thing \<and> angelic thing) \<and> \<not> (\<forall> x. byHumanAbstraction x \<longrightarrow> byAngelicAbstraction x)"
  using assms by blast

lemma a_unified_divine_exemplar_and_many_received_angelic_forms_can_represent_the_same_material_objects_under_different_modes:
  fixes first second :: "'person"
    and divineForm angelicForm :: "'person \<Rightarrow> 'kind"
    and material :: "'person \<Rightarrow> bool"
  assumes "material first \<and> material second"
    "divineForm first = divineForm second"
    "angelicForm first \<noteq> angelicForm second"
  shows "(\<exists> x y. material x \<and> material y \<and> divineForm x = divineForm y \<and> angelicForm x \<noteq> angelicForm y) \<and> first \<noteq> second"
  using assms by metis

lemma an_immaterial_receiver_can_know_a_material_nature_through_an_intelligible_form_provided_for_that_object:
  fixes material known :: "'person \<Rightarrow> bool"
    and formOf :: "'person \<Rightarrow> 'kind"
    and accessible :: "'kind \<Rightarrow> bool"
    and represents :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. material x \<longrightarrow> represents (formOf x) x"
    "\<forall> x. material x \<longrightarrow> accessible (formOf x)"
    "\<forall> f x. accessible f \<longrightarrow> represents f x \<longrightarrow> known x"
  shows "\<forall> x. material x \<longrightarrow> known x \<and> (\<exists> f. accessible f \<and> represents f x)"
  using immaterial_knowledge_of_material_objects[where material=material and speciesOf=formOf and intelligibleForAngel=accessible and represents=represents] assms by blast

lemma the_species_can_actualize_the_knower_even_if_the_material_substance_it_represents_cannot_inhere_in_the_knower:
  fixes species body :: "'kind"
    and present actualizes :: "'kind \<Rightarrow> bool"
    and represents :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "present species \<and> represents species body"
    "\<not> present body"
    "\<forall> x. present x \<longrightarrow> actualizes x"
  shows "(actualizes species \<and> represents species body) \<and> species \<noteq> body \<and> \<not> (\<forall> x y. actualizes x \<longrightarrow> represents x y \<longrightarrow> present y)"
  using assms by metis

lemma an_essence_present_to_the_intellect_as_known_need_not_have_its_natural_existence_in_that_same_intellect:
  fixes thing mind :: "'kind"
    and intellectuallyPresent naturallyPresent seen :: "'kind \<Rightarrow> bool"
  assumes "intellectuallyPresent thing \<and> \<not> naturallyPresent thing"
    "intellectuallyPresent mind \<and> naturallyPresent mind"
    "\<forall> x. intellectuallyPresent x \<longrightarrow> seen x"
  shows "(seen thing \<and> seen mind) \<and> thing \<noteq> mind \<and> \<not> (\<forall> x. seen x \<longrightarrow> naturallyPresent x)"
  using assms by metis

lemma one_material_nature_can_be_known_through_a_humanly_abstracted_form_and_an_angelically_connatural_form:
  fixes human angel :: "'person"
    and object :: "'kind"
    and throughAbstraction connatural :: "'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "throughAbstraction human \<and> knows human object"
    "connatural angel \<and> knows angel object"
    "\<forall> x. connatural x \<longrightarrow> \<not> throughAbstraction x"
  shows "(knows human object \<and> knows angel object) \<and> human \<noteq> angel \<and> \<not> (\<forall> x. knows x object \<longrightarrow> throughAbstraction x)"
  using assms by metis

end
