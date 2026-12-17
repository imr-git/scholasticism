theory Aquinas_TheConstitutionOfTheSoulAndTheFormByWhichItKnowsABody
  imports Aquinas_TheBuriedStoneTheChangingRiverAndTheObjectOfNaturalScience
begin

lemma forming_an_image_from_the_souls_own_resources_need_not_make_its_essence_the_total_content_of_the_image:
  fixes first second :: "'image"
    and subject :: "'image \<Rightarrow> 'subject"
    and content :: "'image \<Rightarrow> 'body"
  assumes "subject first = subject second"
    "content first \<noteq> content second"
  shows "first \<noteq> second \<and> \<not> (\<exists> readOff. \<forall> i. readOff (subject i) = content i)"
  using assms by metis

lemma a_capacity_for_stones_and_for_other_sensible_forms_need_not_be_a_material_composition_of_the_things_themselves:
  fixes stone :: "'object"
    and intelligible understood materialPart :: "'object \<Rightarrow> bool"
  assumes "understood stone \<and> \<not> materialPart stone"
    "\<forall> x. understood x \<longrightarrow> intelligible x"
  shows "(intelligible stone \<and> \<not> materialPart stone) \<and> \<not> (\<forall> x. understood x \<longrightarrow> materialPart x)"
  using assms by blast

lemma a_shared_generic_perfection_does_not_entail_possession_of_every_specific_perfection_of_what_is_lower:
  fixes soul body :: "'being"
    and common specific :: "'feature"
    and has :: "'being \<Rightarrow> 'feature \<Rightarrow> bool"
  assumes "has soul common \<and> has body common"
    "has body specific \<and> \<not> has soul specific"
  shows "common \<noteq> specific \<and> \<not> (\<forall> f. has body f \<longrightarrow> has soul f)"
  using assms by blast

lemma the_sensory_route_to_knowledge_of_a_body_differs_from_the_minds_route_to_its_own_incorporeal_nature:
  fixes body mind :: "'object"
    and graspedBySense known investigatedByMind :: "'object \<Rightarrow> bool"
  assumes "graspedBySense body \<and> known body"
    "investigatedByMind mind \<and> known mind \<and> \<not> graspedBySense mind"
  shows "body \<noteq> mind \<and> (\<exists> x. known x \<and> \<not> graspedBySense x) \<and> \<not> (\<forall> x. known x \<longrightarrow> graspedBySense x)"
  using assms by blast

lemma the_material_principles_of_bone_do_not_determine_its_formula_without_the_ratio_of_their_combination:
  fixes bone other :: "'compound"
    and ingredients :: "'compound \<Rightarrow> 'elements"
    and structureOf :: "'compound \<Rightarrow> 'ratio"
  assumes "ingredients bone = ingredients other"
    "structureOf bone \<noteq> structureOf other"
  shows "bone \<noteq> other \<and> \<not> (\<exists> infer. \<forall> x. infer (ingredients x) = structureOf x)"
  using assms by metis

lemma the_fire_outside_the_soul_counters_the_rule_that_material_identity_with_an_object_suffices_to_know_it:
  fixes fire :: "'being"
    and hasFire knowsFire :: "'being \<Rightarrow> bool"
  assumes "hasFire fire"
    "\<not> knowsFire fire"
  shows "(\<exists> x. hasFire x \<and> \<not> knowsFire x) \<and> \<not> (\<forall> x. hasFire x \<longrightarrow> knowsFire x)"
  using assms by blast

lemma being_physically_affected_by_heat_is_not_yet_receiving_a_form_in_the_cognitive_mode_of_touch:
  fixes plant animal :: "'subject"
    and heated sensesHeat :: "'subject \<Rightarrow> bool"
  assumes "heated plant \<and> \<not> sensesHeat plant"
    "heated animal \<and> sensesHeat animal"
  shows "plant \<noteq> animal \<and> (\<exists> x. heated x \<and> sensesHeat x) \<and> \<not> (\<forall> x. heated x \<longrightarrow> sensesHeat x)"
  using assms by blast

lemma distinct_particular_presentations_can_support_one_intelligible_nature_after_individuating_conditions_are_left_aside:
  fixes thisBody thatBody :: "'presentation"
    and here :: "'presentation \<Rightarrow> 'condition"
    and knownKind :: "'presentation \<Rightarrow> 'essence"
  assumes "here thisBody \<noteq> here thatBody"
    "knownKind thisBody = knownKind thatBody"
  shows "(thisBody \<noteq> thatBody \<and> knownKind thisBody = knownKind thatBody) \<and> \<not> (\<forall> x y. knownKind x = knownKind y \<longrightarrow> here x = here y)"
  using assms by blast

lemma comprehending_every_effect_through_ones_own_essence_requires_the_comprehensive_causality_reserved_to_god:
  fixes god soul angel :: "'intellect"
    and knowsAllByEssence containsAll :: "'intellect \<Rightarrow> bool"
  assumes "\<forall> x. knowsAllByEssence x \<longrightarrow> containsAll x"
    "\<forall> x. containsAll x \<longrightarrow> x = god"
    "soul \<noteq> god \<and> angel \<noteq> god"
    "containsAll god"
  shows "(\<not> knowsAllByEssence soul \<and> \<not> knowsAllByEssence angel) \<and> (\<exists> x. containsAll x) \<and> (\<forall> x. knowsAllByEssence x \<longrightarrow> x = god)"
  proof -
  have s: "\<not> knowsAllByEssence soul" using knowledge_of_all_through_essence_is_unique_to_the_first_cause[where god=god and soul=soul and knowsAllByEssence=knowsAllByEssence and containsAllImmaterially=containsAll] assms by blast
  have a: "\<not> knowsAllByEssence angel" using assms by blast
  show ?thesis using s a assms by blast
qed

lemma a_subject_can_be_formed_by_an_image_while_retaining_an_office_that_judges_between_images:
  fixes thinker :: "'subject"
    and remembered imagined :: "'image"
    and bears judges :: "'subject \<Rightarrow> 'image \<Rightarrow> bool"
    and accurate :: "'image \<Rightarrow> bool"
  assumes "bears thinker remembered \<and> bears thinker imagined"
    "judges thinker remembered \<and> judges thinker imagined"
    "accurate remembered \<and> \<not> accurate imagined"
  shows "remembered \<noteq> imagined \<and> (\<exists> i. bears thinker i \<and> judges thinker i \<and> \<not> accurate i) \<and> \<not> (\<forall> i. bears thinker i \<longrightarrow> accurate i)"
  using assms by blast

lemma a_faculty_can_be_in_potency_to_all_its_objects_while_one_of_them_is_not_actually_known:
  fixes learned unlearned :: "'object"
    and inRange knows :: "'object \<Rightarrow> bool"
  assumes "\<forall> x. inRange x"
    "knows learned \<and> \<not> knows unlearned"
  shows "(\<exists> x. inRange x \<and> knows x) \<and> (\<exists> x. inRange x \<and> \<not> knows x) \<and> \<not> (\<forall> x. inRange x \<longrightarrow> knows x)"
  using assms by blast

lemma a_finite_likeness_can_match_a_common_feature_while_a_universal_causal_exemplar_matches_every_relevant_feature:
  fixes common difference :: "'feature"
    and creature lower divine :: "'feature \<Rightarrow> bool"
  assumes "creature common \<and> lower common"
    "lower difference \<and> \<not> creature difference"
    "\<forall> f. lower f \<longrightarrow> divine f"
  shows "(creature common \<and> divine common) \<and> (divine difference \<and> \<not> creature difference) \<and> \<not> (\<forall> f. lower f \<longrightarrow> creature f)"
  using assms by blast

end
