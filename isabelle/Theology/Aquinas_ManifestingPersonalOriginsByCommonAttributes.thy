theory Aquinas_ManifestingPersonalOriginsByCommonAttributes
  imports Aquinas_PersonalNounsPredicatedOfOneDivineNature
begin

lemma exclusive_possession_and_a_greater_share_are_two_distinct_misreadings_of_an_appropriation:
  fixes father son :: "'person"
    and measure :: "'person \<Rightarrow> nat"
    and bears :: "'person \<Rightarrow> bool"
  assumes "son \<noteq> father"
    "bears father \<and> bears son"
    "measure son = measure father"
  shows "\<not> (\<forall> p. bears p \<longrightarrow> p = father) \<and> \<not> (measure son < measure father)"
  using assms by auto

lemma the_identification_of_an_appropriated_attribute_with_the_form_of_another_person_would_erase_their_distinction:
  fixes father son :: "'person"
    and formOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "son \<noteq> father"
    "\<forall> f p. formOf f p \<longrightarrow> f = p"
  shows "\<not> formOf son father \<and> \<not> (\<forall> p q. p \<noteq> q \<longrightarrow> formOf p q)"
  using assms by blast

lemma opposite_priorities_in_one_strict_order_cannot_jointly_ground_an_appropriation:
  fixes common personal :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "prior common personal"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "\<not> prior personal common \<and> \<not> (prior common personal \<and> prior personal common)"
  using assms by blast

lemma pauls_naming_christ_power_and_wisdom_uses_a_personal_reference_without_removing_those_perfections_from_the_father:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and power wisdom :: "'kind \<Rightarrow> bool"
    and namedChrist :: "'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "power (nature father)"
    "wisdom (nature son)"
    "namedChrist son"
    "father \<noteq> son"
  shows "(namedChrist son \<and> power (nature son) \<and> wisdom (nature son)) \<and> wisdom (nature father) \<and> \<not> (\<forall> p. wisdom (nature p) \<longrightarrow> p = son)"
  using appropriation_leaves_common_perfections_entire[where father=father and son=son and nature=nature and power=power and wisdom=wisdom, OF assms(1-3)] assms by blast

lemma an_attribute_known_from_creatures_can_illustrate_a_revealed_personal_property_without_demonstrating_it:
  fixes perfection origin :: "'kind"
    and natural byEffects shared personal revealed :: "'kind \<Rightarrow> bool"
    and illustrates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. natural k \<longrightarrow> byEffects k"
    "\<forall> k. byEffects k \<longrightarrow> shared k"
    "\<forall> k. personal k \<longrightarrow> \<not> shared k"
    "natural perfection \<and> personal origin"
    "revealed origin"
    "illustrates perfection origin"
  shows "(shared perfection \<and> revealed origin \<and> illustrates perfection origin) \<and> \<not> natural origin \<and> \<not> (\<forall> a p. natural a \<longrightarrow> illustrates a p \<longrightarrow> natural p)"
  using the_inference_from_a_created_effect_cannot_single_out_a_personal_property_when_its_causal_power_is_common[where production=perfection and origin=origin and natural=natural and byEffects=byEffects and shared=shared and personal=personal, OF assms(1-4)] assms by blast

lemma resemblance_to_the_word_and_correction_of_bodily_weakness_are_different_reasons_to_select_an_attribute:
  fixes son father :: "'person"
    and intelligence power :: "'kind"
    and resembles corrects manifests :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "resembles intelligence son"
    "corrects power father \<and> \<not> resembles power father"
    "\<forall> x p. resembles x p \<longrightarrow> manifests x p"
    "\<forall> x p. corrects x p \<longrightarrow> manifests x p"
  shows "manifests intelligence son \<and> manifests power father \<and> \<not> (\<forall> x p. manifests x p \<longrightarrow> resembles x p)"
  using assms by blast

lemma appropriating_common_unity_to_the_father_admits_a_distinct_person_who_possesses_it_equally:
  fixes father son :: "'person"
    and unified :: "'person \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> nat"
  assumes "\<forall> p. unified p"
    "son \<noteq> father"
    "degree father = degree son"
  shows "(unified father \<and> unified son) \<and> \<not> (\<forall> p. unified p \<longrightarrow> p = father) \<and> \<not> (degree son < degree father)"
  using the_sons_possession_of_essential_unity_excludes_the_exclusive_reading_of_its_appropriation_to_the_father[where father=father and son=son and hasUnity=unified, OF assms(1,2)] assms by auto

lemma the_father_is_wise_without_deriving_his_essential_being_from_the_wisdom_he_begets:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and wise :: "'kind \<Rightarrow> bool"
    and byWisdom byBeing fatherBorn fatherMade :: "bool"
  assumes "nature father = nature son"
    "wise (nature son)"
    "byWisdom \<longrightarrow> byBeing"
    "byBeing \<longrightarrow> fatherBorn \<or> fatherMade"
    "\<not> fatherBorn"
    "\<not> fatherMade"
  shows "(wise (nature father) \<and> wise (nature son)) \<and> \<not> byBeing \<and> \<not> byWisdom"
  using wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode[where dependsForWisdom=byWisdom and dependsForBeing=byBeing and generatedByWisdom=fatherBorn and madeByWisdom=fatherMade, OF assms(3-6)] assms by metis

lemma body_color_and_colored_body_exhibit_the_two_successive_priorities_in_the_reply:
  fixes body color whiteBody common property appropriated :: "'kind"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "before body color \<and> before color whiteBody"
    "before common property \<and> before property appropriated"
    "\<forall> x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
    "\<forall> x. \<not> before x x"
  shows "(before body whiteBody \<and> body \<noteq> whiteBody) \<and> before common appropriated \<and> common \<noteq> appropriated"
  using assms by metis

end
