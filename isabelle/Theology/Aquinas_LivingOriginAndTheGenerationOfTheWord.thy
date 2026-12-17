theory Aquinas_LivingOriginAndTheGenerationOfTheWord
  imports Aquinas_OriginWithinAnIntellectualAgent
begin

lemma material_generation_excludes_a_divine_instance_if_it_is_taken_as_the_only_kind_of_generation:
  fixes generated materialChange divine :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. generated p \<longrightarrow> materialChange p"
    "\<forall> p. divine p \<longrightarrow> \<not> materialChange p"
  shows "\<not> (\<exists> p. divine p \<and> generated p)"
  using assms by auto

lemma the_analogy_with_a_human_word_carries_over_its_nonfiliation_only_under_a_uniformity_assumption:
  fixes humanWord divineWord :: "'kind"
    and intellectual begotten :: "'kind \<Rightarrow> bool"
  assumes "intellectual humanWord \<and> intellectual divineWord"
    "\<not> begotten humanWord"
    "\<forall> p q. intellectual p \<longrightarrow> intellectual q \<longrightarrow> (begotten p \<longleftrightarrow> begotten q)"
  shows "\<not> begotten divineWord"
  using assms by auto

lemma from_the_generator_does_not_exclude_subsistence_unless_received_being_requires_a_substrate:
  fixes born fromAnother inSubject subsistent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. born p \<longrightarrow> fromAnother p"
    "\<forall> p. fromAnother p \<longrightarrow> inSubject p"
    "\<forall> p. inSubject p \<longrightarrow> \<not> subsistent p"
  shows "(\<forall> p. born p \<longrightarrow> \<not> subsistent p) \<and> \<not> (\<exists> p. born p \<and> subsistent p)"
  using assms by auto

lemma the_eternal_today_reading_of_the_psalm_precludes_a_stage_at_which_the_son_is_still_to_be_begotten:
  fixes isSon born :: "'kind \<Rightarrow> bool"
    and beforeCompletion :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. isSon t"
    "\<forall> t. isSon t \<longrightarrow> born t"
    "\<forall> t. beforeCompletion t \<longrightarrow> \<not> born t"
  shows "(\<forall> t. born t) \<and> \<not> (\<exists> t. beforeCompletion t)"
  using eternal_generation_excludes_an_unfinished_birth[where isSon=isSon and born=born, OF assms(1,2)] assms(3) by blast

lemma living_origin_and_kind_specific_likeness_supply_the_test_that_hair_and_generic_resemblance_do_not_meet:
  fixes hair worm child :: "'kind"
    and fromLiving isLiving genericLike sameKind offspring :: "'kind \<Rightarrow> bool"
  assumes "fromLiving hair \<and> \<not> isLiving hair"
    "genericLike worm \<and> \<not> sameKind worm"
    "\<forall> p. offspring p \<longrightarrow> isLiving p \<and> sameKind p"
    "offspring child"
  shows "(\<not> offspring hair \<and> \<not> offspring worm) \<and> (isLiving child \<and> sameKind child) \<and> \<not> (\<forall> p. genericLike p \<longrightarrow> offspring p)"
  using assms by auto

lemma intelligible_proceeding_qualifies_as_living_generation_when_the_word_lives_by_the_same_nature:
  fixes word :: "'kind"
    and livingFrom expresses sharesNature generation changes :: "'kind \<Rightarrow> bool"
  assumes "livingFrom word"
    "expresses word"
    "sharesNature word"
    "\<forall> p. livingFrom p \<longrightarrow> expresses p \<longrightarrow> sharesNature p \<longrightarrow> generation p"
    "\<not> changes word"
  shows "generation word \<and> \<not> changes word \<and> \<not> (\<forall> p. generation p \<longrightarrow> changes p)"
  using the_word_proceeds_by_generation[where word=word and livingFrom=livingFrom and likeness=expresses and sharesNature=sharesNature and generation=generation, OF assms(1-4)] assms(5) by blast

lemma excluding_change_from_potential_life_establishes_only_the_absence_of_material_generation:
  fixes word :: "'kind"
    and fromPotency materialBirth vitalOrigin :: "'kind \<Rightarrow> bool"
  assumes "\<not> fromPotency word"
    "\<forall> p. materialBirth p \<longrightarrow> fromPotency p"
    "vitalOrigin word"
  shows "\<not> materialBirth word \<and> \<not> (\<forall> p. vitalOrigin p \<longrightarrow> materialBirth p)"
  using assms by auto

lemma wisdoms_conception_language_and_the_human_concept_share_likeness_while_filiation_additionally_requires_nature:
  fixes humanWord divineWord :: "'kind"
    and likeness oneNature begotten :: "'kind \<Rightarrow> bool"
  assumes "likeness humanWord \<and> \<not> oneNature humanWord"
    "likeness divineWord \<and> oneNature divineWord"
    "\<forall> w. begotten w \<longleftrightarrow> likeness w \<and> oneNature w"
  shows "(likeness humanWord \<and> likeness divineWord) \<and> \<not> begotten humanWord \<and> begotten divineWord"
  using assms by auto

lemma the_origin_of_a_subsistent_person_and_the_reception_of_a_form_in_a_substrate_have_different_requirements:
  fixes father son whole :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and given inheres :: "'person \<Rightarrow> bool"
  assumes "nature son = nature father"
    "fromPerson son father"
    "\<forall> p. \<not> fromPerson father p"
    "given whole \<and> \<not> inheres whole"
  shows "(nature son = nature father \<and> fromPerson son father \<and> \<not> fromPerson father son) \<and> \<not> (\<forall> x. given x \<longrightarrow> inheres x)"
  using god_from_god_has_directed_personal_reference[where father=father and son=son and nature=nature and fromPerson=fromPerson, OF assms(1-3)] assms(4) by blast

end
