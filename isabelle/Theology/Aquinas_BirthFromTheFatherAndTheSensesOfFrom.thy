theory Aquinas_BirthFromTheFatherAndTheSensesOfFrom
  imports Aquinas_WillingAnOriginAndChoosingWhatToMake
begin

lemma alien_material_and_a_persisting_subject_of_change_would_both_be_excluded_as_the_source_of_the_son:
  fixes father son :: "'person"
    and alienInSon materialOfFather fromNothing :: "bool"
  assumes "father \<noteq> son"
    "\<not> alienInSon"
    "materialOfFather \<longrightarrow> father = son"
    "alienInSon \<or> materialOfFather \<or> fromNothing"
  shows "fromNothing \<and> \<not> materialOfFather"
  using assms by blast

lemma when_material_and_active_are_the_only_available_principles_a_nonsubstrate_essence_would_have_to_be_the_agent:
  fixes essence :: "'kind"
    and fromIt material agent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. fromIt x \<longrightarrow> material x \<or> agent x"
    "\<not> material essence"
    "\<not> agent essence"
  shows "\<not> fromIt essence \<and> \<not> (material essence \<or> agent essence)"
  using assms by blast

lemma augustines_warning_against_a_common_material_stuff_applies_to_the_son_only_if_every_use_of_from_means_that_kind_of_dependency:
  fixes personTerm essenceTerm :: "'kind"
    and denotes :: "'kind \<Rightarrow> 'kind"
    and materialFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "denotes personTerm = denotes essenceTerm"
    "\<forall> a b. materialFrom a b \<longrightarrow> denotes a \<noteq> denotes b"
  shows "\<not> materialFrom personTerm essenceTerm \<and> \<not> (\<forall> a b. denotes a = denotes b \<longrightarrow> materialFrom a b)"
  using assms by blast

lemma the_argument_from_created_wisdom_depends_on_assigning_both_sayings_to_the_son_under_one_respect:
  fixes son :: "'person"
    and birthVerse creationVerse :: "'kind"
    and names :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and appliesCreated :: "'kind \<Rightarrow> bool"
    and created fromNothing :: "'person \<Rightarrow> bool"
  assumes "names birthVerse son \<and> names creationVerse son"
    "appliesCreated creationVerse"
    "\<forall> v p. appliesCreated v \<longrightarrow> names v p \<longrightarrow> created p"
    "\<forall> p. created p \<longrightarrow> fromNothing p"
  shows "created son \<and> fromNothing son"
  using assms by blast

lemma identifying_every_created_spirit_named_in_a_prophet_with_the_holy_spirit_would_assign_creation_to_him:
  fixes holy namedSpirit :: "'person"
    and prophecy :: "'kind"
    and speaksOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and created :: "'person \<Rightarrow> bool"
  assumes "speaksOf prophecy namedSpirit \<and> created namedSpirit"
    "\<forall> x. speaksOf prophecy x \<longrightarrow> x = holy"
  shows "created holy \<and> namedSpirit = holy"
  using assms by metis

lemma the_fathers_eternal_communication_of_his_own_nature_excludes_a_later_acquisition_of_equal_deity:
  fixes eternalBirth equalDeity :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. eternalBirth t"
    "\<forall> t. eternalBirth t \<longrightarrow> equalDeity t"
  shows "(\<forall> t. equalDeity t) \<and> \<not> (\<exists> earlier later. \<not> equalDeity earlier \<and> equalDeity later)"
  using assms by blast

lemma true_filiation_excludes_production_as_an_artifact_and_so_removes_creation_from_nothing_from_the_personal_origin:
  fixes son :: "'person"
    and madeFromNothing asArtifact trueSon :: "'person \<Rightarrow> bool"
  assumes "trueSon son"
    "\<forall> x. madeFromNothing x \<longrightarrow> asArtifact x"
    "\<forall> x. asArtifact x \<longrightarrow> \<not> trueSon x"
  shows "\<not> asArtifact son \<and> \<not> madeFromNothing son"
  using assms by blast

lemma one_natural_son_and_many_adopted_children_are_compatible_because_their_titles_have_different_grounds:
  fixes son adopted :: "'person"
    and naturalSon resembles childTitle :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. naturalSon p \<longleftrightarrow> p = son"
    "resembles adopted"
    "\<forall> p. naturalSon p \<or> resembles p \<longrightarrow> childTitle p"
    "son \<noteq> adopted"
  shows "(naturalSon son \<and> \<not> naturalSon adopted) \<and> (childTitle son \<and> childTitle adopted) \<and> \<not> (\<forall> p. childTitle p \<longrightarrow> naturalSon p)"
  using assms by metis

lemma the_paternal_source_is_left_after_excluding_creation_and_an_alien_nature_and_imparts_the_whole_undivided_nature:
  fixes source :: "'kind"
    and fromNothing alien paternal :: "bool"
    and partialShare whole :: "'kind \<Rightarrow> bool"
  assumes "fromNothing \<or> alien \<or> paternal"
    "\<not> fromNothing"
    "\<not> alien"
    "paternal \<longrightarrow> partialShare source \<or> whole source"
    "\<not> partialShare source"
  shows "paternal \<and> whole source \<and> \<not> partialShare source"
  using excluding_nothing_and_an_alien_source_leaves_the_paternal_source[where fromNothing=fromNothing and alienSource=alien and paternalSource=paternal] assms by blast

lemma the_unchangeable_paternal_nature_cannot_be_a_subject_receiving_a_new_form_in_generation:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and material changes :: "'kind \<Rightarrow> bool"
    and begottenFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "begottenFrom son father"
    "nature son = nature father"
    "\<forall> n. material n \<longrightarrow> changes n"
    "\<not> changes (nature father)"
  shows "(begottenFrom son father \<and> nature son = nature father) \<and> \<not> material (nature son)"
  using assms by metis

lemma the_masters_personal_paraphrase_excludes_a_second_agent_but_alone_cannot_distinguish_creation_and_generation:
  fixes father son creature :: "'person"
    and personalSource nature :: "'person \<Rightarrow> 'kind"
    and origin :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and candidate :: "'kind"
  assumes "origin son (personalSource father)"
    "\<forall> a b. origin son a \<longrightarrow> origin son b \<longrightarrow> a = b"
    "candidate \<noteq> personalSource father"
    "origin creature (personalSource father)"
    "nature creature \<noteq> nature father"
  shows "\<not> origin son candidate \<and> \<not> (\<forall> p. origin p (personalSource father) \<longrightarrow> nature p = nature father)"
  using from_the_fathers_essence_can_be_expounded_personally_without_introducing_an_additional_source_beside_the_father[where father=father and son=son and personalSource=personalSource and origin=origin and candidate=candidate] assms by blast

lemma the_house_the_knife_and_the_angel_distinguish_productive_material_and_subsisting_formal_uses_of_from:
  fixes house builder knife iron angel intellectual son paternalNature :: "'kind"
    and madeBy materialOf subsistingFormOf ofWhat :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "madeBy house builder \<and> \<not> ofWhat house builder"
    "materialOf knife iron"
    "subsistingFormOf angel intellectual"
    "subsistingFormOf son paternalNature"
    "\<forall> x y. materialOf x y \<longrightarrow> ofWhat x y"
    "\<forall> x y. subsistingFormOf x y \<longrightarrow> ofWhat x y"
  shows "(ofWhat knife iron \<and> ofWhat angel intellectual \<and> ofWhat son paternalNature) \<and> \<not> (\<forall> x y. madeBy x y \<longrightarrow> ofWhat x y)"
  using assms by blast

lemma the_personal_genitive_supplies_a_distinct_term_that_the_three_persons_collectively_cannot_each_supply_for_themselves:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "nature son = nature father"
    "fromPerson son father"
    "\<forall> p. \<not> fromPerson p p"
  shows "(nature son = nature father \<and> fromPerson son father) \<and> \<not> (\<forall> p. nature p = nature father \<longrightarrow> fromPerson p father)"
  using assms by blast

lemma wisdom_participated_by_a_creature_can_be_created_without_transferring_its_creation_to_its_uncreated_exemplar:
  fixes gift exemplar :: "'kind"
    and wisdom created :: "'kind \<Rightarrow> bool"
    and participates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "wisdom gift \<and> wisdom exemplar \<and> participates gift exemplar"
    "created gift \<and> \<not> created exemplar"
  shows "gift \<noteq> exemplar \<and> \<not> (\<forall> x y. wisdom x \<longrightarrow> wisdom y \<longrightarrow> participates x y \<longrightarrow> created x \<longrightarrow> created y)"
  using assms by metis

lemma foreseeing_a_union_with_assumed_humanity_does_not_date_the_creation_of_the_divine_person:
  fixes humanity divinity :: "'kind"
    and assumed foreseenForUnion created :: "'kind \<Rightarrow> bool"
  assumes "assumed humanity \<and> foreseenForUnion humanity"
    "created humanity \<and> \<not> created divinity"
  shows "(\<exists> x. assumed x \<and> foreseenForUnion x \<and> created x) \<and> humanity \<noteq> divinity"
  using assms by metis

lemma hilarys_two_words_for_wisdom_supply_unchanged_source_and_likeness_in_nature_from_different_comparisons:
  fixes divineBirth creation bodilyBirth :: "'kind"
    and producerUnchanged sharesNature :: "'kind \<Rightarrow> bool"
  assumes "producerUnchanged creation \<and> \<not> sharesNature creation"
    "sharesNature bodilyBirth \<and> \<not> producerUnchanged bodilyBirth"
    "producerUnchanged creation \<longrightarrow> producerUnchanged divineBirth"
    "sharesNature bodilyBirth \<longrightarrow> sharesNature divineBirth"
  shows "(producerUnchanged divineBirth \<and> sharesNature divineBirth) \<and> divineBirth \<noteq> creation \<and> divineBirth \<noteq> bodilyBirth"
  using assms by metis

lemma a_created_spirit_in_the_prophets_provides_no_creation_predicate_for_the_spirit_who_proceeds:
  fixes humanSpirit holySpirit :: "'person"
    and namedSpirit created :: "'person \<Rightarrow> bool"
  assumes "namedSpirit humanSpirit \<and> namedSpirit holySpirit"
    "created humanSpirit \<and> \<not> created holySpirit"
  shows "humanSpirit \<noteq> holySpirit \<and> \<not> (\<forall> x. namedSpirit x \<longrightarrow> created x)"
  using assms by metis

end
