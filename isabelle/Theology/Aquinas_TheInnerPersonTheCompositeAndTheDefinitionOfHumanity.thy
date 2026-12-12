theory Aquinas_TheInnerPersonTheCompositeAndTheDefinitionOfHumanity
  imports Aquinas_SensationIntellectAndTheLifeOfTheAnimal Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments
begin

lemma inward_renewal_and_outward_decay_distinguish_two_respects_in_pauls_sentence_without_identifying_either_with_the_whole:
  fixes inner outer :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and renewed :: "'kind \<Rightarrow> bool"
  assumes "bearer inner = bearer outer"
    "renewed inner \<and> \<not> renewed outer"
  shows "(inner \<noteq> outer \<and> bearer inner = bearer outer) \<and> \<not> (\<forall> x y. bearer x = bearer y \<longrightarrow> (renewed x \<longleftrightarrow> renewed y))"
  using assms by metis

lemma a_particular_human_substance_would_be_a_person_if_particularity_alone_supplied_a_complete_hypostasis:
  fixes soul :: "'kind"
    and individualSubstance person humanBeing :: "'kind \<Rightarrow> bool"
  assumes "individualSubstance soul"
    "\<forall> x. individualSubstance x \<longrightarrow> person x"
    "\<forall> x. person x \<longrightarrow> humanBeing x"
  shows "person soul \<and> humanBeing soul"
  using assms by blast

lemma varros_definition_joins_body_and_soul_as_the_two_horses_together_constitute_the_pair:
  fixes body soul whole :: "'kind"
    and partOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "partOf body whole \<and> partOf soul whole"
    "\<forall> x y. partOf x y \<longrightarrow> x \<noteq> y"
    "body \<noteq> soul"
  shows "(body \<noteq> whole \<and> soul \<noteq> whole \<and> body \<noteq> soul) \<and> (\<exists> x y. partOf x whole \<and> partOf y whole \<and> x \<noteq> y)"
  using assms by blast

lemma common_matter_can_enter_a_species_definition_without_any_one_individuals_designated_matter_entering_it:
  fixes socrates other :: "'person"
    and material :: "'person \<Rightarrow> 'kind"
    and fleshAndBone :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. fleshAndBone (material p)"
    "material socrates \<noteq> material other"
  shows "(fleshAndBone (material socrates) \<and> fleshAndBone (material other)) \<and> \<not> (\<exists> m. (\<forall> p. material p = m))"
  using assms by metis

lemma the_human_who_senses_cannot_be_identical_to_the_soul_alone_when_sensation_belongs_to_the_composite:
  fixes human soul :: "'person"
    and seeing :: "'kind"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "acts human seeing"
    "\<not> acts soul seeing"
  shows "(human \<noteq> soul \<and> acts human seeing) \<and> \<not> (\<forall> f. acts human f \<longrightarrow> acts soul f)"
  proof -
  note h = the_subject_of_sensation_is_more_than_the_soul_alone[where person=human and soul=soul and sight=seeing and carries=acts, OF assms]
  show ?thesis using h assms by blast
qed

lemma attributing_a_governors_act_to_the_city_does_not_identify_the_city_with_its_governor:
  fixes ruler city :: "'person"
    and council actOfCity :: "'kind"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "acts ruler council \<and> acts city council"
    "acts city actOfCity \<and> \<not> acts ruler actOfCity"
  shows "(ruler \<noteq> city \<and> acts ruler council \<and> acts city council) \<and> \<not> (\<forall> f. acts city f \<longrightarrow> acts ruler f)"
  using assms by metis

lemma calling_the_mind_the_inner_person_does_not_by_itself_supply_an_inner_set_of_bodily_organs:
  fixes tertullian aquinas :: "'kind"
    and namesInner attributesOrgans :: "'kind \<Rightarrow> bool"
  assumes "namesInner tertullian \<and> namesInner aquinas"
    "attributesOrgans tertullian \<and> \<not> attributesOrgans aquinas"
  shows "(tertullian \<noteq> aquinas \<and> namesInner aquinas \<and> \<not> attributesOrgans aquinas) \<and> \<not> (\<forall> r. namesInner r \<longrightarrow> attributesOrgans r)"
  using assms by metis

lemma the_separate_souls_individual_subsistence_does_not_make_it_a_complete_human_person_in_aquinass_sense:
  fixes soul :: "'kind"
    and separate rational substantial fitted part complete person :: "'kind \<Rightarrow> bool"
  assumes "separate soul \<and> rational soul \<and> substantial soul \<and> fitted soul"
    "\<forall> x. fitted x \<longrightarrow> part x"
    "\<forall> x. part x \<longrightarrow> \<not> complete x"
    "\<forall> x. person x \<longrightarrow> complete x"
  shows "(substantial soul \<and> part soul \<and> \<not> person soul) \<and> \<not> (\<forall> x. substantial x \<longrightarrow> person x)"
  proof -
  note h = present_separation_does_not_remove_the_souls_natural_aptitude_for_union_as_a_part[where soul=soul and separated=separate and rational=rational and substantial=substantial and fittedForUnion=fitted and properPart=part and complete=complete and person=person, OF assms]
  show ?thesis using h by blast
qed

lemma the_pain_and_rest_in_luke_can_be_accepted_without_taking_every_bodily_image_as_evidence_of_an_inner_organ:
  fixes dreamer :: "'kind"
    and rich lazarus :: "'person"
    and seemsToWalk image isBody :: "'kind \<Rightarrow> bool"
    and pained atRest :: "'person \<Rightarrow> bool"
  assumes "seemsToWalk dreamer"
    "\<forall> x. seemsToWalk x \<longrightarrow> image x"
    "\<not> isBody dreamer"
    "pained rich \<and> atRest lazarus"
  shows "(pained rich \<and> atRest lazarus \<and> image dreamer) \<and> \<not> (\<forall> s. image s \<longrightarrow> isBody s)"
  proof -
  have p: "pained rich" and r: "atRest lazarus" using assms by auto
  note h = the_certain_contrast_of_the_rich_man_and_lazarus_does_not_settle_the_corporeal_interpretation_of_the_images[where dreamingSoul=dreamer and richMan=rich and lazarus=lazarus and appearsToWalk=seemsToWalk and bodyLikeness=image and isBody=isBody and inPain=pained and atRest=atRest, OF assms(1,2,3) p r]
  show ?thesis using h assms(1,2) by blast
qed

end
