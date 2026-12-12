theory Aquinas_TheFirstCompletionOfKindsAndTheCreationOfIndividualSouls
  imports Aquinas_WhatTheParentGeneratesAndWhatTheCreatorGives
begin

lemma reading_the_seventh_days_rest_as_the_end_of_every_divine_operation_conflicts_with_the_continuing_work_in_john:
  fixes latest :: "'work"
    and later divine newKind :: "'work \<Rightarrow> bool"
  assumes "later latest \<and> divine latest"
    "\<forall> w. later w \<longrightarrow> \<not> newKind w"
  shows "(divine latest \<and> \<not> newKind latest) \<and> \<not> (\<forall> w. later w \<longrightarrow> \<not> divine w)"
  using assms by blast

lemma adding_a_new_individual_of_a_represented_spiritual_kind_preserves_completion_of_the_original_kinds:
  fixes first later :: "'individual"
    and kind :: "'individual \<Rightarrow> 'species"
    and original :: "'individual \<Rightarrow> bool"
  assumes "original first \<and> \<not> original later"
    "kind first = kind later"
  shows "first \<noteq> later \<and> (\<exists> x. original x \<and> kind x = kind later) \<and> \<not> (\<forall> x y. kind x = kind y \<longrightarrow> (original x \<longleftrightarrow> original y))"
  using assms by metis

lemma survival_after_the_body_is_lost_does_not_entail_existence_before_the_body_was_given:
  fixes prior later :: "'time"
    and soul body :: "'time \<Rightarrow> bool"
  assumes "\<not> soul prior \<and> \<not> body prior"
    "soul later \<and> \<not> body later"
  shows "(soul later \<and> \<not> body later \<and> \<not> soul prior) \<and> \<not> ((soul later \<and> \<not> body later) \<longrightarrow> (soul prior \<and> \<not> body prior))"
  using assms by blast

lemma gennadiuss_formation_condition_places_this_souls_creation_at_its_infusion_and_after_the_common_beginning:
  fixes child :: "'human"
    and beginning :: "nat"
    and formed infused created :: "'human \<Rightarrow> nat"
    and bodyFromParents soulFromParents direct :: "'human \<Rightarrow> bool"
  assumes "beginning < formed child"
    "\<forall> p. formed p \<le> infused p"
    "\<forall> p. created p = infused p"
    "bodyFromParents child"
    "direct child"
    "\<forall> p. direct p \<longrightarrow> \<not> soulFromParents p"
  shows "(created child = infused child \<and> formed child \<le> created child \<and> beginning < created child) \<and> \<not> (\<forall> p. created p = beginning) \<and> \<not> soulFromParents child"
  using creation_at_infusion_excludes_both_precreation_at_a_common_beginning_and_propagation_alongside_the_body[where child=child and beginning=beginning and formed=formed and infused=infused and created=created and derivedBody=bodyFromParents and derivedSoul=soulFromParents and immediate=direct, OF assms] by blast

lemma the_accidental_union_hypothesis_cannot_preserve_both_the_substantial_unity_of_the_human_being_and_the_distinction_between_soul_and_person:
  fixes Accidental Aggregate SoulAlone :: "bool"
  assumes "Accidental \<longrightarrow> Aggregate \<or> SoulAlone"
    "\<not> Aggregate"
    "\<not> SoulAlone"
  shows "\<not> Accidental \<and> \<not> (Aggregate \<or> SoulAlone)"
  using assms by blast

lemma a_separately_created_human_soul_would_lack_the_natural_completion_presupposed_in_the_first_institution:
  fixes soul :: "'being"
    and beforeUnion complete originallyWhole :: "'being \<Rightarrow> bool"
  assumes "originallyWhole soul"
    "\<forall> x. originallyWhole x \<longrightarrow> complete x"
    "\<forall> x. beforeUnion x \<longrightarrow> \<not> complete x"
  shows "(complete soul \<and> \<not> beforeUnion soul) \<and> \<not> (\<forall> x. originallyWhole x \<longrightarrow> beforeUnion x)"
  using prior_disembodied_existence_conflicts_with_the_first_integrity_of_human_nature[where soul=soul and madeBeforeUnion=beforeUnion and naturalCompletion=complete and initiallyPerfect=originallyWhole, OF assms] assms by blast

lemma neither_an_uncaused_new_preference_nor_two_uncoordinated_choices_explains_this_particular_union:
  fixes first second :: "'occasion"
    and seeks generates :: "'occasion \<Rightarrow> bool"
  assumes "seeks first \<and> \<not> generates first"
    "generates second \<and> \<not> seeks second"
  shows "(\<exists> t. seeks t) \<and> (\<exists> t. generates t) \<and> first \<noteq> second \<and> \<not> (\<forall> t. seeks t \<longrightarrow> generates t)"
  using assms by metis

lemma imposing_union_on_an_unwilling_soul_for_which_it_is_unnatural_would_make_embodiment_a_penalty_on_the_proposed_account:
  fixes firstSoul :: "'soul"
    and united rejects unnatural violent penal :: "'soul \<Rightarrow> bool"
  assumes "united firstSoul"
    "\<forall> s. united s \<longrightarrow> rejects s \<longrightarrow> unnatural s \<longrightarrow> violent s"
    "\<forall> s. violent s \<longrightarrow> penal s"
    "\<not> penal firstSoul"
  shows "\<not> (rejects firstSoul \<and> unnatural firstSoul) \<and> \<not> violent firstSoul"
  using assms by blast

lemma the_creation_of_another_soul_of_adams_kind_can_belong_to_continuing_divine_work_after_the_first_institution:
  fixes adam later :: "'work"
    and occurs governed newKind :: "'work \<Rightarrow> bool"
    and kind :: "'work \<Rightarrow> nat"
  assumes "occurs later \<and> governed later"
    "\<forall> x. occurs x \<longrightarrow> \<not> newKind x"
    "kind later = kind adam"
    "later \<noteq> adam"
  shows "(governed later \<and> \<not> newKind later) \<and> (kind later = kind adam \<and> later \<noteq> adam) \<and> \<not> (\<forall> x. governed x \<longrightarrow> newKind x)"
  using rest_from_instituting_a_new_kind_can_coexist_with_continuing_to_govern_its_propagation[where germination=later and occurs=occurs and governed=governed and newlyInstituted=newKind, OF assms(1,2)] assms(3,4) by blast

lemma adding_one_individual_to_the_population_can_leave_the_number_of_species_unchanged:
  fixes first newcomer :: "'individual"
    and kind :: "'individual \<Rightarrow> 'species"
    and original :: "'individual \<Rightarrow> bool"
  assumes "original first"
    "\<not> original newcomer"
    "kind newcomer = kind first"
  shows "(\<exists> x. (original x \<or> x = newcomer) \<and> \<not> original x) \<and> (\<forall> k. (\<exists> x. (original x \<or> x = newcomer) \<and> kind x = k) \<longleftrightarrow> (\<exists> x. original x \<and> kind x = k))"
  using assms by metis

lemma a_separation_resulting_from_bodily_death_does_not_supply_a_reason_to_begin_the_divine_work_with_a_separated_soul:
  fixes creation death :: "'stage"
    and corrupted survives intendedInitially :: "'stage \<Rightarrow> bool"
  assumes "intendedInitially creation \<and> \<not> corrupted creation"
    "corrupted death \<and> survives death"
  shows "(survives death \<and> creation \<noteq> death) \<and> \<not> (\<forall> s. survives s \<longrightarrow> (corrupted s \<longrightarrow> corrupted creation))"
  using assms by metis

end
