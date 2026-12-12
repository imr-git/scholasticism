theory Aquinas_TheObjectAndTheMediumOfMorningAndEveningKnowledge
  imports Aquinas_TheSixWorksAndTheMeaningOfMorningAndEvening
begin

lemma the_singularity_of_the_scriptural_day_entails_singularity_of_act_only_if_each_day_is_assigned_one_injective_cognitive_occasion:
  fixes morning evening :: "'person"
    and dayOf medium :: "'person \<Rightarrow> 'kind"
  assumes "dayOf morning = dayOf evening"
    "\<forall> a b. dayOf a = dayOf b \<longrightarrow> a = b"
  shows "morning = evening \<and> medium morning = medium evening"
  using assms by blast

lemma unbroken_morning_contemplation_would_exclude_every_distinct_concurrent_operation_under_an_unrestricted_one_operation_rule:
  fixes morning evening :: "'kind"
    and activeAt :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> t. activeAt morning t"
    "\<forall> t x y. activeAt x t \<longrightarrow> activeAt y t \<longrightarrow> x = y"
    "morning \<noteq> evening"
  shows "\<forall> t. \<not> activeAt evening t"
  using assms by blast

lemma extending_the_displacement_of_the_partial_to_every_lesser_cognition_would_make_the_lesser_and_the_more_perfect_incompatible:
  fixes morning evening :: "'kind"
    and clarity :: "'kind \<Rightarrow> nat"
    and present :: "'kind \<Rightarrow> bool"
  assumes "clarity evening < clarity morning"
    "present morning"
    "\<forall> x y. clarity x < clarity y \<longrightarrow> present y \<longrightarrow> \<not> present x"
  shows "\<not> present evening \<and> morning \<noteq> evening"
  using assms by (metis less_irrefl)

lemma augustines_comparative_estimate_excludes_identifying_the_two_acts_under_a_single_unchanging_measure_of_clarity:
  fixes inWord inNature :: "'kind"
    and clarity :: "'kind \<Rightarrow> nat"
  assumes "clarity inNature < clarity inWord"
  shows "inNature \<noteq> inWord \<and> \<not> (clarity inWord \<le> clarity inNature)"
  using assms by auto

lemma a_real_nature_can_be_the_object_of_knowledge_through_an_innate_form_without_being_the_source_from_which_that_form_was_abstracted:
  fixes angel :: "'person"
    and form :: "'kind"
    and naturalForm abstracted connatural representsActual :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and reliesOnSense :: "'person \<Rightarrow> bool"
  assumes "naturalForm form angel"
    "representsActual form angel"
    "\<forall> f. naturalForm f angel \<longrightarrow> abstracted f angel \<or> connatural f angel"
    "\<forall> f. abstracted f angel \<longrightarrow> reliesOnSense angel"
    "\<not> reliesOnSense angel"
  shows "(connatural form angel \<and> representsActual form angel) \<and> \<not> abstracted form angel"
  using connatural_species_without_sensory_abstraction[where angel=angel and naturalForm=naturalForm and abstracted=abstracted and connatural=connatural and needsSense=reliesOnSense] assms by blast

lemma a_single_act_of_vision_in_the_word_can_reach_both_the_exemplar_and_the_created_things_own_being:
  fixes exemplar realized :: "'person"
    and word :: "'kind"
    and revealed :: "'person \<Rightarrow> bool"
    and through :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and actFor :: "'kind \<Rightarrow> nat"
    and sees :: "'person \<Rightarrow> nat \<Rightarrow> bool"
  assumes "exemplar \<noteq> realized"
    "revealed exemplar \<and> revealed realized"
    "\<forall> x. revealed x \<longrightarrow> through x word"
    "\<forall> x f. through x f \<longrightarrow> sees x (actFor f)"
  shows "(\<exists> a. sees exemplar a \<and> sees realized a) \<and> exemplar \<noteq> realized"
  using one_form_can_unite_several_objects_in_an_act[where word=word and inWord=revealed and through=through and actOf=actFor and seenInAct=sees] assms by blast

lemma two_cognitions_of_one_creature_through_the_uncreated_word_and_an_innate_form_are_distinct_under_individuation_by_medium:
  fixes morning evening :: "'person"
    and medium :: "'person \<Rightarrow> 'kind"
    and word innate :: "'kind"
    and objectOf :: "'person \<Rightarrow> 'kind"
  assumes "medium morning = word"
    "medium evening = innate"
    "word \<noteq> innate"
    "objectOf morning = objectOf evening"
  shows "morning \<noteq> evening \<and> \<not> (\<forall> x y. objectOf x = objectOf y \<longrightarrow> x = y)"
  using distinguishing_acts_by_their_cognitive_media[where morning=morning and evening=evening and medium=medium and word=word and innate=innate] assms by blast

lemma counting_one_work_in_one_day_does_not_impose_one_cognitive_act_for_that_work:
  fixes morning evening :: "'person"
    and medium objectOf :: "'person \<Rightarrow> 'kind"
    and word innate :: "'kind"
  assumes "medium morning = word"
    "medium evening = innate"
    "word \<noteq> innate"
    "objectOf morning = objectOf evening"
  shows "objectOf morning = objectOf evening \<and> \<not> (\<forall> x y. objectOf x = objectOf y \<longrightarrow> x = y)"
  using two_cognitions_of_one_creature_through_the_uncreated_word_and_an_innate_form_are_distinct_under_individuation_by_medium[where morning=morning and evening=evening and medium=medium and objectOf=objectOf and word=word and innate=innate] assms by blast

lemma the_concurrent_intention_of_an_end_and_its_means_gives_a_counterexample_to_the_exclusion_of_all_ordered_concurrent_acts:
  fixes endAct meansAct evening morning :: "'kind"
    and related :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and timeOf :: "'kind \<Rightarrow> nat"
  assumes "related meansAct endAct \<and> meansAct \<noteq> endAct"
    "related evening morning"
    "\<forall> x y. related x y \<longrightarrow> timeOf x = timeOf y"
  shows "timeOf evening = timeOf morning \<and> \<not> (\<forall> x y. timeOf x = timeOf y \<longrightarrow> x = y)"
  using assms by blast

lemma vision_displaces_faith_under_the_description_of_what_is_unseen_while_two_grounds_for_the_same_conclusion_can_survive_together:
  fixes object :: "'person"
    and stronger weaker :: "'kind"
    and sees believesAsUnseen :: "'person \<Rightarrow> bool"
    and grounds :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and strength :: "'kind \<Rightarrow> nat"
  assumes "sees object"
    "\<forall> x. believesAsUnseen x \<longrightarrow> \<not> sees x"
    "grounds stronger object \<and> grounds weaker object"
    "strength weaker < strength stronger"
  shows "\<not> believesAsUnseen object \<and> \<not> (\<forall> x y p. strength x < strength y \<longrightarrow> grounds y p \<longrightarrow> \<not> grounds x p)"
  using assms by blast

end
