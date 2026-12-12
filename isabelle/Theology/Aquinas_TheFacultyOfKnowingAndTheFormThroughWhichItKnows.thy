theory Aquinas_TheFacultyOfKnowingAndTheFormThroughWhichItKnows
  imports Aquinas_WhatItMeansForAnAngelToSense
begin

lemma replacing_knowledge_according_to_nature_with_knowledge_through_essence_requires_an_interpretation_of_according_to:
  fixes angel :: "'person"
    and nature essence :: "'person \<Rightarrow> 'kind"
    and knownAccordingTo knownThrough :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knownAccordingTo angel (nature angel)"
    "\<forall> a f. knownAccordingTo a f \<longrightarrow> knownThrough a f"
    "nature angel = essence angel"
  shows "knownThrough angel (essence angel) \<and> knownAccordingTo angel (essence angel)"
  using assms by simp

lemma the_identity_of_knowing_and_known_in_act_implies_identity_of_substance_and_species_only_on_two_further_identifications:
  fixes facultyInAct objectInAct substance likeness :: "'kind"
  assumes "facultyInAct = objectInAct"
    "substance = facultyInAct"
  shows "(substance = likeness \<longleftrightarrow> objectInAct = likeness)"
  using assms by simp

lemma the_presence_of_higher_by_participation_and_lower_by_a_common_perfection_supports_universal_knowledge_only_if_each_presence_represents_the_object:
  fixes lower higher present represented known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. lower x \<or> higher x"
    "\<forall> x. lower x \<longrightarrow> present x"
    "\<forall> x. higher x \<longrightarrow> present x"
    "\<forall> x. present x \<longrightarrow> represented x"
    "\<forall> x. represented x \<longrightarrow> known x"
  shows "(\<forall> x. represented x) \<and> (\<forall> x. known x)"
  using assms by blast

lemma a_received_intelligible_account_distinct_from_the_knowers_nature_supplies_a_cognitive_medium_other_than_its_substance:
  fixes thing :: "'person"
    and species essence :: "'kind"
    and received :: "'kind \<Rightarrow> bool"
    and knowsThrough :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "received species \<and> knowsThrough thing species"
    "species \<noteq> essence"
  shows "(\<exists> f. received f \<and> knowsThrough thing f \<and> f \<noteq> essence) \<and> \<not> (\<forall> f. knowsThrough thing f \<longrightarrow> f = essence)"
  using assms by blast

lemma one_form_actually_received_by_matter_can_leave_another_possible_form_unrealized:
  fixes first second :: "'kind"
    and potential actual :: "'kind \<Rightarrow> bool"
  assumes "potential first \<and> potential second"
    "\<not> (actual first \<and> actual second)"
    "actual first"
  shows "(potential second \<and> \<not> actual second) \<and> \<not> (\<forall> f. potential f \<longrightarrow> actual f)"
  using assms by blast

lemma a_known_object_outside_the_representational_scope_of_the_angels_essence_requires_a_different_species:
  fixes witness :: "'person"
    and essence :: "'kind"
    and known :: "'person \<Rightarrow> bool"
    and adequate :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and knownThrough :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "known witness \<and> \<not> adequate essence witness"
    "\<forall> x f. knownThrough x f \<longrightarrow> adequate f x"
    "\<forall> x. known x \<longrightarrow> (\<exists> f. knownThrough x f)"
  shows "(\<exists> x f. knownThrough x f \<and> f \<noteq> essence) \<and> \<not> (\<forall> x. known x \<longrightarrow> knownThrough x essence)"
  using one_finite_essence_cannot_represent_every_object[where essence=essence and known=known and adequate=adequate and knownThrough=knownThrough] assms by blast

lemma the_faculty_belonging_to_the_angel_by_nature_can_use_two_distinct_forms_in_knowing_two_objects:
  fixes first second :: "'person"
    and faculty :: "'kind"
    and formOf :: "'person \<Rightarrow> 'kind"
    and byFaculty byForm :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "byFaculty first faculty \<and> byFaculty second faculty"
    "byForm first (formOf first) \<and> byForm second (formOf second)"
    "formOf first \<noteq> formOf second"
  shows "(byFaculty first faculty \<and> byFaculty second faculty) \<and> (\<exists> f g. byForm first f \<and> byForm second g \<and> f \<noteq> g) \<and> first \<noteq> second"
  using assms by metis

lemma a_single_actual_perception_can_be_common_to_the_perceptive_and_perceptible_without_identifying_the_power_and_received_form:
  fixes actOfSensing actOfSensible power likeness :: "'kind"
    and existsBefore :: "'kind \<Rightarrow> bool"
  assumes "actOfSensing = actOfSensible"
    "existsBefore power"
    "\<not> existsBefore likeness"
  shows "(actOfSensing = actOfSensible \<and> power \<noteq> likeness) \<and> \<not> (actOfSensing = actOfSensible \<longrightarrow> power = likeness)"
  using assms by metis

lemma a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each:
  fixes first second :: "'person"
    and common proper :: "'person \<Rightarrow> 'kind"
  assumes "common first = common second"
    "proper first \<noteq> proper second"
  shows "\<not> (\<exists>decode :: 'kind \<Rightarrow> 'kind. decode (common first) = proper first \<and> decode (common second) = proper second)"
  using assms by metis

lemma the_first_causes_knowledge_of_the_proper_modes_it_communicates_accounts_for_distinct_knowledge_of_its_effects:
  fixes first second :: "'person"
    and creature :: "'person \<Rightarrow> bool"
    and mode :: "'person \<Rightarrow> 'kind"
    and attainable knownMode :: "'kind \<Rightarrow> bool"
    and knowsDistinctly :: "'person \<Rightarrow> bool"
  assumes "creature first \<and> creature second"
    "mode first \<noteq> mode second"
    "\<forall> x. creature x \<longrightarrow> attainable (mode x)"
    "\<forall> m. attainable m \<longrightarrow> knownMode m"
    "\<forall> x. knownMode (mode x) \<longrightarrow> knowsDistinctly x"
  shows "(knowsDistinctly first \<and> knowsDistinctly second) \<and> first \<noteq> second"
  using proper_knowledge_of_particular_modes[where creature=creature and mode=mode and attainable=attainable and knownMode=knownMode and knowsDistinctly=knowsDistinctly] assms by metis

end
