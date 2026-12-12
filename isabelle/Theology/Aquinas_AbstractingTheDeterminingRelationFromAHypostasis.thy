theory Aquinas_AbstractingTheDeterminingRelationFromAHypostasis
  imports Aquinas_WhatFirstConstitutesDistinctPersonalSubjects
begin

lemma treating_the_personal_property_as_a_superadded_difference_would_leave_a_prior_hypostasis:
  fixes rational personalMark :: "'kind"
    and superadded removable baseRemains :: "'kind \<Rightarrow> bool"
  assumes "superadded rational"
    "superadded personalMark"
    "\<forall> x. superadded x \<longrightarrow> removable x"
    "\<forall> x. removable x \<longrightarrow> baseRemains x"
  shows "baseRemains rational \<and> baseRemains personalMark"
  using assms by blast

lemma the_sons_being_someone_excludes_paternity_as_a_universal_ground_of_personhood:
  fixes father son :: "'person"
    and paternal someone :: "'person \<Rightarrow> bool"
  assumes "paternal father \<and> someone father"
    "someone son \<and> \<not> paternal son"
  shows "(\<exists> p. someone p \<and> \<not> paternal p) \<and> \<not> (\<forall> p. someone p \<longrightarrow> paternal p) \<and> someone father"
  using assms by blast

lemma the_discussion_of_an_unbegotten_nonfather_separates_the_two_notions_in_both_directions:
  fixes hypothetical human :: "'person"
    and begets born :: "'person \<Rightarrow> bool"
  assumes "\<not> born hypothetical \<and> \<not> begets hypothetical"
    "begets human"
    "born human"
  shows "\<not> (\<forall> p. \<not> born p \<longrightarrow> begets p) \<and> \<not> (\<forall> p. begets p \<longrightarrow> \<not> born p)"
  using a_begotten_human_begetter_separates_paternity_from_innascibility[where humanFather=human and begets=begets and wasBegotten=born, OF assms(2,3)] assms by blast

lemma removing_filiation_removes_the_son_as_son_without_generating_the_essential_perfection_he_receives:
  fixes abstractView nature :: "'kind"
    and conceivedSon filiation :: "'kind \<Rightarrow> bool"
    and received born :: "'kind \<Rightarrow> bool"
  assumes "\<not> filiation abstractView"
    "\<forall> v. conceivedSon v \<longrightarrow> filiation v"
    "received nature"
    "\<not> born nature"
  shows "\<not> conceivedSon abstractView \<and> \<not> (\<forall> x. received x \<longrightarrow> born x)"
  using received_in_birth_does_not_mean_itself_born[where godhead=nature and receivedInBirth=received and born=born, OF assms(3,4)] assms by blast

lemma removing_rationality_preserves_the_animal_concept_whereas_separating_circle_and_bronze_preserves_both_concepts:
  fixes generic separated :: "'kind"
    and animal rational human circle bronze :: "'kind \<Rightarrow> bool"
  assumes "animal generic \<and> \<not> rational generic"
    "\<forall> v. human v \<longrightarrow> animal v \<and> rational v"
    "circle separated \<and> bronze separated"
  shows "(animal generic \<and> \<not> human generic) \<and> circle separated \<and> bronze separated"
  using assms by blast

lemma abstracting_what_is_common_retains_the_essence_without_recovering_the_distinct_personal_mark:
  fixes father son :: "'person"
    and nature mark :: "'person \<Rightarrow> 'kind"
  assumes "nature father = nature son"
    "mark father \<noteq> mark son"
  shows "(father \<noteq> son \<and> nature father = nature son) \<and> \<not> (\<forall> x y. nature x = nature y \<longrightarrow> mark x = mark y)"
  using a_personal_property_can_determine_the_person_without_factoring_through_the_common_essence[where father=father and son=son and nature=nature and mark=mark, OF assms] assms by blast

lemma abstracting_innascibility_or_spiration_and_abstracting_paternity_have_different_effects_on_the_paternal_hypostasis:
  fixes omitNegative omitSpiration omitPaternity :: "'kind"
    and paternity unborn spirates paternalSubject :: "'kind \<Rightarrow> bool"
  assumes "paternity omitNegative \<and> \<not> unborn omitNegative"
    "paternity omitSpiration \<and> \<not> spirates omitSpiration"
    "\<not> paternity omitPaternity"
    "\<forall> v. paternalSubject v \<longleftrightarrow> paternity v"
  shows "(paternalSubject omitNegative \<and> \<not> unborn omitNegative) \<and> (paternalSubject omitSpiration \<and> \<not> spirates omitSpiration) \<and> \<not> paternalSubject omitPaternity"
  using assms by blast

lemma a_surviving_hypostasis_without_personality_would_require_removing_rational_nature_or_rejecting_boethiuss_definition:
  fixes v :: "'kind"
    and mark hypostasis rational person :: "'kind \<Rightarrow> bool"
  assumes "\<not> mark v"
    "rational v"
    "\<forall> x. hypostasis x \<longrightarrow> mark x"
    "\<forall> x. hypostasis x \<longrightarrow> rational x \<longrightarrow> person x"
  shows "\<not> hypostasis v \<and> \<not> (hypostasis v \<and> \<not> person v) \<and> (\<forall> x. hypostasis x \<longrightarrow> \<not> person x \<longrightarrow> \<not> rational x)"
  using assms by blast

lemma distinct_individuality_is_required_by_both_terms_while_rational_nature_distinguishes_person_from_hypostasis_in_general:
  fixes noMark nonrational :: "'kind"
    and distinguished rational hypostasis person :: "'kind \<Rightarrow> bool"
  assumes "\<not> distinguished noMark"
    "hypostasis nonrational \<and> \<not> rational nonrational"
    "\<forall> x. hypostasis x \<longrightarrow> distinguished x"
    "\<forall> x. person x \<longleftrightarrow> hypostasis x \<and> rational x"
  shows "(\<not> hypostasis noMark \<and> \<not> person noMark) \<and> hypostasis nonrational \<and> \<not> person nonrational"
  using assms by blast

lemma different_constitutive_marks_can_ground_the_same_common_predicate_someone:
  fixes father son :: "'person"
    and paternity filiation :: "'kind"
    and constitutes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and someone :: "'person \<Rightarrow> bool"
  assumes "constitutes paternity father"
    "constitutes filiation son \<and> \<not> constitutes paternity son"
    "\<forall> r p. constitutes r p \<longrightarrow> someone p"
  shows "(someone father \<and> someone son) \<and> \<not> (\<forall> p. someone p \<longrightarrow> constitutes paternity p)"
  using assms by blast

lemma a_negative_birth_description_can_set_god_apart_from_created_things_without_recovering_the_fathers_distinction_from_the_other_persons:
  fixes father spirit creature :: "'person"
    and born divine :: "'person \<Rightarrow> bool"
  assumes "\<not> born father \<and> \<not> born spirit"
    "spirit \<noteq> father"
    "divine father \<and> divine spirit \<and> \<not> divine creature"
  shows "(divine father \<and> \<not> divine creature) \<and> (\<exists> p. divine p \<and> \<not> born p \<and> p \<noteq> father) \<and> \<not> (\<forall> p. divine p \<longrightarrow> \<not> born p \<longrightarrow> p = father)"
  using assms by blast

end
