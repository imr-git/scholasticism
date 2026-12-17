theory Aquinas_WhatFirstConstitutesDistinctPersonalSubjects
  imports Aquinas_PersonalPropertiesAndTheirSubsistingBearers
begin

lemma distinction_through_oneself_excludes_a_relational_ground_only_if_the_ground_is_additional:
  fixes father :: "'person"
    and paternity :: "'kind"
    and simple :: "'person \<Rightarrow> bool"
    and distinguishes foreign :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "simple father"
    "\<forall> p r. simple p \<longrightarrow> \<not> foreign r p"
    "\<forall> r p. distinguishes r p \<longrightarrow> foreign r p"
  shows "\<not> distinguishes paternity father \<and> \<not> foreign paternity father"
  using assms by blast

lemma a_rule_that_distinguishing_forms_must_share_a_category_excludes_relational_determination_of_substance:
  fixes hypostasis relation substantial relative :: "'kind"
    and category :: "'kind \<Rightarrow> 'kind"
    and distinguishes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "category hypostasis = substantial"
    "category relation = relative"
    "relative \<noteq> substantial"
    "\<forall> x y. distinguishes x y \<longrightarrow> category x = category y"
  shows "\<not> distinguishes relation hypostasis"
  using assms by metis

lemma absolute_priority_would_determine_the_first_distinction_only_if_the_ground_inherits_its_place_in_the_order:
  fixes persons :: "'kind"
    and first absolute relative :: "'kind \<Rightarrow> bool"
    and ground :: "'kind \<Rightarrow> 'kind"
  assumes "first persons"
    "\<forall> d. first d \<longrightarrow> absolute (ground d)"
    "\<forall> x. absolute x \<longrightarrow> \<not> relative x"
  shows "absolute (ground persons) \<and> \<not> relative (ground persons)"
  using assms by blast

lemma taking_the_other_in_a_relation_as_prior_would_exclude_that_relation_as_the_first_principle_of_distinction:
  fixes paternal :: "'kind"
    and relational priorDifference firstGround :: "'kind \<Rightarrow> bool"
  assumes "relational paternal"
    "\<forall> r. relational r \<longrightarrow> priorDifference r"
    "\<forall> r. priorDifference r \<longrightarrow> \<not> firstGround r"
  shows "priorDifference paternal \<and> \<not> firstGround paternal"
  using assms by blast

lemma boethiuss_division_reserves_personal_multiplicity_for_relative_predication:
  fixes father son :: "'person"
    and nature mark :: "'person \<Rightarrow> 'kind"
  assumes "nature father = nature son"
    "mark father \<noteq> mark son"
  shows "(father \<noteq> son \<and> nature father = nature son) \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> mark p = mark q)"
  using personal_determination_does_not_factor_through_the_common_nature[where father=father and son=son and nature=nature and mark=mark, OF assms] assms by blast

lemma a_common_essence_cannot_distinguish_bearers_who_share_it_while_opposed_relations_can:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and opposed :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and subsists personal :: "'person \<Rightarrow> bool"
  assumes "opposed father son"
    "\<forall> p. \<not> opposed p p"
    "nature father = nature son"
    "subsists father \<and> subsists son"
    "\<forall> p. subsists p \<longrightarrow> personal p"
  shows "(\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q \<and> nature p = nature q) \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> p = q)"
  using opposed_personal_bearers_can_be_distinguished_while_their_essence_is_numerically_one[where father=father and son=son and essence=nature and opposed=opposed and subsists=subsists and personal=personal] assms by blast

lemma an_act_considered_as_the_path_from_an_agent_to_a_recipient_cannot_supply_both_intrinsic_distinguishers:
  fixes essence relation path :: "'kind"
    and qualifies intrinsic :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. qualifies x \<longrightarrow> x = essence \<or> x = relation \<or> x = path"
    "\<exists> x. qualifies x"
    "\<not> qualifies essence"
    "\<forall> x. qualifies x \<longrightarrow> intrinsic x"
    "\<not> intrinsic path"
  shows "qualifies relation \<and> \<not> qualifies path"
  using assms by metis

lemma active_origin_presupposes_an_agent_and_passive_birth_is_a_way_to_its_subject_before_it_constitutes_any_person:
  fixes activeOrigin passiveBirth paternity :: "'kind"
    and alreadyRequires isWayTo constitutes :: "'kind \<Rightarrow> bool"
  assumes "alreadyRequires activeOrigin"
    "isWayTo passiveBirth"
    "\<forall> x. alreadyRequires x \<longrightarrow> \<not> constitutes x"
    "\<forall> x. isWayTo x \<longrightarrow> \<not> constitutes x"
    "constitutes paternity"
  shows "(\<not> constitutes activeOrigin \<and> \<not> constitutes passiveBirth) \<and> paternity \<noteq> activeOrigin \<and> paternity \<noteq> passiveBirth"
  using assms by metis

lemma sharing_the_same_agent_does_not_make_father_and_generator_equivalent_as_accounts_of_hypostasis:
  fixes fatherName generator :: "'kind"
    and father :: "'person"
    and refers :: "'kind \<Rightarrow> 'person"
    and constitutes signifiesAct :: "'kind \<Rightarrow> bool"
  assumes "refers fatherName = father \<and> refers generator = father"
    "constitutes fatherName"
    "signifiesAct generator"
    "\<forall> n. signifiesAct n \<longrightarrow> \<not> constitutes n"
  shows "refers fatherName = refers generator \<and> constitutes fatherName \<and> \<not> constitutes generator \<and> fatherName \<noteq> generator"
  using assms by metis

lemma distinguishing_a_person_by_a_subsisting_relation_does_not_add_an_extrinsic_principle:
  fixes father son :: "'person"
    and nature mark intrinsicGround :: "'person \<Rightarrow> 'kind"
  assumes "nature father = nature son"
    "mark father \<noteq> mark son"
    "\<forall> p. intrinsicGround p = mark p"
  shows "(father \<noteq> son \<and> nature father = nature son) \<and> intrinsicGround father \<noteq> intrinsicGround son"
  using a_personal_property_can_determine_the_person_without_factoring_through_the_common_essence[where father=father and son=son and nature=nature and mark=mark, OF assms(1,2)] assms by metis

lemma the_same_substantial_being_is_consistent_with_two_opposed_relative_accounts:
  fixes father son :: "'person"
    and being relation :: "'person \<Rightarrow> 'kind"
  assumes "being father = being son"
    "relation father \<noteq> relation son"
  shows "(father \<noteq> son \<and> being father = being son) \<and> \<not> (\<forall> p q. relation p \<noteq> relation q \<longrightarrow> being p \<noteq> being q)"
  using assms by metis

lemma a_distinction_that_adds_no_absolute_difference_is_closer_to_unity_than_one_that_divides_the_absolute:
  fixes relational substantial :: "'kind"
    and dividesAbsolute nearest :: "'kind \<Rightarrow> bool"
  assumes "\<not> dividesAbsolute relational \<and> dividesAbsolute substantial"
    "\<forall> k. nearest k \<longleftrightarrow> \<not> dividesAbsolute k"
  shows "nearest relational \<and> \<not> nearest substantial \<and> relational \<noteq> substantial"
  using assms by metis

lemma simultaneous_correlatives_carry_difference_without_the_prior_distinction_an_accidental_relation_requires:
  fixes father son :: "'person"
    and relative simultaneous earlier :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "relative father son"
    "\<forall> p. \<not> relative p p"
    "simultaneous father son"
    "\<forall> x y. simultaneous x y \<longrightarrow> \<not> earlier y x"
  shows "(father \<noteq> son \<and> \<not> earlier son father) \<and> \<not> (\<forall> x y. relative x y \<longrightarrow> earlier y x)"
  using assms by metis

end
