theory Aquinas_ACommonAccountOfIncommunicableSubjects
  imports Aquinas_IndivisionAndThePositiveMeaningOfNumericalTerms
begin

lemma restricting_every_shared_name_to_direct_essential_signification_would_exclude_person:
  fixes personName :: "'kind"
    and saidOfAll directlyEssential :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. saidOfAll n \<longrightarrow> directlyEssential n"
    "\<not> directlyEssential personName"
  shows "\<not> saidOfAll personName"
  using assms by auto

lemma richards_incommunicability_would_exclude_a_shared_predicate_only_if_the_predicate_itself_were_shared_personal_existence:
  fixes father son :: "'person"
    and calledPerson :: "'person \<Rightarrow> bool"
    and personalExistence :: "'person \<Rightarrow> 'kind"
  assumes "father \<noteq> son"
    "\<forall> p q. personalExistence p = personalExistence q \<longrightarrow> p = q"
    "\<forall> p q. calledPerson p \<longrightarrow> calledPerson q \<longrightarrow> personalExistence p = personalExistence q"
  shows "\<not> (calledPerson father \<and> calledPerson son)"
  using assms by auto

lemma the_dilemma_excludes_common_predication_only_if_every_common_concept_is_a_genus_or_species:
  fixes personName :: "'kind"
    and commonPredication oneSharedSubject generic universalKind :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. commonPredication n \<longrightarrow> oneSharedSubject n \<or> generic n"
    "\<not> oneSharedSubject personName"
    "\<forall> n. generic n \<longrightarrow> universalKind n"
    "\<not> universalKind personName"
  shows "\<not> commonPredication personName"
  using assms by auto

lemma the_common_answer_three_persons_differs_from_a_proper_name_selecting_only_the_father:
  fixes father son spirit :: "'person"
    and calledPerson :: "'person \<Rightarrow> bool"
  assumes "father \<noteq> son"
    "father \<noteq> spirit"
    "calledPerson father \<and> calledPerson son \<and> calledPerson spirit"
  shows "(calledPerson father \<and> calledPerson son \<and> calledPerson spirit) \<and> \<not> (\<forall> p. p = father) \<and> \<not> (\<forall> p. calledPerson p \<longrightarrow> p = father)"
  using a_personal_name_proper_to_one_cannot_answer_what_all_three_are_but_the_common_name_can[where father=father and son=son and spirit=spirit and calledPerson=calledPerson, OF assms] assms(1) by metis

lemma a_negative_property_or_a_logical_intention_alone_cannot_supply_a_subsisting_subject:
  fixes negativeMark logicalMark :: "'kind"
    and meetsNegative meetsLogical hasBearer :: "'kind \<Rightarrow> bool"
  assumes "meetsNegative negativeMark \<and> \<not> hasBearer negativeMark"
    "meetsLogical logicalMark \<and> \<not> hasBearer logicalMark"
  shows "\<not> (\<forall> n. meetsNegative n \<longrightarrow> hasBearer n) \<and> \<not> (\<forall> n. meetsLogical n \<longrightarrow> hasBearer n)"
  using assms by auto

lemma an_indefinite_singular_can_pick_out_an_individual_without_specifying_which_individual:
  fixes socrates plato :: "'person"
    and human subsists :: "'person \<Rightarrow> bool"
  assumes "(human socrates \<and> subsists socrates) \<and> (human plato \<and> subsists plato)"
    "socrates \<noteq> plato"
  shows "(\<exists> p. human p \<and> subsists p) \<and> \<not> (\<forall> p. human p \<longrightarrow> subsists p \<longrightarrow> p = socrates)"
  using assms by auto

lemma the_same_description_of_subsisting_in_divine_nature_applies_to_each_of_three_persons_without_collapsing_them:
  fixes father son spirit :: "'person"
    and divineEssence :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
    and subsists :: "'person \<Rightarrow> bool"
  assumes "nature father = divineEssence \<and> nature son = divineEssence \<and> nature spirit = divineEssence"
    "subsists father \<and> subsists son \<and> subsists spirit"
    "father \<noteq> son"
  shows "(\<forall> p. p = father \<or> p = son \<or> p = spirit \<longrightarrow> subsists p \<and> nature p = divineEssence) \<and> \<not> (\<forall> p q. subsists p \<longrightarrow> subsists q \<longrightarrow> nature p = nature q \<longrightarrow> p = q)"
  proof -
  note h = one_account_common_to_distinct_persons[where father=father and son=son and spirit=spirit and divineEssence=divineEssence and nature=nature and subsists=subsists, OF assms(1,2)]
  have common: "nature father = nature son" using assms(1) by simp
  show ?thesis using h assms(2,3) common by blast
qed

lemma a_common_description_need_not_designate_one_person_as_its_single_bearer:
  fixes father son :: "'person"
    and satisfies :: "'person \<Rightarrow> bool"
  assumes "satisfies father \<and> satisfies son"
    "father \<noteq> son"
  shows "(\<exists> p. satisfies p) \<and> \<not> (\<exists> p. \<forall> q. satisfies q \<longrightarrow> q = p)"
  using assms by metis

lemma an_incommunicable_personal_existence_can_be_proper_to_each_of_two_subjects_under_the_same_rule:
  fixes father son :: "'person"
    and ownExistence :: "'person \<Rightarrow> 'kind"
  assumes "\<forall> p q. ownExistence p = ownExistence q \<longrightarrow> p = q"
    "father \<noteq> son"
  shows "((\<forall> q. ownExistence father = ownExistence q \<longrightarrow> father = q) \<and> (\<forall> q. ownExistence son = ownExistence q \<longrightarrow> son = q)) \<and> ownExistence father \<noteq> ownExistence son"
  using assms by blast

lemma unity_of_divine_being_excludes_the_generic_instantiation_test_for_this_common_account:
  fixes father son :: "'person"
    and being :: "'person \<Rightarrow> 'kind"
    and personal :: "'person \<Rightarrow> bool"
    and genericClass :: "bool"
  assumes "personal father \<and> personal son \<and> father \<noteq> son"
    "being father = being son"
    "genericClass \<longrightarrow> (\<forall> p q. personal p \<longrightarrow> personal q \<longrightarrow> p \<noteq> q \<longrightarrow> being p \<noteq> being q)"
  shows "\<not> genericClass \<and> (\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q \<and> being p = being q)"
  using assms by blast

end
