theory Aquinas_AThreefoldPersonalCountWithinOneNature
  imports Lombard_Equality_And_Exclusion_Arguments Aquinas_ACommonAccountOfIncommunicableSubjects
begin

lemma the_substantial_and_relative_name_tests_would_exclude_trinity_if_they_exhausted_all_licit_names:
  fixes trinity :: "'kind"
    and substantial relative appliesSingly refers usable :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. usable n \<longrightarrow> substantial n \<or> relative n"
    "\<forall> n. substantial n \<longrightarrow> appliesSingly n"
    "\<forall> n. relative n \<longrightarrow> refers n"
    "\<not> appliesSingly trinity \<and> \<not> refers trinity"
  shows "(\<not> substantial trinity \<and> \<not> relative trinity) \<and> \<not> usable trinity"
  using assms by blast

lemma lower_unity_of_a_collective_excludes_divine_use_only_if_multitude_forces_that_kind_of_unity:
  fixes trinity :: "'kind"
    and marksMany collective :: "'kind \<Rightarrow> bool"
    and unity :: "'kind \<Rightarrow> nat"
    and low divine :: "nat"
  assumes "marksMany trinity"
    "\<forall> t. marksMany t \<longrightarrow> collective t"
    "\<forall> t. collective t \<longrightarrow> unity t \<le> low"
    "low < divine"
  shows "collective trinity \<and> unity trinity < divine \<and> unity trinity \<noteq> divine"
  using assms by (meson le_less_trans less_imp_neq)

lemma an_absolute_three_would_undo_divine_equality_if_it_required_a_triple_ratio_of_positive_magnitudes:
  fixes n :: "nat"
    and threePersons :: "bool"
  assumes "0 < n"
    "threePersons \<longrightarrow> n = 3 * n"
  shows "3 * n \<noteq> n \<and> \<not> threePersons"
  using assms by arith

lemma placing_the_count_on_essential_units_would_assign_a_distinct_nature_to_different_persons:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "father \<noteq> son"
    "nature father = nature son"
  shows "\<not> (\<forall> p q. nature p = nature q \<longrightarrow> p = q) \<and> \<not> (\<forall> p q. p \<noteq> q \<longrightarrow> nature p \<noteq> nature q)"
  using divine_nature_does_not_count_persons_as_individual_natures[where father=father and son=son and nature=nature, OF assms] assms by blast

lemma uniform_transfer_from_an_abstract_divine_name_to_its_concrete_predicate_would_square_the_three:
  fixes total :: "nat"
    and abstractTransfer :: "bool"
  assumes "total = 3"
    "abstractTransfer \<longrightarrow> total = 3 * 3"
  shows "total \<noteq> 9 \<and> \<not> abstractTransfer"
  using assms by auto

lemma the_two_orders_in_the_creed_refer_to_the_same_persons_and_one_essence:
  fixes father son spirit :: "'person"
    and godhead :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
    and divine :: "'person \<Rightarrow> bool"
  assumes "divine father \<and> divine son \<and> divine spirit"
    "\<forall> p. divine p \<longrightarrow> nature p = godhead"
  shows "(nature father = godhead \<and> nature son = godhead \<and> nature spirit = godhead) \<and> (\<forall> e. (\<exists> p. divine p \<and> nature p = e) \<longleftrightarrow> e = godhead)"
  using assms by blast

lemma the_order_of_origins_determines_which_third_person_completes_the_plurality:
  fixes father son spirit :: "'kind"
    and personal paternal filial spirates proceeds :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. personal p \<longrightarrow> paternal p \<or> filial p \<or> spirates p \<or> proceeds p"
    "\<forall> p. paternal p \<longrightarrow> p = father"
    "\<forall> p. filial p \<longrightarrow> p = son"
    "\<forall> p. spirates p \<longrightarrow> p = father \<or> p = son"
    "\<forall> p. proceeds p \<longrightarrow> p = spirit"
    "personal father \<and> personal son \<and> personal spirit"
    "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "(\<exists> p q. personal p \<and> personal q \<and> p \<noteq> q) \<and> (\<forall> p. (personal p \<and> p \<noteq> father \<and> p \<noteq> son) \<longleftrightarrow> p = spirit)"
  proof -
  note h = the_exhaustion_by_four_relations_with_common_spiration_leaves_no_fourth_person[where father=father and son=son and spirit=spirit and personal=personal and paternal=paternal and filial=filial and active=spirates and receivesOrigin=proceeds, OF assms]
  have exhaust: "\<forall>p. personal p \<longrightarrow> p = father \<or> p = son \<or> p = spirit" using h by blast
  note t = trinity_adds_a_determinate_number_to_plurality[where father=father and son=son and spirit=spirit and person=personal, OF assms(6,7) exhaust]
  show ?thesis using t assms(6,7) by blast
qed

lemma an_etymology_of_three_in_one_does_not_make_the_name_of_the_three_true_of_each_member:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and divine :: "'person \<Rightarrow> bool"
  assumes "divine father \<and> divine son"
    "nature father = nature son"
    "father \<noteq> son"
  shows "(divine father \<and> nature father = nature son) \<and> \<not> (\<forall> p. divine p \<longrightarrow> p = father)"
  using assms by auto

lemma a_people_and_the_three_share_the_condition_of_many_subjects_while_differing_in_the_ground_of_unity:
  fixes people trinity :: "'kind"
    and many ordered oneEssence :: "'kind \<Rightarrow> bool"
  assumes "many people \<and> ordered people \<and> \<not> oneEssence people"
    "many trinity \<and> ordered trinity \<and> oneEssence trinity"
  shows "(\<exists> x. many x \<and> ordered x \<and> oneEssence x) \<and> \<not> (\<forall> x. many x \<and> ordered x \<longrightarrow> oneEssence x) \<and> \<not> (\<forall> x. many x \<and> ordered x \<longrightarrow> \<not> oneEssence x)"
  using assms by auto

lemma a_cardinality_of_three_leaves_the_ratio_of_equal_positive_magnitudes_distinct_from_three_to_one:
  fixes left right count :: "nat"
  assumes "0 < left"
    "left = right"
    "count = 3"
  shows "count = 3 \<and> 3 * left > right \<and> right \<noteq> 3 * left"
  using assms by arith

lemma each_numbered_person_has_the_one_nature_and_each_realization_of_that_nature_is_among_the_numbered:
  fixes father son spirit :: "'person"
    and godhead :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
    and divine :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. divine p \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit"
    "\<forall> p. divine p \<longleftrightarrow> nature p = godhead"
  shows "(\<forall> p. nature p = godhead \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit) \<and> nature father = nature spirit"
  proof -
  have f: "nature father = godhead" using assms(1)[rule_format, of father] assms(2)[rule_format, of father] by simp
  have s: "nature spirit = godhead" using assms(1)[rule_format, of spirit] assms(2)[rule_format, of spirit] by simp
  have both: "\<forall>p. (nature p = godhead) = (p = father \<or> p = son \<or> p = spirit)" using assms by blast
  have eq: "nature father = nature spirit" by (rule trans[OF f sym[OF s]])
  show ?thesis by (rule conjI[OF both eq])
qed

lemma three_subjects_of_godhead_and_three_subjects_each_counted_as_a_trinity_give_different_totals:
  fixes subjectsOfDeity groups membersPerGroup :: "nat"
  assumes "subjectsOfDeity = 3"
    "groups = subjectsOfDeity"
    "membersPerGroup = subjectsOfDeity"
  shows "groups * membersPerGroup = 9 \<and> subjectsOfDeity < groups * membersPerGroup"
  using assms by simp

end
