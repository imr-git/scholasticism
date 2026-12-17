theory Aquinas_PersonalExclusionsInScriptureAndPrayer
  imports Aquinas_TheScopeOfOnlyInAnEssentialPredication
begin

lemma johns_address_to_the_father_would_exclude_the_sons_deity_if_only_marked_personal_identity:
  fixes father son :: "'kind"
    and trueGod :: "'kind \<Rightarrow> bool"
  assumes "trueGod father"
    "\<forall> p. trueGod p \<longrightarrow> p = father"
    "son \<noteq> father"
  shows "trueGod father \<and> \<not> trueGod son"
  using assms by blast

lemma a_subject_exclusion_in_matthew_would_make_the_father_the_only_knower_even_for_a_common_act:
  fixes father spirit :: "'kind"
    and knowsSon :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. knowsSon p \<longrightarrow> p = father"
    "spirit \<noteq> father"
  shows "\<not> knowsSon spirit \<and> \<not> (knowsSon father \<and> knowsSon spirit)"
  using assms by blast

lemma the_analogy_with_a_part_and_its_subject_requires_all_conceptual_correlates_to_escape_exclusion:
  fixes father son hand socrates :: "'kind"
    and included exempt :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "included hand socrates"
    "included son father"
    "\<forall> p q. included p q \<longrightarrow> exempt p q"
  shows "exempt hand socrates \<and> exempt son father"
  using assms by auto

lemma stopping_the_gloria_at_christ_alone_most_high_would_exclude_the_spirit_on_the_personal_reading:
  fixes jesus spirit :: "'kind"
    and highest :: "'kind \<Rightarrow> bool"
  assumes "highest jesus"
    "\<forall> p. highest p \<longrightarrow> p = jesus"
    "spirit \<noteq> jesus"
  shows "highest jesus \<and> \<not> highest spirit"
  using assms by blast

lemma the_positive_half_of_the_father_alone_is_god_can_hold_while_the_exclusion_fails:
  fixes father son :: "'kind"
    and divine :: "'kind \<Rightarrow> bool"
  assumes "divine father \<and> divine son"
    "son \<noteq> father"
  shows "divine father \<and> \<not> (divine father \<and> (\<forall> p. divine p \<longrightarrow> p = father))"
  using father_alone_excludes_the_divine_son[where son=son and father=father and divine=divine, OF conjunct2[OF assms(1)] assms(2)] assms by blast

lemma the_only_father_can_be_divine_in_the_company_of_another_divine_person:
  fixes father son :: "'kind"
    and paternal divine :: "'kind \<Rightarrow> bool"
    and withSubject :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "paternal father \<and> divine father"
    "\<forall> p. paternal p \<longrightarrow> p = father"
    "son \<noteq> father"
    "divine son \<and> withSubject son father"
  shows "(divine father \<and> \<not> (\<exists> p. paternal p \<and> p \<noteq> father)) \<and> (\<exists> p. withSubject p father \<and> p \<noteq> father) \<and> \<not> (\<forall> p. divine p \<longrightarrow> p = father)"
  proof -
  note h = one_father_excludes_an_additional_bearer_of_paternity[where father=father and paternity=paternal, OF conjunct1[OF assms(1)] assms(2)]
  note d = alone_restricts_paternity_differently_from_divinity[where father=father and son=son and paternal=paternal and divine=divine, OF assms(2,3) conjunct1[OF assms(4)]]
  show ?thesis using h d assms by blast
qed

lemma exclusion_by_nature_and_exclusion_by_personal_identity_have_opposite_verdicts_for_the_same_predicate:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and divine :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. divine p \<longrightarrow> nature p = nature father"
    "divine son \<and> son \<noteq> father"
  shows "(\<forall> p. nature p \<noteq> nature father \<longrightarrow> \<not> divine p) \<and> \<not> (\<forall> p. divine p \<longrightarrow> p = father)"
  using father_alone_excludes_the_divine_son[where son=son and father=father and divine=divine, OF conjunct1[OF assms(2)] conjunct2[OF assms(2)]] assms(1) by blast

lemma under_advocated_reading_of_john_the_unnamed_spirit_can_be_included_in_the_single_divine_referent:
  fixes father son spirit :: "'kind"
    and named understood :: "'kind \<Rightarrow> bool"
    and bond :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "named father"
    "named son"
    "\<not> named spirit"
    "bond spirit father son"
    "\<forall> p x y. named x \<longrightarrow> named y \<longrightarrow> bond p x y \<longrightarrow> understood p"
  shows "(\<exists> p. understood p \<and> \<not> named p) \<and> \<not> (\<forall> p. understood p \<longrightarrow> named p)"
  using an_unmentioned_person_can_be_understood_in_the_unity_named_by_john[where father=father and son=son and spirit=spirit and named=named and understood=understood and bondOf=bond, OF assms] assms(3) by blast

lemma the_alternative_johannine_reading_can_keep_the_personal_addressee_and_exclude_only_another_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and divine :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. divine p \<longrightarrow> nature p = nature father"
    "divine son \<and> son \<noteq> father"
  shows "nature son = nature father \<and> (\<forall> p. nature p \<noteq> nature father \<longrightarrow> \<not> divine p) \<and> \<not> (\<forall> p. divine p \<longrightarrow> p = father)"
  using exclusion_by_nature_and_exclusion_by_personal_identity_have_opposite_verdicts_for_the_same_predicate[where father=father and son=son and nature=nature and divine=divine, OF assms] assms by blast

lemma matthews_exception_requires_a_range_wide_enough_to_include_the_father_whom_it_names:
  fixes father son spirit :: "'person"
    and human rational :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
    and knowsSon :: "'kind \<Rightarrow> bool"
  assumes "rational father \<and> \<not> human father"
    "knowsSon (nature father)"
    "nature son = nature father \<and> nature spirit = nature father"
  shows "(\<exists> p. rational p \<and> \<not> human p) \<and> (knowsSon (nature son) \<and> knowsSon (nature spirit)) \<and> \<not> (\<forall> p. rational p \<longrightarrow> human p)"
  using assms by (metis)

lemma a_correlative_included_in_a_name_can_still_denote_a_distinct_subject_outside_the_exception_for_parts:
  fixes father son :: "'kind"
    and impliesCorrelative exempt :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "impliesCorrelative father son"
    "father \<noteq> son"
    "\<forall> p q. exempt p q \<longrightarrow> p = q"
  shows "\<not> exempt father son \<and> \<not> (\<forall> p q. impliesCorrelative p q \<longrightarrow> exempt p q)"
  using assms by blast

lemma the_continuation_of_the_gloria_joins_the_spirit_to_the_son_in_the_fathers_glory:
  fixes christ spirit father :: "'kind"
    and highest :: "'kind \<Rightarrow> bool"
    and joinedInGlory :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "highest christ"
    "joinedInGlory christ spirit father"
    "\<forall> p q r. highest p \<longrightarrow> joinedInGlory p q r \<longrightarrow> highest q"
    "spirit \<noteq> christ"
  shows "(highest christ \<and> highest spirit) \<and> \<not> (\<forall> p. highest p \<longrightarrow> p = christ)"
  using assms by blast

end
