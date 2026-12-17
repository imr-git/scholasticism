theory Aquinas_TheScopeOfOnlyInAnEssentialPredication
  imports Aquinas_AnotherPersonAndAnotherNature
begin

lemma the_presence_of_a_saint_defeats_an_absolute_absence_of_company_even_if_divinity_is_exclusive:
  fixes god saint :: "'kind"
    and divine :: "'kind \<Rightarrow> bool"
    and presentWith :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. divine x \<longrightarrow> x = god"
    "presentWith saint god"
    "saint \<noteq> god"
  shows "(\<exists> x. presentWith x god \<and> \<not> divine x) \<and> \<not> (\<forall> x. presentWith x god \<longrightarrow> x = god)"
  using the_trinity_can_be_the_only_god_while_accompanied_by_a_saint[where trinity=god and saint=saint and divine=divine and withBeing=presentWith, OF assms] assms(2,3) by blast

lemma the_distributive_test_for_wise_god_fails_for_an_expression_requiring_one_exclusive_bearer:
  fixes father son :: "'kind"
    and divine wise :: "'kind \<Rightarrow> bool"
  assumes "divine father \<and> divine son"
    "\<forall> x. divine x \<longrightarrow> wise x"
    "son \<noteq> father"
  shows "(wise father \<and> wise son) \<and> \<not> (\<forall> x. divine x \<longrightarrow> x = father)"
  using father_alone_excludes_the_divine_son[where son=son and father=father and divine=divine, OF conjunct2[OF assms(1)] assms(3)] assms by blast

lemma human_fatherhood_and_the_sons_creative_action_test_the_two_exclusions_in_the_dilemma:
  fixes man son father :: "'kind"
    and paternal divine creates :: "'kind \<Rightarrow> bool"
  assumes "paternal man \<and> \<not> divine man"
    "creates son \<and> son \<noteq> father"
  shows "\<not> (\<forall> x. paternal x \<longrightarrow> divine x) \<and> \<not> (\<forall> x. creates x \<longrightarrow> x = father)"
  using assms by blast

lemma the_doxology_in_first_timothy_associates_honor_and_glory_with_the_invisible_and_only_god:
  fixes king creature :: "'kind"
    and divine invisible receivesHonor :: "'kind \<Rightarrow> bool"
  assumes "divine king \<and> invisible king \<and> receivesHonor king"
    "\<forall> p. divine p \<longrightarrow> p = king"
    "receivesHonor creature \<and> creature \<noteq> king"
  shows "(\<exists> p. divine p \<and> invisible p \<and> receivesHonor p) \<and> \<not> (\<forall> p. receivesHonor p \<longrightarrow> divine p)"
  using assms by blast

lemma the_only_writer_can_have_company_because_the_exclusion_ranges_over_writing:
  fixes socrates companion :: "'kind"
    and writes :: "'kind \<Rightarrow> bool"
    and withSubject :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "writes socrates"
    "\<forall> x. writes x \<longrightarrow> x = socrates"
    "withSubject companion socrates \<and> companion \<noteq> socrates"
  shows "(writes socrates \<and> (\<forall> x. x \<noteq> socrates \<longrightarrow> \<not> writes x)) \<and> (\<exists> x. withSubject x socrates \<and> x \<noteq> socrates \<and> \<not> writes x)"
  using assms by blast

lemma excluding_creatures_from_eternity_allows_divine_eternity_together_with_nondivine_company:
  fixes god angel :: "'kind"
    and divine eternal :: "'kind \<Rightarrow> bool"
    and withSubject :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. eternal x \<longrightarrow> divine x"
    "eternal god"
    "withSubject angel god \<and> \<not> divine angel"
  shows "(eternal god \<and> (\<forall> x. \<not> divine x \<longrightarrow> \<not> eternal x)) \<and> (\<exists> x. withSubject x god \<and> \<not> eternal x)"
  using alone_can_exclude_nondivine_subjects[where god=god and divine=divine and eternal=eternal, OF assms(1,2)] assms(3) by blast

lemma a_garden_companion_of_another_kind_does_not_resolve_solitude_with_respect_to_ones_own_kind:
  fixes subject companion :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and presentWith :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "presentWith companion subject \<and> companion \<noteq> subject"
    "nature companion \<noteq> nature subject"
    "\<forall> q. presentWith q subject \<longrightarrow> nature q = nature subject \<longrightarrow> q = subject"
  shows "(\<exists> q. presentWith q subject \<and> nature q \<noteq> nature subject) \<and> \<not> (\<exists> q. presentWith q subject \<and> q \<noteq> subject \<and> nature q = nature subject)"
  using assms by blast

lemma only_socrates_runs_and_socrates_only_runs_can_have_different_truth_values:
  fixes socrates :: "'person"
    and actOfRunning actOfWriting :: "'kind"
    and acts :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "acts socrates actOfRunning"
    "\<forall> p. acts p actOfRunning \<longrightarrow> p = socrates"
    "acts socrates actOfWriting \<and> actOfWriting \<noteq> actOfRunning"
  shows "(acts socrates actOfRunning \<and> (\<forall> p. acts p actOfRunning \<longrightarrow> p = socrates)) \<and> \<not> (\<forall> k. acts socrates k \<longrightarrow> k = actOfRunning)"
  using assms by blast

lemma reading_the_relative_clause_of_only_god_of_the_essential_predicate_differs_from_restricting_it_to_the_father:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and godhead :: "'kind"
    and divine :: "'person \<Rightarrow> bool"
  assumes "divine father \<and> divine son \<and> son \<noteq> father"
    "\<forall> p. divine p \<longrightarrow> nature p = godhead"
  shows "(nature father = godhead \<and> (\<forall> k. (\<exists> p. divine p \<and> nature p = k) \<longrightarrow> k = godhead)) \<and> \<not> (\<forall> p. divine p \<longrightarrow> p = father)"
  using assms by metis

lemma the_person_of_the_father_and_the_relation_of_paternity_give_different_restrictions:
  fixes father man :: "'kind"
    and divine paternal :: "'kind \<Rightarrow> bool"
  assumes "divine father"
    "paternal man \<and> \<not> divine man"
  shows "(\<forall> p. p = father \<longrightarrow> divine p) \<and> \<not> (\<forall> p. paternal p \<longrightarrow> divine p)"
  using assms by blast

lemma restriction_of_creators_to_divinity_does_not_descend_under_only_to_one_person:
  fixes father son :: "'kind"
    and divine creates :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. creates p \<longrightarrow> divine p"
    "creates father \<and> creates son \<and> son \<noteq> father"
  shows "(divine father \<and> divine son) \<and> \<not> (\<forall> p. creates p \<longrightarrow> p = father)"
  using assms by blast

end
