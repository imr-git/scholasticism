theory Aquinas_PersonalNounsPredicatedOfOneDivineNature
  imports Aquinas_AbstractNamesAndTheSubjectOfGeneration
begin

lemma no_single_person_exhausts_the_three_just_as_no_single_human_is_every_human:
  fixes father son :: "'person"
    and singledOut :: "'person \<Rightarrow> bool"
  assumes "father \<noteq> son"
    "\<forall> p. singledOut p \<longrightarrow> p = father \<and> p = son"
  shows "\<not> (\<exists> p. singledOut p) \<and> \<not> (\<exists> p. father = p \<and> son = p)"
  using assms by metis

lemma reading_the_common_term_as_a_genus_requires_an_extra_step_before_the_predication_counts_as_accidental:
  fixes deity human :: "'kind"
    and speciesReading commonName accidental :: "'kind \<Rightarrow> bool"
  assumes "speciesReading human"
    "commonName deity"
    "\<forall> x. commonName x \<longrightarrow> speciesReading x"
    "\<forall> x. speciesReading x \<longrightarrow> accidental x"
  shows "accidental human \<and> accidental deity"
  using assms by blast

lemma the_single_divine_name_in_the_creed_is_compatible_with_the_negations_distinguishing_its_three_personal_referents:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and one :: "'kind"
  assumes "\<forall> p. p = father \<or> p = son \<or> p = spirit"
    "nature father = one"
    "nature son = one"
    "nature spirit = one"
    "father \<noteq> son \<and> spirit \<noteq> father \<and> spirit \<noteq> son"
  shows "(\<forall> p. nature p = one \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit) \<and> \<not> (\<exists> n. (\<forall> p. nature p = one \<longrightarrow> p = n))"
  using one_god_collectively_names_the_three[where father=father and son=son and spirit=spirit and nature=nature and one=one] assms by metis

lemma one_two_and_three_personal_subjects_can_each_be_exhibited_under_the_same_essential_predication:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and one :: "'kind"
  assumes "\<forall> p. p = father \<or> p = son \<or> p = spirit"
    "nature father = one"
    "nature son = one"
    "nature spirit = one"
    "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
  shows "(\<exists> p. nature p = one) \<and> (\<exists> p q. p \<noteq> q \<and> nature p = one \<and> nature q = one) \<and> (\<exists> p q r. p \<noteq> q \<and> q \<noteq> r \<and> p \<noteq> r \<and> nature p = one \<and> nature q = one \<and> nature r = one) \<and> (\<forall> p. nature p = one \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit)"
  proof -
  have triple: "\<exists>p q r. p \<noteq> q \<and> q \<noteq> r \<and> p \<noteq> r \<and> nature p = one \<and> nature q = one \<and> nature r = one"
    apply (rule exI[of _ father], rule exI[of _ son], rule exI[of _ spirit]) using assms by blast
  have single: "\<exists>p. nature p = one" using assms(2) by blast
  have two: "\<exists>p q. p \<noteq> q \<and> nature p = one \<and> nature q = one"
    apply (rule exI[of _ father], rule exI[of _ son]) using assms by blast
  have allNames: "\<forall>p. (nature p = one) = (p = father \<or> p = son \<or> p = spirit)"
    apply (rule one_god_collectively_names_the_three) using assms by auto
  show ?thesis by (intro conjI single two triple allNames)
qed

lemma a_shared_essential_subject_can_satisfy_the_trinitarian_predicate_even_when_no_person_taken_alone_does:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and one :: "'kind"
    and trinitarian :: "'kind \<Rightarrow> bool"
    and aWholeTrinity :: "'person \<Rightarrow> bool"
  assumes "nature father = one \<and> nature son = one \<and> nature spirit = one"
    "\<forall> n. (nature father = n \<and> nature son = n \<and> nature spirit = n) \<longrightarrow> trinitarian n"
    "\<forall> p. aWholeTrinity p \<longrightarrow> p = father \<and> p = son"
    "father \<noteq> son"
  shows "trinitarian one \<and> \<not> (\<exists> p. aWholeTrinity p) \<and> \<not> (trinitarian one \<longrightarrow> (\<exists> p. aWholeTrinity p))"
  using assms by metis

lemma essential_identity_predication_is_reversible_without_the_contingency_of_a_species_in_a_genus:
  fixes father god :: "'kind"
    and refers :: "'kind \<Rightarrow> 'person"
    and identityPred accidental :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "refers father = refers god"
    "\<forall> x y. identityPred x y \<longleftrightarrow> refers x = refers y"
    "\<forall> x y. accidental x y \<longrightarrow> \<not> identityPred x y"
  shows "(identityPred father god \<and> identityPred god father) \<and> \<not> accidental god father"
  using assms by metis

end
