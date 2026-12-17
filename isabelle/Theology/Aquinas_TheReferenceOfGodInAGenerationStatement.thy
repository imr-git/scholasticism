theory Aquinas_TheReferenceOfGodInAGenerationStatement
  imports Aquinas_CountingTheFormOrCountingItsBearers
begin

lemma classifying_god_as_singular_in_every_semantic_respect_would_fix_its_reference_to_what_it_signifies:
  fixes word essence :: "'kind"
    and pluralizable singular :: "'kind \<Rightarrow> bool"
    and signified referred :: "'kind \<Rightarrow> 'kind"
  assumes "\<not> pluralizable word"
    "\<forall> t. \<not> pluralizable t \<longrightarrow> singular t"
    "\<forall> t. singular t \<longrightarrow> referred t = signified t"
    "signified word = essence"
  shows "singular word \<and> referred word = essence"
  using assms by metis

lemma an_invariant_reference_across_predicates_would_transfer_the_essential_reading_of_creates_to_generates:
  fixes creation generation essence :: "'kind"
    and sameTense :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and referent :: "'kind \<Rightarrow> 'kind"
  assumes "sameTense creation generation"
    "\<forall> x y. sameTense x y \<longrightarrow> referent x = referent y"
    "referent creation = essence"
  shows "referent generation = essence"
  using assms by metis

lemma opposite_personal_predications_yield_opposite_witnesses_while_a_second_god_requires_a_further_counting_rule:
  fixes father son :: "'person"
    and divine begets :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "divine father \<and> begets father"
    "divine son \<and> \<not> begets son"
    "nature father = nature son"
  shows "((\<exists> p. divine p \<and> begets p) \<and> (\<exists> p. divine p \<and> \<not> begets p)) \<and> \<not> (\<forall> p q. begets p \<longrightarrow> \<not> begets q \<longrightarrow> nature p \<noteq> nature q)"
  using assms by blast

lemma the_dilemma_of_self_generation_or_a_second_divinity_leaves_out_a_person_distinct_in_one_nature:
  fixes father son :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "divine father"
    "divine son"
    "begets father son"
    "\<forall> p. \<not> begets p p"
    "\<forall> a c. begets a c \<longrightarrow> nature a = nature c"
  shows "\<not> (\<forall> a c. divine a \<longrightarrow> divine c \<longrightarrow> begets a c \<longrightarrow> a = c \<or> nature a \<noteq> nature c)"
  using god_begetting_god_supplies_no_second_divine_nature[where father=father and son=son and divine=divine and begets=begets and nature=nature, OF assms] by blast

lemma denying_the_fatherhood_of_the_begotten_subject_does_not_negate_his_divinity:
  fixes father son :: "'person"
    and divine paternal :: "'person \<Rightarrow> bool"
  assumes "paternal father \<and> \<not> paternal son"
    "divine father \<and> divine son"
  shows "\<not> (divine son \<and> paternal son) \<and> \<not> (\<not> (divine son \<and> paternal son) \<longrightarrow> \<not> divine son)"
  using assms by blast

lemma god_from_god_in_the_creed_supplies_two_divine_subjects_in_one_generation:
  fixes father son :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "divine father"
    "divine son"
    "begets father son"
    "\<forall> p. \<not> begets p p"
    "\<forall> a b. begets a b \<longrightarrow> nature a = nature b"
  shows "\<exists> a b. divine a \<and> divine b \<and> begets a b \<and> a \<noteq> b \<and> nature a = nature b"
  using god_begetting_god_supplies_no_second_divine_nature[where father=father and son=son and divine=divine and begets=begets and nature=nature, OF assms] assms(5) by blast

lemma referring_to_a_bearer_is_proper_to_a_concrete_name_even_when_the_perfection_it_signifies_is_undivided:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and canRefer :: "'person \<Rightarrow> bool"
  assumes "father \<noteq> son"
    "nature father = nature son"
    "canRefer father \<and> canRefer son"
  shows "(\<exists> p q. canRefer p \<and> canRefer q \<and> p \<noteq> q) \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> p = q)"
  using assigning_the_shared_nature_cannot_distinguish_the_persons[where father=father and son=son and nature=nature, OF assms(1,2)] assms by blast

lemma a_single_concrete_name_can_cover_one_begetter_two_spirating_persons_and_three_persons_in_the_doxology:
  fixes father son spirit :: "'person"
    and gen spir honor :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. gen p \<longleftrightarrow> p = father"
    "\<forall> p. spir p \<longleftrightarrow> p = father \<or> p = son"
    "honor father \<and> honor son \<and> honor spirit"
    "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
  shows "(gen father \<and> \<not> gen son) \<and> (spir son \<and> \<not> spir spirit) \<and> honor spirit \<and> \<not> (\<forall> p. honor p \<longrightarrow> spir p)"
  using assms by metis

lemma singularity_of_the_form_signified_and_generality_across_its_personal_bearers_can_coexist:
  fixes father son :: "'person"
    and deity :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "father \<noteq> son"
    "nature father = deity \<and> nature son = deity"
  shows "(\<exists> p q. p \<noteq> q \<and> nature p = deity \<and> nature q = deity) \<and> \<not> (\<forall> x y. nature x = nature y \<longrightarrow> x = y)"
  using assigning_the_shared_nature_cannot_distinguish_the_persons[where father=father and son=son and nature=nature] assms by metis

lemma a_predicate_can_select_among_already_admissible_bearers_without_introducing_a_new_semantic_capacity:
  fixes father son :: "'person"
    and available chosen :: "'person \<Rightarrow> bool"
  assumes "available father \<and> available son"
    "chosen father \<and> \<not> chosen son"
    "\<forall> p. chosen p \<longrightarrow> available p"
  shows "(\<exists> p. available p \<and> \<not> chosen p) \<and> \<not> (\<exists> p. chosen p \<and> \<not> available p)"
  using assms by blast

lemma a_positive_notional_predicate_can_select_the_father_while_a_bare_negation_does_not_select_the_son:
  fixes father son :: "'person"
    and divine begets born :: "'person \<Rightarrow> bool"
  assumes "divine father \<and> begets father"
    "divine son \<and> born son \<and> \<not> begets son"
  shows "(divine son \<and> born son \<and> \<not> begets son) \<and> \<not> (\<forall> p. divine p \<longrightarrow> \<not> begets p)"
  using assms by blast

lemma augustines_another_self_can_preserve_the_full_divinity_without_making_generation_reflexive:
  fixes father son :: "'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "begets father son"
    "\<forall> p q. begets p q \<longrightarrow> \<not> begets q p"
    "nature father = nature son"
  shows "(father \<noteq> son \<and> \<not> begets father father) \<and> nature father = nature son"
  using assms by metis

lemma another_who_is_god_and_another_god_change_which_predicate_receives_the_difference:
  fixes father son :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "son \<noteq> father"
    "divine son"
    "nature son = nature father"
  shows "(son \<noteq> father \<and> divine son) \<and> \<not> (divine son \<and> nature son \<noteq> nature father)"
  using assms by blast

lemma the_apposition_god_the_father_and_the_inserted_relative_have_different_ranges:
  fixes father son :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "father \<noteq> son"
    "divine son"
    "nature son = nature father"
  shows "\<not> (divine son \<and> son = father) \<and> (divine son \<and> nature son = nature father)"
  using assms by blast

lemma double_rejection_of_the_relative_clauses_changes_the_scope_of_the_negative:
  fixes son :: "'person"
    and divine paternal :: "'person \<Rightarrow> bool"
  assumes "divine son \<and> \<not> paternal son"
  shows "(\<not> (divine son \<and> paternal son) \<and> \<not> (\<not> divine son \<and> \<not> paternal son)) \<and> \<not> ((\<not> divine son \<and> \<not> paternal son) \<longleftrightarrow> \<not> (divine son \<and> paternal son))"
  using assms by blast

end
