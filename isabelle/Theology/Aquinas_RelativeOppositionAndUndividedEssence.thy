theory Aquinas_RelativeOppositionAndUndividedEssence
  imports Aquinas_ExistenceAndTheSignificationOfRelation
begin

lemma ordinary_identity_with_a_common_third_is_transitive_and_excludes_a_distinct_pair:
  fixes paternity filiation essence :: "'kind"
  assumes "paternity = essence"
    "filiation = essence"
  shows "paternity = filiation \<and> \<not> (paternity \<noteq> filiation)"
  using assms by auto

lemma the_argument_from_goodness_and_power_requires_a_general_transfer_between_pairs_of_different_concepts:
  fixes goodness power paternity filiation :: "'kind"
    and account nature :: "'kind \<Rightarrow> 'kind"
    and opposed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "account goodness \<noteq> account power \<and> nature goodness = nature power"
    "\<not> opposed goodness power"
    "account paternity \<noteq> account filiation \<and> nature paternity = nature filiation"
    "\<forall> a b c d. account a \<noteq> account b \<longrightarrow> nature a = nature b \<longrightarrow> \<not> opposed a b \<longrightarrow> account c \<noteq> account d \<longrightarrow> nature c = nature d \<longrightarrow> \<not> opposed c d"
  shows "\<not> opposed paternity filiation"
  using assms by auto

lemma requiring_one_relation_to_produce_the_other_would_remove_every_distinction_between_them:
  fixes paternity filiation :: "'kind"
    and arises distinguished :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> arises paternity filiation \<and> \<not> arises filiation paternity"
    "\<forall> a b. distinguished a b \<longrightarrow> arises a b \<or> arises b a"
  shows "\<not> distinguished paternity filiation"
  using assms by auto

lemma boethiuss_relational_account_of_three_persons_requires_a_real_ground_distinguishing_some_personal_pair:
  fixes father son :: "'person"
    and person :: "'person \<Rightarrow> bool"
    and ground :: "'kind \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and realRelation :: "'kind \<Rightarrow> bool"
  assumes "person father \<and> person son \<and> father \<noteq> son"
    "\<forall> p q. person p \<longrightarrow> person q \<longrightarrow> p \<noteq> q \<longrightarrow> (\<exists> r. realRelation r \<and> ground r p q)"
  shows "(\<exists> r. realRelation r \<and> ground r father son) \<and> \<not> (\<forall> r. \<not> realRelation r)"
  using assms by blast

lemma the_formal_opposition_of_a_real_relation_yields_distinct_ends_without_a_second_divine_essence:
  fixes paternal filial :: "'kind"
    and essence :: "'kind \<Rightarrow> 'kind"
    and actualOrigin opposed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actualOrigin paternal filial"
    "\<forall> a b. actualOrigin a b \<longrightarrow> opposed a b"
    "\<forall> a. \<not> opposed a a"
    "essence paternal = essence filial"
  shows "(paternal \<noteq> filial \<and> essence paternal = essence filial) \<and> \<not> (\<forall> a b. essence a = essence b \<longrightarrow> \<not> opposed a b)"
  proof -
  have o1: "opposed paternal filial" using assms(1,2) by blast
  have h: "paternal \<noteq> filial \<and> essence paternal = essence filial" by (rule opposed_relations_distinguish_without_dividing_essence[where a=paternal and b=filial and essence=essence and opposed=opposed, OF o1 assms(3,4)])
  show ?thesis using h o1 by blast
qed

lemma the_one_motion_in_teaching_and_learning_can_be_considered_from_two_opposed_directions:
  fixes action passion teacher learner motion :: "'kind"
    and actuality startsAt :: "'kind \<Rightarrow> 'kind"
  assumes "actuality action = motion \<and> actuality passion = motion"
    "startsAt action = teacher \<and> startsAt passion = learner"
    "teacher \<noteq> learner"
  shows "actuality action = actuality passion \<and> action \<noteq> passion \<and> \<not> (\<forall> a b. actuality a = actuality b \<longrightarrow> a = b)"
  using assms by metis

lemma sharing_an_essential_projection_does_not_identify_the_subject_named_as_begetter_and_the_subject_named_as_begotten:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p. \<not> begets p p"
    "nature son = nature father"
  shows "(\<exists> n. nature father = n \<and> nature son = n) \<and> (son \<noteq> father \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> p = q))"
  using to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son[where father=father and son=son and nature=nature and begets=begets, OF assms] by auto

lemma the_absence_of_relative_opposition_in_power_and_goodness_blocks_the_transfer_to_fatherhood:
  fixes power goodness fatherhood sonship :: "'kind"
    and essence :: "'kind \<Rightarrow> 'kind"
    and opposed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "essence power = essence goodness \<and> \<not> opposed power goodness"
    "essence fatherhood = essence sonship \<and> opposed fatherhood sonship"
  shows "(\<exists> a b. essence a = essence b \<and> \<not> opposed a b) \<and> \<not> (\<forall> a b. essence a = essence b \<longrightarrow> \<not> opposed a b)"
  using assms by auto

lemma two_opposite_roles_can_derive_from_one_personal_origin_without_either_role_producing_the_other:
  fixes father son :: "'person"
    and paternity filiation :: "'kind"
    and sourceOf :: "'kind \<Rightarrow> 'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and originates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p. \<not> begets p p"
    "sourceOf paternity = father \<and> sourceOf filiation = son"
    "\<not> originates paternity filiation \<and> \<not> originates filiation paternity"
  shows "paternity \<noteq> filiation \<and> \<not> (\<forall> a b. a \<noteq> b \<longrightarrow> originates a b \<or> originates b a)"
  using assms by metis

end
