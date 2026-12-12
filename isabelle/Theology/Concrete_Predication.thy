theory Concrete_Predication
  imports Personal_Union
begin

definition begins_between :: "(bool \<Rightarrow> bool) \<Rightarrow> bool" where
  "begins_between p = (\<not> p False \<and> p True)"

lemma one_hypostasis_supports_both_concrete_names:
  fixes as_person :: "'h \<Rightarrow> 'p" and bearer :: "'p \<Rightarrow> 'h"
  assumes recovers: "\<And>h. rational h \<Longrightarrow> bearer (as_person h) = h"
    and first: "rational word" and second: "rational man" and united: "as_person word = as_person man"
    and deity: "divine word" and humanity: "human man"
  shows "word = man \<and> divine word \<and> human word"
proof -
  have "word = man" by (rule one_person_excludes_two_rational_hypostases[OF recovers united first second])
  with deity humanity show ?thesis by simp
qed

lemma converting_the_predication_preserves_its_subject:
  assumes "word = man" "human word" "divine word" "father \<noteq> word"
  shows "human man \<and> divine man \<and> man \<noteq> father" using assms by simp

lemma essential_lordship_excludes_a_merely_participated_title:
  assumes "man = son" "lord son" "\<And>p. merely_participates p \<Longrightarrow> \<not> lord p"
  shows "lord man \<and> \<not> merely_participates man" using assms by blast

lemma communication_of_idioms_preserves_the_respect:
  assumes "word = man" "ground man human born" "ground word divine eternal"
  shows "ground word human born \<and> ground man divine eternal" using assms by simp

lemma an_exclusive_property_does_not_pass_between_abstract_natures:
  assumes "grounded son human" "\<And>n. in_nature n \<Longrightarrow> n = human" "divine \<noteq> human"
  shows "(\<exists>n. grounded son n) \<and> \<not> in_nature divine" using assms by blast

lemma becoming_human_presupposes_no_beginning_of_the_subject:
  assumes "\<And>t. exists_at t" "\<not> human False" "human True"
  shows "begins_between human \<and> \<not> begins_between exists_at" using assms by (simp add: begins_between_def)

lemma beginning_of_a_conjunction_and_beginning_of_deity_differ:
  assumes "\<And>t. divine t" "begins_between human"
  shows "begins_between (\<lambda>t. human t \<and> divine t) \<and>
    begins_between (\<lambda>t. divine t \<and> human t) \<and> \<not> begins_between divine"
  using assms by (simp add: begins_between_def)

lemma qualification_removes_a_false_reading:
  assumes "available personal" "true_of human" "\<not> true_of personal"
  shows "true_of human \<and> \<not> (\<forall>r. available r \<longrightarrow> true_of r)" using assms by blast

lemma this_man_names_the_person_who_already_existed:
  assumes points: "referent = son" and eternal: "\<And>t. exists_at son t"
    and before: "\<not> human son False" and incarnate: "human son True"
  shows "begins_between (human referent) \<and> \<not> begins_between (exists_at referent)"
proof -
  have "begins_between (human son) \<and> \<not> begins_between (exists_at son)"
    by (rule becoming_human_presupposes_no_beginning_of_the_subject[OF eternal before incarnate])
  with points show ?thesis by simp
qed

datatype predication_respect = According_To_Nature | According_To_Person

lemma created_as_to_humanity_and_uncreated_as_to_person:
  assumes made: "created_nature nature" and eternal: "\<not> created_subject subj"
  shows "\<exists>reads. reads According_To_Nature \<and> \<not> reads According_To_Person \<and>
    (reads According_To_Nature = created_nature nature) \<and> (reads According_To_Person = created_subject subj)"
  by (rule exI[of _ "\<lambda>r. case r of According_To_Nature \<Rightarrow> created_nature nature
    | According_To_Person \<Rightarrow> created_subject subj"]) (simp add: made eternal)

lemma deity_of_the_bearer_is_not_deity_by_human_nature:
  assumes "man = son" "god son" "\<And>n. grounds_deity n \<Longrightarrow> n = divine" "human \<noteq> divine"
  shows "god man \<and> \<not> grounds_deity human" using assms by blast

lemma subsisting_as_man_without_a_second_human_personality:
  assumes "subsists son human" "\<And>p. subsists p human \<Longrightarrow> person p"
    "\<And>n. owns_person n \<Longrightarrow> separate n" "\<not> separate human"
  shows "person son \<and> (\<exists>p. person p \<and> subsists p human) \<and> \<not> owns_person human"
  using assms by blast

lemma a_relation_between_bearers_does_not_give_coreference:
  "\<exists>divine human joined. divine False \<and> human True \<and> joined False True \<and> \<not> (\<exists>p. divine p \<and> human p)"
  by (rule exI[of _ "\<lambda>p. \<not> p"], rule exI[of _ "\<lambda>p. p"], rule exI[of _ "\<lambda>_ _. True"]) simp

lemma beginning_a_specific_predicate_does_not_begin_its_genus:
  "\<exists>white coloured. (\<forall>t. white t \<longrightarrow> coloured t) \<and> begins_between white \<and> \<not> begins_between coloured"
  by (rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>_. True"]) (simp add: begins_between_def)

lemma an_individual_part_need_not_be_a_separately_subsistent_person:
  assumes "individual hand" "part_of hand owner" "\<And>p q. part_of p q \<Longrightarrow> \<not> separate p"
    "\<And>e. person e \<Longrightarrow> separate e"
  shows "individual hand \<and> \<not> person hand" using assms by blast

lemma a_common_nature_does_not_identify_the_persons:
  assumes "has father divine" "has son divine" "has son human" "father \<noteq> son" "divine \<noteq> human"
  shows "(\<exists>n p q. has p n \<and> has q n \<and> p \<noteq> q) \<and> (\<exists>p n m. has p n \<and> has p m \<and> n \<noteq> m)"
  using assms by blast

end
