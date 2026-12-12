theory Assuming_Person
  imports Personal_Union
begin

datatype divine_person = Father | Son | Spirit

definition takes_to_self :: "(divine_person \<Rightarrow> divine_person \<Rightarrow> 'n \<Rightarrow> bool) \<Rightarrow> divine_person \<Rightarrow> 'n \<Rightarrow> bool" where
  "takes_to_self effects p n = effects p p n"

lemma differing_personal_roles:
  assumes common: "\<And>a. effects a Son n" and identifies: "\<And>a p. effects a p n \<Longrightarrow> p = Son"
  shows "(\<forall>p. takes_to_self effects p n = (p = Son)) \<and>
    effects Father Son n \<and> \<not> takes_to_self effects Father n"
proof -
  have designated: "\<And>p. effects p p n = (p = Son)"
    using identifies common by metis
  show ?thesis using designated common unfolding takes_to_self_def by simp
qed

lemma personal_term_of_the_assumption:
  assumes self: "takes_to_self effects p n" and identifies: "\<And>a t v. effects a t v \<Longrightarrow> assumed v t"
    and belongs: "\<And>v who. assumed v who \<Longrightarrow> in_supposit v who" and divine: "\<not> intrinsic n p"
  shows "in_supposit n p \<and> \<not> intrinsic n p"
proof -
  have "assumed n p" using self unfolding takes_to_self_def by (rule identifies)
  thus ?thesis by (rule humanity_belongs_to_the_person[where assumed=assumed])
    (fact belongs, fact divine)
qed

lemma predication_through_the_person_is_not_distribution:
  "\<exists>effects :: divine_person \<Rightarrow> divine_person \<Rightarrow> unit \<Rightarrow> bool.
    (\<forall>a. effects a Son ()) \<and> takes_to_self effects Son () \<and> \<not> (\<forall>a. takes_to_self effects a ())"
  apply (rule exI[of _ "\<lambda>_ t _. t = Son"])
  unfolding takes_to_self_def by (metis divine_person.distinct(1))

lemma attending_selectively_does_not_remove_a_relation:
  "\<exists>(actual :: bool \<Rightarrow> bool) attends.
    actual False \<and> actual True \<and> attends False \<and> \<not> attends True \<and>
    (\<forall>aspect. attends aspect \<longrightarrow> actual aspect) \<and>
    \<not> (\<forall>aspect. \<not> attends aspect \<longrightarrow> \<not> actual aspect)"
  apply (rule exI[of _ "\<lambda>_. True"])
  apply (rule exI[of _ "\<lambda>aspect. \<not> aspect"])
  by auto

lemma common_operation_entails_no_common_terminus:
  "\<exists>effects :: divine_person \<Rightarrow> divine_person \<Rightarrow> unit \<Rightarrow> bool.
    (\<forall>a t. effects a t () = (t = Son)) \<and>
    (\<forall>p. takes_to_self effects p () = (p = Son)) \<and>
    effects Father Son () \<and> \<not> takes_to_self effects Father ()"
proof -
  let ?effects = "\<lambda>(_::divine_person) t (_::unit). t = Son"
  have roles: "(\<forall>p. takes_to_self ?effects p () = (p = Son)) \<and>
      ?effects Father Son () \<and> \<not> takes_to_self ?effects Father ()"
    by (rule differing_personal_roles) simp_all
  show ?thesis using roles by (intro exI[of _ ?effects]) simp
qed

lemma each_person_can_be_the_terminus:
  assumes persons: "\<And>p. personal p"
    and neutral: "\<And>p. personal p \<Longrightarrow> \<exists>w. permitted w \<and> (\<forall>a. effects w a p n)"
  shows "\<forall>p. \<exists>w. permitted w \<and> takes_to_self (effects w) p n"
  using persons neutral unfolding takes_to_self_def by blast

lemma three_bearers_one_nature_not_one_hypostasis:
  "(\<exists>held :: divine_person \<Rightarrow> unit \<Rightarrow> bool. \<forall>p. held p ()) \<and>
    \<not> (\<exists>individual. individual = Father \<and> individual = Son)"
  by (intro conjI, rule exI[of _ "\<lambda>_ _. True"]) simp_all

lemma one_assumed_nature_does_not_exhaust_power:
  assumes given: "admissible actual \<and> already actual first"
    and extend: "\<And>w n. admissible w \<Longrightarrow> already w n \<Longrightarrow>
      \<exists>v m. admissible v \<and> already v n \<and> already v m \<and> m \<noteq> n"
  shows "\<not> (\<forall>w. admissible w \<longrightarrow> already w first \<longrightarrow> (\<forall>n. already w n \<longrightarrow> n = first))"
proof -
  have "\<exists>v m. admissible v \<and> already v first \<and> already v m \<and> m \<noteq> first"
    by (rule extend[where w=actual]) (use given in auto)
  thus ?thesis by blast
qed

lemma the_form_of_making_can_guide_restoration:
  assumes "made_by work word" "damaged work" "\<And>w c. made_by w c \<Longrightarrow> norm_for_repair w c"
    "\<And>c w. norm_for_repair w c \<Longrightarrow> damaged w \<Longrightarrow> repairs c w"
  shows "norm_for_repair work word \<and> repairs word work" using assms by blast

lemma filiation_as_the_pattern_for_adoption:
  assumes "\<And>c. ordained c \<Longrightarrow> conformed c" "\<And>c. conformed c \<Longrightarrow> adopted c"
    "\<And>c. adopted c \<Longrightarrow> heir c"
  shows "\<forall>c. ordained c \<longrightarrow> adopted c \<and> heir c" using assms by blast

end
