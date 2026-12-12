theory Justice_And_Accusation
  imports Justice_And_Judicial_Office
begin

lemma the_obligation_to_accuse_depends_on_the_common_good_and_the_ability_to_prove:
  fixes publicMatter provable obligatoryAccusation :: "'c \<Rightarrow> bool"
    and claim :: "'c"
  assumes "publicMatter claim"
    "\<not> provable claim"
    "\<forall> c. obligatoryAccusation c \<longrightarrow> provable c"
  shows "publicMatter claim \<and> \<not> obligatoryAccusation claim"
  using assms by blast

lemma a_written_charge_can_preserve_what_fallible_memory_loses:
  fixes recorded retrievable recollected :: "'c \<Rightarrow> bool"
    and charge :: "'c"
  assumes "recorded charge"
    "\<not> recollected charge"
    "\<forall> c. recorded c \<longrightarrow> retrievable c"
  shows "retrievable charge \<and> \<not> recollected charge"
  using assms by blast

lemma seeking_a_common_good_does_not_justify_a_false_accusation:
  fixes claimsCommonAim falselyAccuses lawful :: "'a \<Rightarrow> bool"
    and claim :: "'a"
  assumes "claimsCommonAim claim"
    "falselyAccuses claim"
    "\<forall> a. lawful a \<longrightarrow> \<not> falselyAccuses a"
  shows "claimsCommonAim claim \<and> \<not> lawful claim"
  using assms by blast

lemma equal_standing_alone_does_not_fix_a_rule_of_reciprocity:
  "\<exists>(standing :: bool \<Rightarrow> nat) (exposure :: bool \<Rightarrow> nat).
     standing True = standing False \<and> exposure True \<noteq> exposure False"
  apply (rule exI[where x="\<lambda>b::bool. 1::nat"])
  apply (rule exI[where x="\<lambda>b::bool. if b then 0::nat else 1"])
  by simp

end
