theory Consuming_And_Preventing_A_Person
  imports Assumable_Nature
begin

lemma an_independent_person_in_the_counterfactual_history_need_never_have_existed_in_the_actual_one:
  "\<exists>own :: bool \<Rightarrow> bool \<Rightarrow> bool.
     (own False True \<and> \<not> own True True) \<and> \<not> own True False \<and>
     \<not> ((own False True \<and> \<not> own True True) \<longrightarrow> own True False)"
proof -
  from preventing_subsistence_is_not_destroying_a_person
  obtain own where absent: "\<forall>t. \<not> own True t" and otherwise: "own False True" by blast
  show ?thesis by (intro exI[of _ own]; use absent otherwise in auto)
qed

end
