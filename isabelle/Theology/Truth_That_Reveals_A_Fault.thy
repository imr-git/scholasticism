theory Truth_That_Reveals_A_Fault
  imports Moral_Hatred
begin

lemma a_disclosure_can_be_unwelcome_even_when_truth_and_goodness_range_over_the_same_things:
  assumes convertible: "\<And>t. truth t \<longleftrightarrow> good t" and accurate: "truth report"
    and cost: "obstructs p report" and response: "\<forall>x t. obstructs x t \<longrightarrow> repels x t"
  shows "(\<exists>t. good t \<and> truth t \<and> repels p t) \<and> \<not> (\<forall>t. truth t \<longrightarrow> \<not> repels p t)"
proof -
  have "\<exists>t. truth t \<and> repels p t" by (rule particular_truth_can_be_repugnant[where trueClaim=truth and t=report and p=p and obstructsLovedGood=obstructs and repels=repels, OF accurate cost response])
  with convertible show ?thesis by blast
qed

lemma wishing_the_fact_absent_and_wishing_either_knower_ignorant_have_different_conditions:
  shows "(\<forall>actual own other. (own \<longrightarrow> actual) \<longrightarrow> (other \<longrightarrow> actual) \<longrightarrow> \<not> actual \<longrightarrow> \<not> own \<and> \<not> other) \<and>
    (\<exists>actual own other. (own \<longrightarrow> actual) \<and> (other \<longrightarrow> actual) \<and> actual \<and> \<not> own \<and> other) \<and>
    (\<exists>actual own other. (own \<longrightarrow> actual) \<and> (other \<longrightarrow> actual) \<and> actual \<and> own \<and> \<not> other)"
  by blast

lemma a_persistent_desire_to_know_can_coexist_with_resistance_to_a_particular_disclosure:
  shows "\<exists>(inclined :: nat \<Rightarrow> bool) (welcomes :: nat \<Rightarrow> bool \<Rightarrow> bool).
    (\<forall>t. inclined t \<and> (\<exists>subject. welcomes t subject)) \<and>
    welcomes 0 False \<and> \<not> welcomes 1 False \<and> \<not> (\<forall>t subject. welcomes t subject)"
  by (rule exI[of _ "\<lambda>t. True"], rule exI[of _ "\<lambda>t subject. t = 0 \<or> subject"]) auto

lemma preferring_a_candid_speaker_does_not_entail_welcoming_every_disclosure:
  shows "\<exists>(candid :: bool \<Rightarrow> bool) (preferred :: bool \<Rightarrow> bool) (welcomes :: bool \<Rightarrow> bool \<Rightarrow> bool).
    (\<exists>s. candid s) \<and> (\<forall>s. candid s \<longrightarrow> preferred s) \<and>
    (\<exists>s fact. candid s \<and> welcomes s fact) \<and> (\<exists>s fact. preferred s \<and> candid s \<and> \<not> welcomes s fact)"
  by (rule exI[of _ "\<lambda>s. s"], rule exI[of _ "\<lambda>s. s"], rule exI[of _ "\<lambda>s fact. fact"]) auto

lemma absence_of_hatred_in_the_actual_case_does_not_make_hatred_impossible:
  shows "(\<forall>(hates :: bool \<Rightarrow> bool). (\<not> (\<exists>w. hates w)) \<longrightarrow> \<not> hates False) \<and>
    (\<exists>hates :: bool \<Rightarrow> bool. \<not> hates False \<and> (\<exists>w. hates w))"
  by (intro conjI, blast, rule exI[of _ "\<lambda>w. w"]) auto

end
