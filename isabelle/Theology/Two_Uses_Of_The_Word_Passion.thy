theory Two_Uses_Of_The_Word_Passion
  imports Moral_Measured_Passion
begin

lemma ciceros_diagnosis_can_hold_of_every_perturbation_and_fail_of_some_sensitive_motion:
  fixes p :: "'episode"
  assumes motion: "sensitive p" and measure: "regulated p"
    and broad: "\<forall>x. sensitive x \<longrightarrow> wide x" and narrow: "\<forall>x. narrow x \<longrightarrow> \<not> regulated x"
    and diagnosis: "\<And>x. narrow x \<Longrightarrow> diseased x" and healthy: "\<And>x. regulated x \<Longrightarrow> \<not> diseased x"
  shows "(\<forall>x. narrow x \<longrightarrow> diseased x) \<and> (wide p \<and> \<not> narrow p) \<and> \<not> (\<forall>x. wide x \<longrightarrow> diseased x)"
proof -
  from motion measure broad narrow have "wide p \<and> \<not> narrow p" by (rule two_senses_of_passion)
  with diagnosis healthy measure show ?thesis by blast
qed

lemma a_change_from_the_hearts_baseline_can_accompany_rational_order:
  "\<exists>(rate :: bool \<Rightarrow> nat) (disordered :: bool \<Rightarrow> bool).
     rate False < rate True \<and> \<not> disordered True \<and> \<not> (\<forall>moment. rate moment \<noteq> rate False \<longrightarrow> disordered moment)"
  apply (rule exI[of _ "\<lambda>b. if b then 2 else 1"])
  apply (rule exI[of _ "\<lambda>b. False"])
  by auto

lemma disordered_passions_can_incline_to_sin_while_ordered_fear_belongs_to_virtue:
  assumes motion: "passion fear" and order: "ordered fear"
    and incline: "\<And>x. passion x \<Longrightarrow> deviates x \<Longrightarrow> inclinesToSin x"
    and virtue: "\<And>x. passion x \<Longrightarrow> ordered x \<Longrightarrow> servesVirtue x"
    and excludes: "\<And>x. servesVirtue x \<Longrightarrow> \<not> deviates x"
  shows "(\<forall>x. passion x \<longrightarrow> deviates x \<longrightarrow> inclinesToSin x) \<and> servesVirtue fear \<and> \<not> (\<forall>x. passion x \<longrightarrow> deviates x)"
  using assms by blast

lemma rejection_of_mild_disease_does_not_reject_a_measured_movement:
  "\<exists>(severity :: bool \<Rightarrow> nat) (movement :: bool \<Rightarrow> bool). (\<forall>x. 0 < severity x \<longrightarrow> severity x \<noteq> 0) \<and>
     (\<exists>x. movement x \<and> severity x = 1) \<and> (\<exists>x. movement x \<and> severity x = 0)"
  apply (rule exI[of _ "\<lambda>b. if b then 1 else 0"])
  apply (rule exI[of _ "\<lambda>b. True"])
  by auto

end
