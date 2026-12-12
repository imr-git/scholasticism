theory Priority_As_Cause_And_Knowing_An_End_As_Director
  imports Action_For_An_End
begin

lemma the_temporal_objection_to_final_causation_requires_every_cause_to_precede_its_effect_in_execution:
  shows "\<exists>(intended :: bool \<Rightarrow> nat) (executed :: bool \<Rightarrow> nat). intended True < intended False \<and> executed False < executed True \<and>
    \<not> (\<forall>e m. intended e < intended m \<longrightarrow> executed e < executed m)"
proof -
  obtain intended executed :: "bool \<Rightarrow> nat" where before: "intended True < intended False" and after: "executed False < executed True"
    using first_in_intention_can_be_last_in_execution by blast
  have no_transfer: "\<not> (\<forall>e m. intended e < intended m \<longrightarrow> executed e < executed m)"
  proof
    assume all: "\<forall>e m. intended e < intended m \<longrightarrow> executed e < executed m"
    have "executed True < executed False" using all before by blast
    with after show False by simp
  qed
  from before after no_transfer show ?thesis by blast
qed

lemma the_recipient_can_follow_a_command_without_knowing_the_end_that_the_director_knows:
  fixes director recipient :: "'a" and endSought :: "'g" and orders :: "'a \<Rightarrow> 'a \<Rightarrow> 'g \<Rightarrow> bool"
    and tends knows :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes command: "orders director recipient endSought"
    and effect: "\<And>p q g. orders p q g \<Longrightarrow> tends q g"
    and direction: "\<And>p q g. orders p q g \<Longrightarrow> knows p g" and unaware: "\<not> knows recipient endSought"
  shows "director \<noteq> recipient \<and> tends recipient endSought \<and> (\<exists>p. knows p endSought) \<and>
    \<not> (\<forall>p g. tends p g \<longrightarrow> knows p g)"
proof -
  have d: "tends recipient endSought \<and> \<not> (\<forall>p g. tends p g \<longrightarrow> knows p g)"
    by (rule receiving_direction_to_an_end_can_leave_the_directors_end_unknown[where director=director and subject=recipient and g=endSought and orders=orders and aims=tends and knows=knows, OF command effect unaware])
  have known: "knows director endSought" by (rule direction[OF command])
  have diff: "director \<noteq> recipient" using known unaware by auto
  from d known diff show ?thesis by blast
qed

end
