theory The_Rule_In_The_Matter_And_The_Measure_Of_The_Debt
  imports The_Debt_And_The_Movement_Of_Anger Moral_Virtue_Mean
begin

lemma a_rule_can_measure_an_appetitive_act_distinct_from_the_act_of_apprehension:
  fixes appetitive cognitive measuredByReason :: "'a \<Rightarrow> bool"
  assumes "appetitive act" "\<forall>x. appetitive x \<longrightarrow> \<not> cognitive x" "measuredByReason act"
  shows "(appetitive act \<and> measuredByReason act) \<and> \<not> (\<forall>x. measuredByReason x \<longrightarrow> cognitive x)"
  using assms by blast

lemma the_payers_pleasure_cannot_substitute_for_the_due_in_a_payment:
  fixes due paid short :: nat and pleased :: "nat \<Rightarrow> bool"
  assumes equal: "paid=due" and less: "short<due" and reluctant: "\<not> pleased paid" and delighted: "pleased short"
  shows "meets_due due paid \<and> \<not> meets_due due short \<and> \<not> (\<forall>amount. pleased amount \<longleftrightarrow> meets_due due amount)"
proof -
  have test: "(meets_due due paid \<and> \<not> pleased paid) \<and> (\<not> meets_due due short \<and> pleased short)"
    by (rule exact_payment_and_underpayment_are_measured_even_when_the_payers_feelings_are_reversed[where due=due and paid=paid and short=short and pleased=pleased, OF equal less reluctant delighted])
  show ?thesis using test by blast
qed

lemma one_proportional_distribution_can_determine_two_unequal_shares:
  fixes unit firstWeight secondWeight :: nat
  assumes "0 < unit" "firstWeight < secondWeight"
  shows "unit * firstWeight < unit * secondWeight \<and> \<not> (\<exists>share. unit * firstWeight = share \<and> unit * secondWeight = share)"
proof -
  have ordered: "unit * firstWeight < unit * secondWeight" using assms by simp
  then show ?thesis by auto
qed

lemma rationally_determinate_responses_for_two_people_need_not_be_a_single_quantity:
  fixes due response :: "'a \<Rightarrow> 'm"
  assumes diff: "due first \<noteq> due second" and fits: "\<forall>x. response x = due x"
  shows "(response first = due first \<and> response second = due second) \<and> response first \<noteq> response second \<and>
     \<not> (\<exists>amount. due first = amount \<and> due second = amount)"
proof -
  have neither: "\<not> (\<exists>amount. due first = amount \<and> due second = amount)"
    by (rule the_person_relative_mean_can_vary[where due=due and a=first and b=second, OF diff])
  show ?thesis using fits[rule_format, of first] fits[rule_format, of second] diff neither by simp
qed

end
