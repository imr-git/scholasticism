theory The_Debt_And_The_Movement_Of_Anger
  imports Moral_Virtue_Species Justice_As_Virtue
begin

lemma a_good_action_can_be_an_effect_of_a_virtue_whose_proper_matter_is_a_passion:
  fixes produces :: "'v \<Rightarrow> 'a \<Rightarrow> bool" and good :: "'a \<Rightarrow> bool" and aboutAction aboutPassion :: "'v \<Rightarrow> bool"
  assumes work: "produces v exercise" and right: "good exercise" and matter: "aboutPassion v"
    and distinct: "\<forall>w. aboutPassion w \<longrightarrow> \<not> aboutAction w"
  shows "(\<exists>a. produces v a \<and> good a) \<and> aboutPassion v \<and> \<not> (\<forall>w. (\<exists>a. produces w a \<and> good a) \<longrightarrow> aboutAction w)"
  using assms by blast

lemma affection_in_each_sale_does_not_make_its_due_determine_the_sellers_feeling:
  fixes due :: "'s \<Rightarrow> 'g" and feeling :: "'s \<Rightarrow> 'f" and accompanies :: "'s \<Rightarrow> 'f \<Rightarrow> bool"
  assumes attendance: "\<forall>s. accompanies s (feeling s)" and debt: "due first = due second" and variation: "feeling first \<noteq> feeling second"
  shows "(accompanies first (feeling first) \<and> accompanies second (feeling second)) \<and> \<not> (\<forall>x y. due x = due y \<longrightarrow> feeling x = feeling y)"
proof -
  have distinct: "\<not> (\<forall>x y. due x = due y \<longrightarrow> feeling x = feeling y)"
    by (rule an_inward_passion_need_not_alter_an_external_due[where due=due and feeling=feeling and first=first and second=second, OF debt variation])
  show ?thesis using attendance distinct by auto
qed

lemma the_unjust_blow_and_the_excess_of_anger_are_distinct_failures_in_one_deed:
  fixes wrong anger unjust immoderate :: "'a \<Rightarrow> bool"
  assumes violated: "wrong blow" and motive: "anger blow" and justice: "\<forall>a. wrong a \<longrightarrow> unjust a"
    and meekness: "\<forall>a. anger a \<longrightarrow> immoderate a" and restrained: "anger restraint \<and> \<not> unjust restraint"
  shows "(unjust blow \<and> immoderate blow) \<and> \<not> (\<forall>a. immoderate a \<longrightarrow> unjust a)"
proof -
  have both: "unjust blow \<and> immoderate blow" by (rule external_due_and_interior_measure_can_both_fail[where violatesDue=wrong and excessiveAnger=anger and unjust=unjust and violatesMeekness=immoderate and a=blow, OF violated motive justice meekness])
  show ?thesis using both restrained meekness by blast
qed

lemma exact_payment_and_underpayment_are_measured_even_when_the_payers_feelings_are_reversed:
  fixes due paid short :: nat and pleased :: "nat \<Rightarrow> bool"
  assumes equal: "paid = due" and less: "short < due" and reluctant: "\<not> pleased paid" and delighted: "pleased short"
  shows "(meets_due due paid \<and> \<not> pleased paid) \<and> (\<not> meets_due due short \<and> pleased short)"
proof -
  have paidTest: "meets_due due paid = (\<not> paid < due \<and> \<not> due < paid)" by (rule the_external_mean_is_neither_excess_nor_defect)
  have shortTest: "meets_due due short = (\<not> short < due \<and> \<not> due < short)" by (rule the_external_mean_is_neither_excess_nor_defect)
  show ?thesis using paidTest shortTest assms by auto
qed

lemma an_ordered_affection_can_issue_in_a_due_act_also_performed_from_another_motive:
  fixes motiveRight deedRight :: "'s \<Rightarrow> bool"
  assumes moves: "\<forall>x. motiveRight x \<longrightarrow> deedRight x" and wellDisposed: "motiveRight first"
    and other: "deedRight second \<and> \<not> motiveRight second"
  shows "(motiveRight first \<and> deedRight first) \<and> (deedRight second \<and> \<not> motiveRight second) \<and> \<not> (\<forall>x. deedRight x = motiveRight x)"
  using assms by blast

end
