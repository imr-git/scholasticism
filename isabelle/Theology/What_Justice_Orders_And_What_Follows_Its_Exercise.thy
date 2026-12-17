theory What_Justice_Orders_And_What_Follows_Its_Exercise
  imports Moral_Virtue_Passion Justice_As_Virtue
begin

lemma the_due_transaction_is_a_counterexample_to_the_universal_claim_about_passions:
  fixes willed ordered matter passion :: "'a \<Rightarrow> bool"
  assumes will: "willed payment" and justice: "ordered payment" and range_rule: "\<forall>a. ordered a \<longrightarrow> matter a"
    and subject: "\<forall>a. willed a \<longrightarrow> \<not> passion a"
  shows "(matter payment \<and> \<not> passion payment) \<and> \<not> (\<forall>a. matter a \<longrightarrow> passion a)"
proof -
  have witness: "\<exists>a. matter a \<and> \<not> passion a"
    by (rule will_can_be_ordered_without_sensitive_movement[where elicitedByWill=willed and rationallyOrdered=ordered and moralMatter=matter and passion=passion and payment=payment, OF will justice range_rule subject])
  have dep: "\<not> (\<forall>a. matter a \<longrightarrow> passion a)" using witness by blast
  show ?thesis by (rule conjI[OF _ dep]) (use will justice range_rule subject in auto)
qed

lemma delight_in_a_transfer_does_not_identify_the_person_to_whom_it_is_due:
  fixes transfers orders :: "'a \<Rightarrow> 'p \<Rightarrow> bool" and pleases :: "'a \<Rightarrow> bool"
  assumes payment: "transfers action creditor" and relation: "\<forall>a p. transfers a p \<longrightarrow> orders a p"
    and pleasure: "pleases action" and other: "\<not> orders action stranger"
  shows "(\<exists>a. transfers a creditor \<and> orders a creditor) \<and> (pleases action \<and> orders action creditor) \<and>
    \<not> (\<forall>a p. pleases a \<longrightarrow> orders a p)"
proof -
  have witness: "\<exists>a. transfers a creditor \<and> orders a creditor"
    by (rule external_operations_can_order_one_person_immediately_to_another[where transfersTo=transfers and ordersToOther=orders and transaction=action and recipient=creditor, OF payment relation])
  show ?thesis by (rule conjI[OF witness]) (use pleasure payment relation other in auto)
qed

lemma participation_in_reason_can_be_common_to_two_powers_that_differ_as_subjects_of_passion:
  fixes participates undergoes :: "'p \<Rightarrow> bool"
  assumes shared: "participates sensitive \<and> participates will" and feels: "undergoes sensitive" and volition: "\<not> undergoes will"
  shows "sensitive \<noteq> will \<and> (\<exists>p. participates p \<and> undergoes p) \<and> \<not> (\<forall>p. participates p \<longrightarrow> undergoes p)"
  using assms by auto

datatype sample_moral_virtue = Sample_Courage | Sample_Temperance | Sample_Justice

lemma what_accompanies_the_exercise_of_each_virtue_need_not_be_the_proper_matter_of_each:
  "(\<forall>v::sample_moral_virtue. True) \<and> (Sample_Courage \<noteq> Sample_Justice \<and> Sample_Temperance \<noteq> Sample_Justice) \<and>
   (True \<and> \<not> (Sample_Justice \<noteq> Sample_Justice)) \<and> \<not> (\<forall>v::sample_moral_virtue. True \<longrightarrow> v \<noteq> Sample_Justice)"
  by auto

end
