theory Justice_As_Virtue
  imports Justice_And_Right
begin

lemma a_single_delivery_need_not_establish_a_stable_will_to_render_what_is_due:
  fixes paysOnOccasion stableChoice habitOfJustice :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "paysOnOccasion agent"
    "\<not> stableChoice agent"
    "\<forall> p. habitOfJustice p \<longrightarrow> stableChoice p"
  shows "paysOnOccasion agent \<and> \<not> habitOfJustice agent"
  using assms by blast

lemma different_parts_of_one_agent_do_not_supply_two_distinct_persons:
  fixes bearer :: "'f \<Rightarrow> 'p"
    and reason appetite :: "'f"
    and person :: "'p"
  assumes "bearer reason = person"
    "bearer appetite = person"
  shows "\<not> (bearer reason \<noteq> bearer appetite)"
  using assms by metis

lemma giving_the_other_person_what_is_due_makes_the_operation_good:
  fixes rendersDue accordsWithReason goodOperation :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "rendersDue deed"
    "\<forall> a. rendersDue a \<longrightarrow> accordsWithReason a"
    "\<forall> a. accordsWithReason a \<longrightarrow> goodOperation a"
  shows "goodOperation deed"
  using assms by blast

lemma a_relational_object_requires_the_appetite_informed_by_reason:
  fixes reaches :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and sensible :: "'o \<Rightarrow> bool"
    and senseAppetite :: "'p"
    and dueRelation :: "'o"
  assumes "\<forall> x. reaches senseAppetite x \<longrightarrow> sensible x"
    "\<not> sensible dueRelation"
  shows "\<not> reaches senseAppetite dueRelation"
  using assms by blast

lemma legal_justice_can_direct_an_act_of_another_virtue_to_the_common_good:
  fixes properTo :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and servesCommonGood legalJustice :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and virtue :: "'v"
  assumes "properTo act virtue"
    "servesCommonGood act"
    "\<forall> a. servesCommonGood a \<longrightarrow> legalJustice a"
  shows "properTo act virtue \<and> legalJustice act"
  using assms by blast

lemma generality_of_direction_need_not_be_identity_of_every_habit:
  fixes formalEnd :: "'v \<Rightarrow> 'e"
    and legalJustice particularVirtue :: "'v"
  assumes "formalEnd legalJustice \<noteq> formalEnd particularVirtue"
  shows "legalJustice \<noteq> particularVirtue"
  using assms by metis

lemma the_good_of_one_other_person_has_a_distinct_relation_to_action:
  fixes dueTo :: "'a \<Rightarrow> 'p"
    and commonAim :: "'a \<Rightarrow> 'g"
    and first second :: "'a"
  assumes "commonAim first = commonAim second"
    "dueTo first \<noteq> dueTo second"
  shows "\<not> (\<forall> a b. commonAim a = commonAim b \<longrightarrow> dueTo a = dueTo b)"
  using assms by blast

lemma external_operations_can_order_one_person_immediately_to_another:
  fixes transfersTo ordersToOther :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and transaction :: "'a"
    and recipient :: "'p"
  assumes "transfersTo transaction recipient"
    "\<forall> a p. transfersTo a p \<longrightarrow> ordersToOther a p"
  shows "\<exists> a. transfersTo a recipient \<and> ordersToOther a recipient"
  using assms by blast

lemma an_inward_passion_need_not_alter_an_external_due:
  fixes due :: "'s \<Rightarrow> 'g"
    and feeling :: "'s \<Rightarrow> 'd"
    and first second :: "'s"
  assumes "due first = due second"
    "feeling first \<noteq> feeling second"
  shows "\<not> (\<forall> x y. due x = due y \<longrightarrow> feeling x = feeling y)"
  using assms by blast

lemma the_external_mean_is_neither_excess_nor_defect:
  "meets_due due delivered \<longleftrightarrow> \<not> delivered < due \<and> \<not> due < delivered"
  unfolding meets_due_def by auto

lemma the_relevant_recipient_is_the_person_to_whom_the_thing_is_due:
  fixes dueTo deliveredTo :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and rightRecipient :: "'p"
    and goods :: "'g"
  assumes "dueTo goods rightRecipient"
    "\<forall> g p. dueTo g p \<longrightarrow> deliveredTo g p"
  shows "\<exists> p. dueTo goods p \<and> deliveredTo goods p"
  using assms by blast

lemma benefiting_another_gives_particular_justice_a_distinct_excellence:
  fixes ordersAgent goodBeyondAgent :: "'a \<Rightarrow> bool"
    and benefits :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and act :: "'a"
    and neighbor :: "'p"
  assumes "ordersAgent act"
    "benefits act neighbor"
    "\<forall> a p. benefits a p \<longrightarrow> goodBeyondAgent a"
  shows "ordersAgent act \<and> goodBeyondAgent act"
  using assms by blast

end
