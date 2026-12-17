theory A_Head_As_An_Origin_And_As_An_End_That_Directs
  imports The_Beginning_Of_Pride_And_The_Beginning_Of_Sin
begin

lemma the_inference_from_root_to_a_unique_head_requires_that_every_metaphorical_head_be_the_first_source_of_nourishment:
  fixes avarice :: "'v"
    and head root :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. root v \<longrightarrow> v = avarice"
    "\<forall> v. head v \<longrightarrow> root v"
  shows "\<forall> v. head v \<longrightarrow> v = avarice"
  using assms by blast

lemma a_secondary_source_can_be_a_head_for_its_own_followers_while_itself_descending_from_an_earlier_root:
  fixes pride head first second :: "'v"
    and capital :: "'v \<Rightarrow> bool"
    and origin :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "capital head"
    "origin head first \<and> origin head second"
    "\<forall> v. capital v \<longrightarrow> origin pride v"
    "\<forall> x y z. origin x y \<longrightarrow> origin y z \<longrightarrow> origin x z"
    "pride \<noteq> head"
  shows "(origin head first \<and> origin head second) \<and> (origin pride first \<and> origin pride second) \<and> pride \<noteq> head"
proof -
 have firstMed: "\<exists>v. capital v \<and> origin v first" and secondMed: "\<exists>v. capital v \<and> origin v second" using assms(1,2) by blast+
 note a = capital_vices_can_mediate_the_origin_of_particular_faults[where pride=pride and fault=first and capital=capital and origin=origin, OF firstMed assms(3,4)]
 note b = capital_vices_can_mediate_the_origin_of_particular_faults[where pride=pride and fault=second and capital=capital and origin=origin, OF secondMed assms(3,4)]
 from a b assms(2,5) show ?thesis by blast
qed

lemma the_objection_excludes_headship_from_a_disordered_act_by_treating_every_directive_order_as_due_moral_order:
  fixes wrong :: "'a"
    and head orderedDue :: "'a \<Rightarrow> bool"
  assumes "\<not> orderedDue wrong"
    "\<forall> a. head a \<longrightarrow> orderedDue a"
  shows "\<not> head wrong"
  using assms by blast

lemma loss_of_due_order_and_direction_to_a_partial_good_can_be_true_of_the_same_act_under_different_descriptions:
  fixes act :: "'a"
    and endGood :: "'g"
    and sought serves :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and defect rightlyOrdered :: "'a \<Rightarrow> bool"
  assumes "sought act endGood"
    "\<forall> a g. sought a g \<longrightarrow> serves a g"
    "defect act"
    "\<forall> a. defect a \<longrightarrow> \<not> rightlyOrdered a"
  shows "(serves act endGood \<and> \<not> rightlyOrdered act) \<and> \<not> (\<forall> a g. serves a g \<longrightarrow> rightlyOrdered a)"
  using assms by blast

lemma the_penal_sense_can_range_over_offenses_from_distinct_kinds_and_so_cannot_by_itself_select_a_single_kind:
  fixes first second :: "'a"
    and kind :: "'a \<Rightarrow> 'k"
    and incursPenalty :: "'a \<Rightarrow> bool"
  assumes "incursPenalty first \<and> incursPenalty second"
    "kind first \<noteq> kind second"
  shows "\<not> (\<exists> k. \<forall> a. incursPenalty a \<longrightarrow> kind a = k)"
  using assms by metis

lemma the_penalty_sense_of_capital_supplies_no_inference_to_the_directive_sense_without_a_connection_between_their_criteria:
  fixes penal other :: "'a"
  assumes "penal \<noteq> other"
  shows "\<exists>directs. directs other \<and> \<not> directs penal"
  by (rule exI[of _ "\<lambda>a. a = other"]) (use assms in simp)

lemma gregorys_sequence_from_vainglory_to_envy_supplies_a_concrete_secondary_origin_in_the_enumeration:
  fixes pride glory envy :: "'v"
    and childOf :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and givesRise :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "childOf glory pride"
    "childOf envy glory"
    "\<forall> x y. childOf y x \<longrightarrow> givesRise x y"
    "glory \<noteq> pride"
  shows "(givesRise pride glory \<and> givesRise glory envy) \<and> \<not> (\<forall> v. givesRise v envy \<longrightarrow> v = pride)"
  using assms by blast

lemma two_distinct_subordinate_acts_can_have_one_directive_vice_when_they_serve_the_same_characteristic_end:
  fixes head :: "'v"
    and first second :: "'a"
    and forEnd guidedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
  assumes "capital head"
    "forEnd first head \<and> forEnd second head"
    "\<forall> a h. capital h \<longrightarrow> forEnd a h \<longrightarrow> guidedBy a h"
    "first \<noteq> second"
  shows "(guidedBy first head \<and> guidedBy second head) \<and> \<not> (\<forall> a b. guidedBy a head \<longrightarrow> guidedBy b head \<longrightarrow> a = b)"
proof -
 have f: "forEnd first head" and s: "forEnd second head" using assms(2) by blast+
 note a = a_capital_vice_directs_other_faults_by_the_end[where forEndOf=forEnd and guidedBy=guidedBy and capital=capital and v=head and a=first, OF assms(1) f assms(3)]
 note b = a_capital_vice_directs_other_faults_by_the_end[where forEndOf=forEnd and guidedBy=guidedBy and capital=capital and v=head and a=second, OF assms(1) s assms(3)]
 from a b assms(4) show ?thesis by blast
qed

end
