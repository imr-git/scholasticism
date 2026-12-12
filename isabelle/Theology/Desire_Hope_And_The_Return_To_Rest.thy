theory Desire_Hope_And_The_Return_To_Rest
  imports Moral_Passion_Order
begin

lemma the_range_of_simple_good_includes_arduous_goods_and_can_exceed_their_range:
  fixes good arduous :: "'o \<Rightarrow> bool"
  assumes "good prize" "arduous prize" "good easy" "\<not> arduous easy"
  shows "(\<forall>x. good x \<and> arduous x \<longrightarrow> good x) \<and> (\<exists>x. good x \<and> arduous x) \<and>
    \<not> (\<forall>x. good x \<longrightarrow> arduous x) \<and> \<not> (\<forall>x. good x \<longrightarrow> \<not> arduous x)"
  using assms by blast

lemma the_joy_intended_first_can_follow_hope_in_the_order_of_execution:
  shows "stage Desire < stage Joy \<and> (\<exists>intention :: passion \<Rightarrow> nat.
    intention Joy < intention Hope \<and> stage Hope < stage Joy)"
proof -
  note first = conjunct1[OF hope_between_desire_and_joy]
  note last = conjunct2[OF hope_between_desire_and_joy]
  have prior: "stage Desire < stage Joy" by (rule less_trans[OF first last])
  have "\<exists>intention :: passion \<Rightarrow> nat. intention Joy < intention Hope \<and> stage Hope < stage Joy"
    by (rule exI[where x="\<lambda>p. if p = Joy then 0 else 1"], simp add: last)
  with prior show ?thesis by blast
qed

lemma sorrow_can_follow_fear_and_precede_anger_in_the_same_course_of_events:
  shows "\<exists>occurrence :: passion \<Rightarrow> nat.
    occurrence Fear < occurrence Sorrow \<and> occurrence Sorrow < occurrence Anger \<and>
    occurrence Anger < occurrence Joy \<and> \<not> (stage Sorrow < stage Anger)"
  by (rule exI[where x="\<lambda>p. if p = Sorrow then 1 else if p = Anger then 2 else if p = Joy then 3 else 0"], simp)

lemma removing_what_blocks_enjoyment_can_come_after_the_desire_it_serves:
  fixes desiring clearing resting :: nat
  assumes "desiring < clearing" "clearing < resting"
  shows "clearing < resting \<and> desiring < resting \<and> \<not> clearing < desiring"
  using assms by auto

end
