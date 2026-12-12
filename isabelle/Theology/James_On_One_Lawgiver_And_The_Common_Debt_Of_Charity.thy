theory James_On_One_Lawgiver_And_The_Common_Debt_Of_Charity
  imports Goods_Ordered_To_Ends_And_Virtues_Opposed_To_Faults
begin

lemma one_transgression_can_answer_to_the_common_lawgiver_and_oppose_charity_without_instantiating_every_prohibited_action:
  fixes lighter graver :: "'a"
    and first second :: "'c"
    and giver :: "'c \<Rightarrow> 'l"
    and violates :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and accountable :: "'a \<Rightarrow> 'l \<Rightarrow> bool"
    and againstCharity :: "'a \<Rightarrow> bool"
    and gravity :: "'a \<Rightarrow> nat"
  assumes "violates lighter first"
    "\<not> violates lighter second"
    "violates graver second"
    "\<forall> a c. violates a c \<longrightarrow> againstCharity a"
    "gravity lighter < gravity graver"
    "giver first = giver second"
    "\<forall> a c. violates a c \<longrightarrow> accountable a (giver c)"
  shows "(accountable lighter (giver second) \<and> againstCharity lighter \<and> \<not> (\<forall> c. violates lighter c)) \<and> \<not> (\<forall> x y. againstCharity x \<longrightarrow> againstCharity y \<longrightarrow> gravity x = gravity y)"
proof -
  have pair: "violates lighter first \<and> \<not> violates lighter second" using assms(1,2) by blast
  note j = transgressing_one_of_two_commands_from_one_lawgiver_can_incur_liability_to_him_without_committing_the_other_transgression[where person=lighter and first=first and second=second and giver=giver and violates=violates and liableTo=accountable, OF assms(6) pair assms(7)]
  note l = the_distinction_between_the_root_of_all_the_commandments_and_each_separate_deed_preserves_the_scope_of_jamess_conclusion[where lighter=lighter and graver=graver and adultery=first and murder=second and violates=violates and opposesCharity=againstCharity and gravity=gravity, OF assms(1-5)]
  from j l show ?thesis by blast
qed

end
