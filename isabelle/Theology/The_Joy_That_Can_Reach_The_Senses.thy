theory The_Joy_That_Can_Reach_The_Senses
  imports Moral_Virtue_Passion Moral_Measured_Passion
begin

lemma perfecting_sensitive_appetite_can_require_its_exercise_and_exclude_its_disorder:
  fixes exercised idle due disordered :: "'a \<Rightarrow> bool"
  assumes obedient: "exercised occasion" and formation: "\<forall>a. exercised a \<longrightarrow> due a"
    and inactivity: "\<forall>a. idle a \<longrightarrow> \<not> due a" and measured: "\<forall>a. due a \<longrightarrow> \<not> disordered a"
  shows "(due occasion \<and> \<not> disordered occasion \<and> \<not> idle occasion) \<and> \<not> (\<forall>a. exercised a \<longrightarrow> idle a)"
proof -
  have active: "\<not> idle occasion" by (rule virtue_of_passion_orders_sensitive_exercise[where exercised=exercised and idle=idle and duePassion=due and act=occasion, OF obedient formation inactivity])
  show ?thesis using active obedient formation measured by auto
qed

lemma volitional_joy_in_a_just_deed_need_not_always_issue_in_sensible_delight:
  fixes just willJoy overflow senseJoy :: "'a \<Rightarrow> bool"
  assumes deeds: "just quiet \<and> just abundant" and justice: "\<forall>a. just a \<longrightarrow> willJoy a"
    and further: "\<forall>a. overflow a \<longrightarrow> senseJoy a" and full: "overflow abundant" and quietude: "\<not> senseJoy quiet"
  shows "(willJoy quiet \<and> \<not> senseJoy quiet) \<and> (willJoy abundant \<and> senseJoy abundant) \<and> \<not> (\<forall>a. just a \<longrightarrow> senseJoy a)"
  using assms by auto

lemma greater_perfection_can_extend_governance_to_another_power_while_disorder_is_excluded:
  fixes governed disordered :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes different: "will \<noteq> appetite" and choice: "governed person will" and affect: "governed person appetite"
    and measure: "\<forall>p f. governed p f \<longrightarrow> \<not> disordered p f"
  shows "(\<exists>x y. x \<noteq> y \<and> governed person x \<and> governed person y) \<and> \<not> disordered person appetite"
proof -
  have both: "\<exists>x y. x \<noteq> y \<and> governed person x \<and> governed person y" by (rule regulated_affection_extends_rational_good[where governed=governed and will=will and appetite=appetite and p=person, OF different choice affect])
  show ?thesis by (rule conjI[OF both]) (use measure affect in auto)
qed

lemma excluding_every_affection_that_inclines_to_sin_need_not_exclude_every_affection:
  "(\<forall>x::bool. x = True \<longrightarrow> \<not> (x = False)) \<and> (True \<and> False = False) \<and> \<not> (\<forall>x::bool. True \<longrightarrow> \<not> (x = False))"
  by auto

lemma human_goodness_does_not_require_sharing_the_absence_of_sensitive_appetite_in_an_immaterial_agent:
  fixes good sensitive embodies :: "'b \<Rightarrow> bool"
  assumes common: "good immaterial \<and> good human" and without: "\<not> sensitive immaterial"
    and body: "embodies human" and nature: "\<forall>b. embodies b \<longrightarrow> sensitive b"
  shows "(good immaterial \<and> \<not> sensitive immaterial) \<and> (good human \<and> sensitive human) \<and> \<not> (\<forall>b. good b \<longrightarrow> \<not> sensitive b)"
  using assms by auto

end
