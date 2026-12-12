theory Unforeseen_Loss_And_The_Ground_Of_Its_Imputation
  imports Moral_Ignorance
begin

lemma two_unforeseen_effects_can_differ_in_imputability_because_only_one_risk_was_negligently_overlooked:
  fixes invincible canLearn duty negligent foreseen illicit charge :: "'a \<Rightarrow> bool"
  assumes unseen: "\<not> foreseen accident \<and> \<not> foreseen omitted" and unexpected: "invincible accident"
    and lim: "\<forall> a. invincible a \<longrightarrow> \<not> canLearn a" and responsible: "\<forall> a. negligent a \<longrightarrow> duty a \<and> canLearn a"
    and missed: "illicit omitted \<and> negligent omitted" and criterion: "\<forall> a. charge a \<longleftrightarrow> illicit a \<and> negligent a"
  shows "(\<not> foreseen accident \<and> \<not> charge accident) \<and> (\<not> foreseen omitted \<and> charge omitted) \<and> \<not> (\<forall> a. \<not> foreseen a \<longrightarrow> \<not> charge a)"
  using invincible_ignorance_is_not_negligence[where invincible=invincible and canLearn=canLearn and duty=duty and negligent=negligent and a=accident] assms by blast

lemma a_penalty_can_follow_the_gravity_of_a_fault_even_where_contempt_for_the_penalty_is_absent:
  fixes knows disregards :: "'a \<Rightarrow> bool" and gravity penalty :: "'a \<Rightarrow> nat"
  assumes "\<not> knows theft \<and> \<not> knows graver" "\<forall> a. disregards a \<longrightarrow> knows a"
    "gravity theft < gravity graver" "\<forall> a b. gravity a < gravity b \<longrightarrow> penalty a < penalty b"
  shows "(penalty theft < penalty graver \<and> \<not> disregards theft \<and> \<not> disregards graver) \<and> \<not> (\<forall> a b. penalty a < penalty b \<longrightarrow> disregards b)"
  using assms by blast

end
