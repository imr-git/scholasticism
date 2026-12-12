theory The_Fools_Money_Augustines_Doxology_And_The_Two_Gospel_Sayings
  imports Wealth_And_Honor Fame_And_Power
begin

lemma a_fool_holding_the_price_still_needs_a_receptive_heart_to_acquire_wisdom:
  fixes fool :: "'p"
  assumes funds: "holdsPrice fool" and requires: "\<And>p. learns p \<Longrightarrow> hasHeart p" and lacks: "\<not> hasHeart fool"
  shows "(holdsPrice fool \<and> \<not> learns fool) \<and> \<not> (\<forall>p. holdsPrice p \<longrightarrow> learns p) \<and>
    \<not> (\<forall>p. holdsPrice p \<longrightarrow> hasHeart p)"
  using assms by blast

lemma making_god_known_to_the_nations_need_not_make_the_father_wise:
  fixes before after :: "'t" and wise madeKnown praised :: "'t \<Rightarrow> bool"
  assumes divineWisdom: "\<forall>t. wise t" and hidden: "\<not> madeKnown before" and manifest: "madeKnown after"
    and proclamation: "\<And>t. madeKnown t \<Longrightarrow> praised t"
  shows "(wise before \<and> \<not> madeKnown before) \<and> (wise after \<and> praised after) \<and> before \<noteq> after \<and>
    \<not> (\<forall>t. wise t \<longleftrightarrow> madeKnown t)"
  using assms by auto

lemma marks_warning_alone_leaves_open_the_acknowledgment_promised_in_luke:
  shows "\<exists>(ashamed :: bool \<Rightarrow> bool) confesses disowned acknowledged.
    (\<forall>p. ashamed p \<longrightarrow> disowned p) \<and> (\<forall>p. confesses p \<longrightarrow> \<not> ashamed p) \<and>
    (\<exists>p. ashamed p \<and> disowned p) \<and> (\<exists>p. confesses p \<and> \<not> acknowledged p)"
  by (rule exI[of _ "\<lambda>p. p = False"], rule exI[of _ "\<lambda>p. p = True"],
      rule exI[of _ "\<lambda>p. p = False"], rule exI[of _ "\<lambda>_. False"]) auto

end
