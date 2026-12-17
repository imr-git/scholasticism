theory Pretense_And_Hypocrisy
  imports Lying_And_Signification
begin

lemma a_deed_can_carry_the_false_signification_of_a_lie:
  fixes feigns truthfullySignifies goodAsSign :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "feigns deed"
    "\<forall> a. feigns a \<longrightarrow> \<not> truthfullySignifies a"
    "\<forall> a. goodAsSign a \<longrightarrow> truthfullySignifies a"
  shows "\<not> goodAsSign deed"
proof -
  have all: "\<forall>a. feigns a \<longrightarrow> \<not> goodAsSign a"
    using assms(2,3) by (rule a_good_purpose_cannot_supply_a_missing_due_object)
  from all assms(1) show ?thesis by blast
qed

lemma hypocrisy_is_the_pretense_of_a_virtue_or_persona_one_lacks:
  fixes hypocrisy feigning assumesPersona :: "'a \<Rightarrow> bool"
    and otherPretense :: "'a"
  assumes "\<forall> a. hypocrisy a \<longrightarrow> assumesPersona a"
    "feigning otherPretense"
    "\<not> assumesPersona otherPretense"
  shows "\<exists> a. feigning a \<and> \<not> hypocrisy a"
  using assms by blast

lemma direct_opposition_of_hypocrisy_follows_its_representational_object:
  fixes feignsVirtue misrepresentsSelf directlyOpposesTruth :: "'a \<Rightarrow> bool"
    and pretense :: "'a"
  assumes "feignsVirtue pretense"
    "\<forall> a. feignsVirtue a \<longrightarrow> misrepresentsSelf a"
    "\<forall> a. misrepresentsSelf a \<longrightarrow> directlyOpposesTruth a"
  shows "directlyOpposesTruth pretense"
  using assms by blast

lemma indifference_to_holiness_is_a_further_condition_beyond_mere_pretense:
  fixes feignsPerfection indifferentToAllHoliness :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "feignsPerfection act"
    "\<not> indifferentToAllHoliness act"
  shows "\<not> (\<forall> a. feignsPerfection a \<longrightarrow> indifferentToAllHoliness a)"
  using assms by blast

end
