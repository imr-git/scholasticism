theory Faith_Confession
  imports Faith_Interior_Act
begin

lemma confessing_faith_is_an_exterior_act_of_the_same_virtue:
  fixes expressesBelief servesFaithEnd actOfFaith :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "expressesBelief speech"
    "\<forall> x. expressesBelief x \<longrightarrow> servesFaithEnd x"
    "\<forall> x. servesFaithEnd x \<longrightarrow> actOfFaith x"
  shows "actOfFaith speech"
  using assms by blast

lemma a_positive_precept_can_require_profession_on_a_particular_occasion:
  fixes divineHonor neighborNeeds dueProfession :: "'a \<Rightarrow> bool"
    and occasion :: "'a"
  assumes "divineHonor occasion \<or> neighborNeeds occasion"
    "\<forall> x. divineHonor x \<longrightarrow> dueProfession x"
    "\<forall> x. neighborNeeds x \<longrightarrow> dueProfession x"
  shows "dueProfession occasion"
  using assms by blast

end
