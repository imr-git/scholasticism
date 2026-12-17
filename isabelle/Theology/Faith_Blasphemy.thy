theory Faith_Blasphemy
  imports Faith_Apostasy
begin

lemma a_spoken_denial_can_reverse_what_faith_confesses:
  fixes confessed denied :: "'t \<Rightarrow> bool"
    and perfection :: "'t"
  assumes "confessed perfection"
    "denied perfection"
  shows "\<not> (\<forall> t. confessed t \<longrightarrow> \<not> denied t)"
  using assms by blast

lemma derogation_from_the_good_loved_by_charity_opposes_its_principle:
  fixes derogates :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and objectOfCharity :: "'g \<Rightarrow> bool"
    and opposesCharity mortalInKind :: "'a \<Rightarrow> bool"
    and deed :: "'a"
    and divineGoodness :: "'g"
  assumes "derogates deed divineGoodness"
    "objectOfCharity divineGoodness"
    "\<forall> a g. derogates a g \<longrightarrow> objectOfCharity g \<longrightarrow> opposesCharity a"
    "\<forall> a. opposesCharity a \<longrightarrow> mortalInKind a"
  shows "mortalInKind deed"
  using assms by blast

lemma expressed_detestation_compounds_two_aggravations:
  fixes graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and dissent detestation speech :: "'a"
  assumes "graver detestation dissent"
    "graver speech detestation"
    "\<forall> x y z. graver x y \<longrightarrow> graver y z \<longrightarrow> graver x z"
  shows "graver speech dissent"
  using assms by blast

lemma regret_for_a_penalty_does_not_entail_hatred_of_the_deed:
  fixes regretsPenalty stillLovesDeed rejectsDeed :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "regretsPenalty a"
    "stillLovesDeed a"
    "\<forall> x. stillLovesDeed x \<longrightarrow> \<not> rejectsDeed x"
  shows "\<not> (\<forall> x. regretsPenalty x \<longrightarrow> rejectsDeed x)"
  using assms by blast

end
