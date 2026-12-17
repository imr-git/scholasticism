theory Moral_Attainment
  imports Moral_Candidates
begin

lemma uncreated_object_created_attainment:
  fixes created inheres :: "'g \<Rightarrow> bool"
    and god object attainment :: "'g"
  assumes "object = god"
    "\<not> created god"
    "inheres attainment"
    "\<forall> x. inheres x \<longrightarrow> created x"
  shows "\<not> created object \<and> created attainment \<and> object \<noteq> attainment"
  using assms by blast

lemma operation_as_second_act:
  fixes form operation stillPotential ultimateAct :: "'g \<Rightarrow> bool"
    and happiness :: "'g"
  assumes "form happiness \<or> operation happiness"
    "\<forall> x. form x \<longrightarrow> stillPotential x"
    "ultimateAct happiness"
    "\<forall> x. ultimateAct x \<longrightarrow> \<not> stillPotential x"
  shows "operation happiness"
  using assms by blast

lemma sensation_cannot_unite_to_uncreated_good:
  fixes sense essential :: "'act \<Rightarrow> bool"
    and corporeal :: "'g \<Rightarrow> bool"
    and reaches :: "'act \<Rightarrow> 'g \<Rightarrow> bool"
    and god :: "'g"
    and a :: "'act"
  assumes "\<forall> x g. sense x \<longrightarrow> reaches x g \<longrightarrow> corporeal g"
    "\<forall> x. essential x \<longrightarrow> reaches x god"
    "\<not> corporeal god"
    "sense a"
  shows "\<not> essential a"
  using assms by blast

lemma attainment_precedes_delight:
  fixes intellectual desire delight bringsPresent presupposes :: "'act \<Rightarrow> bool"
    and a :: "'act"
  assumes "intellectual a \<or> desire a \<or> delight a"
    "\<forall> x. desire x \<longrightarrow> \<not> bringsPresent x"
    "\<forall> x. delight x \<longrightarrow> presupposes x"
    "\<forall> x. presupposes x \<longrightarrow> \<not> bringsPresent x"
    "bringsPresent a"
  shows "intellectual a"
  using assms by blast

lemma contemplation_and_finality:
  fixes practical contemplative :: "'g \<Rightarrow> bool"
    and subordinate :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and act :: "'g"
  assumes "practical act \<or> contemplative act"
    "\<forall> x. practical x \<longrightarrow> (\<exists> y. subordinate x y)"
    "final_good subordinate act"
  shows "contemplative act"
  using assms unfolding final_good_def by blast

lemma scope_of_speculative_science:
  fixes byScience throughPrinciples fromSense :: "'g \<Rightarrow> bool"
    and separateEssence :: "'g"
  assumes "\<forall> g. byScience g \<longrightarrow> throughPrinciples g"
    "\<forall> g. throughPrinciples g \<longrightarrow> fromSense g"
    "\<not> fromSense separateEssence"
  shows "\<not> byScience separateEssence"
  using assms by blast

lemma angelic_truth_participated:
  fixes angel receivedBeing receivedTruth completes :: "'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "angel g"
    "\<forall> x. angel x \<longrightarrow> receivedBeing x"
    "\<forall> x. receivedBeing x \<longrightarrow> receivedTruth x"
    "\<forall> x. completes x \<longrightarrow> \<not> receivedTruth x"
  shows "\<not> completes g"
  using assms by blast

lemma first_cause_must_be_known_in_essence:
  fixes knowsCause seesEssence seeksEssence satisfied :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "knowsCause p"
    "\<forall> x. knowsCause x \<longrightarrow> \<not> seesEssence x \<longrightarrow> seeksEssence x"
    "\<forall> x. satisfied x \<longrightarrow> \<not> seeksEssence x"
    "satisfied p"
  shows "seesEssence p"
  using assms by blast

end
