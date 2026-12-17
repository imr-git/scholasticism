theory Charity_As_Friendship
  imports Hope_Precepts
begin

definition friends_through ::
  "('p \<Rightarrow> 'p \<Rightarrow> bool) \<Rightarrow> ('p \<Rightarrow> 'g \<Rightarrow> bool) \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool" where
  "friends_through wishes shares g a b \<longleftrightarrow>
    wishes a b \<and> wishes b a \<and> shares a g \<and> shares b g"

lemma reciprocity_and_communicated_beatitude_ground_friendship:
  assumes "wishes god human" "wishes human god" "communicates god human beatitude"
    "\<And>a b g. communicates a b g \<Longrightarrow> shares a g \<and> shares b g"
  shows "friends_through wishes shares beatitude human god"
  using assms unfolding friends_through_def by blast

lemma a_ready_supernatural_act_requires_an_intrinsic_inclination:
  fixes promptAndDelightful hasIntrinsicPrinciple naturalPowerSuffices addedForm :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "promptAndDelightful act"
    "\<forall> a. promptAndDelightful a \<longrightarrow> hasIntrinsicPrinciple a"
    "\<forall> a. hasIntrinsicPrinciple a \<longrightarrow> naturalPowerSuffices a \<or> addedForm a"
    "\<not> naturalPowerSuffices act"
  shows "addedForm act"
  using assms by blast

lemma union_with_the_divine_rule_meets_the_measure_of_virtue:
  fixes unitesWithGod reachesRule goodOperation :: "'v \<Rightarrow> bool"
    and charity :: "'v"
  assumes "unitesWithGod charity"
    "\<forall> v. unitesWithGod v \<longrightarrow> reachesRule v"
    "\<forall> v. reachesRule v \<longrightarrow> goodOperation v"
  shows "goodOperation charity"
  using assms by blast

lemma a_special_formal_good_distinguishes_charity_as_a_special_love:
  fixes objectOf :: "'v \<Rightarrow> 'g"
    and charity other :: "'v"
    and beatitude proximateGood :: "'g"
  assumes "objectOf charity = beatitude"
    "objectOf other = proximateGood"
    "beatitude \<noteq> proximateGood"
  shows "charity \<noteq> other"
  using assms by metis

lemma a_common_end_and_fellowship_leave_one_species_of_charity:
  fixes ultimate :: "'f \<Rightarrow> 'e"
    and fellowship :: "'f \<Rightarrow> 'c"
    and kind :: "'f \<Rightarrow> 'k"
    and first second :: "'f"
  assumes "ultimate first = ultimate second"
    "fellowship first = fellowship second"
    "\<forall> x y. ultimate x = ultimate y \<longrightarrow> fellowship x = fellowship y \<longrightarrow> kind x = kind y"
  shows "kind first = kind second"
  using assms by blast

lemma immediate_union_underlies_the_precedence_of_charity:
  fixes immediate mediated :: "'v \<Rightarrow> bool"
    and outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and charity faith hope :: "'v"
  assumes "immediate charity"
    "mediated faith"
    "mediated hope"
    "\<forall> v w. immediate v \<longrightarrow> mediated w \<longrightarrow> outranks v w"
  shows "outranks charity faith \<and> outranks charity hope"
  using assms by blast

lemma a_genuine_particular_good_can_fall_short_of_perfection:
  fixes attainsTrueParticularGood orderedToEnd completeVirtue :: "'v \<Rightarrow> bool"
    and civic :: "'v"
  assumes "attainsTrueParticularGood civic"
    "\<not> orderedToEnd civic"
    "\<forall> v. completeVirtue v \<longrightarrow> orderedToEnd v"
  shows "attainsTrueParticularGood civic \<and> \<not> completeVirtue civic"
  using assms by blast

lemma the_final_end_gives_form_to_acts_of_other_virtues:
  fixes directs :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and moralFormFrom :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and finalGood :: "'e"
  assumes "directs act finalGood"
    "\<forall> a e. directs a e \<longrightarrow> moralFormFrom a e"
  shows "\<exists> e. directs act e \<and> moralFormFrom act e"
  using assms by blast

end
