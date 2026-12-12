theory Charity_And_Growth
  imports Charity_As_Friendship
begin

lemma the_range_of_charity_places_it_in_intellectual_appetite:
  fixes reaches :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and sensible :: "'g \<Rightarrow> bool"
    and sensory :: "'p"
    and divine :: "'g"
  assumes "\<forall> g. reaches sensory g \<longrightarrow> sensible g"
    "\<not> sensible divine"
  shows "\<not> reaches sensory divine"
  using assms by blast

lemma a_supernatural_effect_exceeds_unaided_natural_causation:
  fixes withinNaturalMeasure producedByNature divineParticipation :: "'e \<Rightarrow> bool"
    and charity :: "'e"
  assumes "divineParticipation charity"
    "\<forall> e. divineParticipation e \<longrightarrow> \<not> withinNaturalMeasure e"
    "\<forall> e. producedByNature e \<longrightarrow> withinNaturalMeasure e"
  shows "\<not> producedByNature charity"
  using assms by blast

lemma the_measure_of_a_gift_need_not_be_fixed_by_natural_capacity:
  fixes capacity :: "'a \<Rightarrow> 'n"
    and gift :: "'a \<Rightarrow> 'd"
    and first second :: "'a"
  assumes "capacity first = capacity second"
    "gift first \<noteq> gift second"
  shows "\<not> (\<forall> x y. capacity x = capacity y \<longrightarrow> gift x = gift y)"
  using assms by blast

lemma growth_on_the_way_requires_an_increase_in_the_union_charity_gives:
  fixes nearer strongerLove :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and current :: "'s"
  assumes "\<exists> s. nearer s current"
    "\<forall> s t. nearer s t \<longrightarrow> strongerLove s t"
  shows "\<exists> s. strongerLove s current"
  using assms by blast

lemma one_form_can_be_more_intensely_possessed_without_a_second_form:
  fixes formOf :: "'s \<Rightarrow> 'f"
    and addsDistinctForm :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and earlier later :: "'s"
  assumes "formOf earlier = formOf later"
    "\<forall> x y. addsDistinctForm x y \<longrightarrow> formOf x \<noteq> formOf y"
  shows "\<not> addsDistinctForm earlier later"
  using assms by blast

lemma disposition_to_growth_can_precede_an_actual_increase:
  fixes prepares increasesNow :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "prepares act"
    "\<not> increasesNow act"
  shows "\<not> (\<forall> a. prepares a \<longrightarrow> increasesNow a)"
  using assms by blast

lemma the_ability_to_grow_from_every_attained_degree_excludes_a_last_degree:
  fixes attained :: "'d \<Rightarrow> bool"
    and greater :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "\<And>d. attained d \<Longrightarrow> \<exists>e. attained e \<and> greater e d"
  shows "\<not> (\<exists>d. attained d \<and> (\<forall>e. attained e \<longrightarrow> \<not> greater e d))"
  using assms by blast

lemma finite_love_cannot_exhaust_an_infinitely_lovable_object:
  fixes finite infiniteMeasure exhaustsLovability :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "finite act"
    "\<forall> a. finite a \<longrightarrow> \<not> infiniteMeasure a"
    "\<forall> a. exhaustsLovability a \<longrightarrow> infiniteMeasure a"
  shows "\<not> exhaustsLovability act"
  using assms by blast

lemma distinct_principal_concerns_mark_stages_of_charity:
  fixes chiefCare :: "'s \<Rightarrow> 'c"
    and beginner mature :: "'s"
    and avoidingFall cleaving :: "'c"
  assumes "chiefCare beginner = avoidingFall"
    "chiefCare mature = cleaving"
    "avoidingFall \<noteq> cleaving"
  shows "beginner \<noteq> mature"
  using assms by metis

lemma being_disposed_to_lose_a_habit_does_not_establish_a_present_decrease:
  fixes disposesToLoss withdrawsFromEnd :: "'a \<Rightarrow> bool"
    and venial :: "'a"
  assumes "disposesToLoss venial"
    "\<not> withdrawsFromEnd venial"
  shows "\<not> (\<forall> a. disposesToLoss a \<longrightarrow> withdrawsFromEnd a)"
  using assms by blast

lemma vision_of_goodness_excludes_the_misjudgment_presupposed_by_defection:
  fixes seesGoodness contrarySeemsGood defects :: "'a \<Rightarrow> bool"
    and blessed :: "'a"
  assumes "seesGoodness blessed"
    "\<forall> x. seesGoodness x \<longrightarrow> \<not> contrarySeemsGood x"
    "\<forall> x. defects x \<longrightarrow> contrarySeemsGood x"
  shows "\<not> defects blessed"
  using assms by blast

lemma preferring_a_contrary_end_is_incompatible_with_supreme_friendship:
  fixes prefers :: "'a \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool"
    and inCharity :: "'a \<Rightarrow> bool"
    and agent :: "'a"
    and contrary god :: "'g"
  assumes "prefers agent contrary god"
    "\<forall> a g. inCharity a \<longrightarrow> \<not> prefers a g god"
  shows "\<not> inCharity agent"
  using assms by blast

end
