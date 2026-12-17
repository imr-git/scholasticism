theory Justice_And_Bodily_Goods
  imports Justice_And_Life
begin

lemma the_usual_good_of_a_part_is_measured_in_relation_to_bodily_integrity:
  fixes healthy supportsWhole mayInjurePurposelessly :: "'b \<Rightarrow> bool"
    and memberPart :: "'b"
  assumes "healthy memberPart"
    "\<forall> b. healthy b \<longrightarrow> supportsWhole b"
    "\<forall> b. supportsWhole b \<longrightarrow> \<not> mayInjurePurposelessly b"
  shows "\<not> mayInjurePurposelessly memberPart"
  using assms by blast

lemma pain_and_impairment_of_integrity_are_distinct_kinds_of_injury:
  fixes painful impairsIntegrity :: "'a \<Rightarrow> bool"
    and event :: "'a"
  assumes "painful event"
    "\<not> impairsIntegrity event"
  shows "\<not> (\<forall> a. painful a \<longrightarrow> impairsIntegrity a)"
  using assms by blast

lemma loss_of_freedom_of_movement_is_a_distinct_bodily_deprivation:
  fixes physicalIntegrity freeMovement :: "'p \<Rightarrow> bool"
    and detained :: "'p"
  assumes "physicalIntegrity detained"
    "\<not> freeMovement detained"
  shows "\<not> (\<forall> p. physicalIntegrity p \<longrightarrow> freeMovement p)"
  using assms by blast

lemma an_injury_can_reach_a_second_person_through_a_relationship:
  fixes injuredBy :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person relative :: "'p"
    and event :: "'a"
  assumes "injuredBy person event"
    "injuredBy relative event"
    "person \<noteq> relative"
  shows "\<exists> p q. injuredBy p event \<and> injuredBy q event \<and> p \<noteq> q"
  using assms by blast

end
