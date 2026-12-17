theory Sacred_Things_And_Reverence
  imports Perjury_And_Truth
begin

lemma dedication_to_divine_worship_grounds_the_reverence_due_a_sacred_thing:
  fixes assignedToWorship sacred owedReverence :: "'g \<Rightarrow> bool"
    and vessel :: "'g"
  assumes "assignedToWorship vessel"
    "\<forall> g. assignedToWorship g \<longrightarrow> sacred g"
    "\<forall> g. sacred g \<longrightarrow> owedReverence g"
  shows "owedReverence vessel"
  using assms by blast

lemma a_formal_ground_of_irreverence_can_distinguish_similar_material_acts:
  fixes materialDescription :: "'a \<Rightarrow> 'd"
    and violatesSacred :: "'a \<Rightarrow> bool"
    and sacredCase ordinaryCase :: "'a"
  assumes "materialDescription sacredCase = materialDescription ordinaryCase"
    "violatesSacred sacredCase"
    "\<not> violatesSacred ordinaryCase"
  shows "\<not> (\<forall> a c. materialDescription a = materialDescription c \<longrightarrow> (violatesSacred a \<longleftrightarrow> violatesSacred c))"
  using assms by blast

lemma the_comparison_of_sacrileges_tracks_the_dignity_of_the_sacred_objects:
  fixes objectViolated :: "'a \<Rightarrow> 'g"
    and greaterDignity :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and eucharisticCase vesselCase :: "'a"
  assumes "greaterDignity (objectViolated eucharisticCase) (objectViolated vesselCase)"
    "\<forall> a c. greaterDignity (objectViolated a) (objectViolated c) \<longrightarrow> graver a c"
  shows "graver eucharisticCase vesselCase"
  using assms by blast

lemma a_corresponding_sanction_can_lack_a_deterrent_effect:
  fixes correspondsToOffense valuedByOffender detersThroughLoss :: "'a \<Rightarrow> bool"
    and exclusion :: "'a"
  assumes "correspondsToOffense exclusion"
    "\<not> valuedByOffender exclusion"
    "\<forall> a. detersThroughLoss a \<longrightarrow> valuedByOffender a"
  shows "\<exists> a. correspondsToOffense a \<and> \<not> detersThroughLoss a"
  using assms by blast

end
