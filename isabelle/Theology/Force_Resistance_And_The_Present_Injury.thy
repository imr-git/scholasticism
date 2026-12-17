theory Force_Resistance_And_The_Present_Injury
  imports Moral_Sorrow_Causes The_Wound_Of_The_Heart
begin

lemma a_standing_power_can_persist_without_yet_making_its_object_present:
  fixes canHarm acts contact :: "'t \<Rightarrow> bool"
  assumes "canHarm earlier \<and> canHarm later" "\<not> acts earlier" "acts later"
    "\<And>t. contact t \<Longrightarrow> acts t" "\<And>t. acts t \<Longrightarrow> contact t"
  shows "(\<not> contact earlier \<and> contact later) \<and> \<not> (\<forall>t. canHarm t \<longrightarrow> contact t)"
  using assms by blast

lemma an_agent_can_cause_grief_by_presenting_an_evil_that_deprives_the_sufferer_of_a_good:
  fixes imposes present resists grieves fitting :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and deprives :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes act: "imposes p injury" and opposed: "resists p injury"
    and external: "\<And>x e. imposes x e \<Longrightarrow> present x e"
    and felt: "\<And>x e. present x e \<Longrightarrow> resists x e \<Longrightarrow> grieves x e"
    and privation: "\<forall>x e. grieves x e \<longrightarrow> (\<exists>g. fitting x g \<and> deprives e g)"
  shows "present p injury \<and> (\<exists>g. grieves p injury \<and> fitting p g \<and> deprives injury g)"
proof -
  have contact: "present p injury" using act external by blast
  have pain: "grieves p injury" using contact felt opposed by blast
  from present_evil_as_object_lost_good_as_its_basis[where grievesAt=grieves and suitable=fitting and deprives=deprives and p=p and evil=injury, OF pain privation] contact show ?thesis by blast
qed

lemma inflicted_harm_requires_some_respect_in_which_the_agent_can_prevail:
  fixes stronger :: "'r \<Rightarrow> bool" and harms greaterOverall :: bool
  assumes "harms" "\<not> greaterOverall" "(\<forall>r. \<not> stronger r) \<Longrightarrow> \<not> harms"
  shows "(\<exists>r. stronger r) \<and> \<not> (harms \<longrightarrow> greaterOverall)"
  using assms by blast

lemma opposite_rankings_are_possible_for_overall_and_local_power:
  shows "\<exists>agent patient :: nat \<times> nat.
    fst agent < fst patient \<and> snd patient < snd agent \<and> \<not> (snd agent < snd patient)"
  by (rule exI[where x="(1,3)"], rule exI[where x="(2,1)"], simp)

lemma ending_resistance_of_the_will_can_leave_bodily_pain_in_the_same_event:
  fixes forced opposes consents oppressionGrief :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and bodily safeguards inwardJoy inwardGrief :: "'e \<Rightarrow> bool" and external total :: "'e \<Rightarrow> nat"
  assumes condition: "\<forall>x e. oppressionGrief x e \<longrightarrow> forced x e \<and> opposes x e"
    and wills: "consents p accepted" and accord: "\<forall>x e. consents x e \<longrightarrow> \<not> opposes x e"
    and endures: "bodily accepted \<and> safeguards accepted" and welcomes: "\<And>e. safeguards e \<Longrightarrow> inwardJoy e"
    and other: "bodily resisted \<and> inwardGrief resisted"
    and compound: "\<And>e. bodily e \<Longrightarrow> inwardGrief e \<Longrightarrow> external e < total e"
  shows "(\<not> oppressionGrief p accepted \<and> bodily accepted \<and> inwardJoy accepted) \<and> external resisted < total resisted"
proof -
  have h: "\<not> oppressionGrief p accepted"
    by (rule superior_power_causes_grief_under_resistance[where forced=forced and resists=opposes and consents=consents and oppressionGrief=oppressionGrief and p=p and e=accepted, OF condition wills accord])
  from accepting_one_pain_to_avoid_another_allows_interior_joy_or_a_compounded_grief[where accepted=accepted and resisted=resisted and bodily=bodily and safeguards=safeguards and inwardJoy=inwardJoy and inwardGrief=inwardGrief and external=external and total=total, OF endures welcomes other compound] h show ?thesis by blast
qed

lemma the_direction_of_motion_alone_cannot_show_violence_after_a_change_of_nature:
  fixes upward downwardInclination naturalUp violent :: "'t \<Rightarrow> bool"
  assumes "upward earlier \<and> downwardInclination earlier" "upward later \<and> naturalUp later"
    "\<And>t. upward t \<Longrightarrow> downwardInclination t \<Longrightarrow> violent t"
    "\<And>t. naturalUp t \<Longrightarrow> \<not> downwardInclination t" "\<And>t. violent t \<Longrightarrow> downwardInclination t"
  shows "(violent earlier \<and> \<not> violent later) \<and> \<not> (\<forall>t. upward t \<longrightarrow> violent t)"
  using assms by blast

lemma an_injury_one_cannot_repel_may_still_encounter_resistance_of_appetite:
  fixes cannotRepel present contrary consents grieves :: "'e \<Rightarrow> bool"
  assumes "cannotRepel injury \<and> present injury" "contrary injury"
    "\<And>e. consents e \<Longrightarrow> \<not> contrary e" "\<And>e. present e \<Longrightarrow> contrary e \<Longrightarrow> grieves e"
  shows "(grieves injury \<and> \<not> consents injury) \<and> \<not> (\<forall>e. cannotRepel e \<longrightarrow> consents e)"
  using assms by blast

end
