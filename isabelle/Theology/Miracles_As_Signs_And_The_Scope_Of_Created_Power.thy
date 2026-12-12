theory Miracles_As_Signs_And_The_Scope_Of_Created_Power
  imports Aquinas_SpiritualMinistry Public_Teaching_Parables_And_Apostolic_Writing
begin

lemma the_refusal_to_grant_a_demanded_sign_would_prohibit_all_other_signs_only_if_it_were_unrestricted:
  fixes jonah other :: "'s"
    and granted :: "'s \<Rightarrow> bool"
  assumes "other \<noteq> jonah"
    "\<forall> s. granted s \<longrightarrow> s = jonah"
  shows "\<not> granted other"
  using assms by blast

lemma refusing_the_requested_heavenly_sign_is_compatible_with_granting_a_different_sign:
  fixes requested other :: "'s"
    and granted :: "'s \<Rightarrow> bool"
  assumes "\<not> granted requested"
    "granted other"
  shows "(requested \<noteq> other \<and> (\<exists> s. granted s)) \<and> \<not> (\<forall> s. \<not> granted s)"
  using assms by auto

lemma the_weakness_assigned_to_the_first_advent_excludes_miracles_only_on_an_incompatibility_of_power_and_passibility:
  fixes first :: "'e"
    and passible powerfulSign :: "'e \<Rightarrow> bool"
  assumes "passible first"
    "\<forall> e. passible e \<longrightarrow> \<not> powerfulSign e"
  shows "\<not> powerfulSign first"
  using assms by blast

lemma bodily_suffering_and_a_work_of_power_can_manifest_distinct_respects_of_one_advent:
  fixes advent :: "'e"
    and suffers showsWeakness worksSign showsPower :: "'e \<Rightarrow> bool"
  assumes "suffers advent \<and> worksSign advent"
    "\<forall> e. suffers e \<longrightarrow> showsWeakness e"
    "\<forall> e. worksSign e \<longrightarrow> showsPower e"
  shows "(showsWeakness advent \<and> showsPower advent) \<and> \<not> (\<forall> e. showsWeakness e \<longrightarrow> \<not> showsPower e)"
  using assms by blast

lemma johns_reproof_would_rule_out_every_miracle_only_if_all_signs_diminished_the_merit_of_every_believer:
  fixes signal :: "'s"
    and diminishesMerit fitting :: "'s \<Rightarrow> bool"
  assumes "diminishesMerit signal"
    "\<forall> s. diminishesMerit s \<longrightarrow> \<not> fitting s"
  shows "\<not> fitting signal"
  using assms by blast

lemma a_sign_can_lead_a_reluctant_hearer_to_faith_even_if_prior_readiness_to_believe_would_have_been_better:
  fixes willing converted refusing :: "'s"
    and rank :: "'s \<Rightarrow> nat"
  assumes "rank converted < rank willing"
    "rank refusing < rank converted"
  shows "rank refusing < rank willing \<and> \<not> (rank converted \<le> rank refusing)"
  using assms by arith

lemma the_adversaries_report_many_signs_without_thereby_assenting_to_the_claim_the_signs_witness:
  fixes council :: "'p"
    and acknowledges assents :: "'p \<Rightarrow> bool"
  assumes "acknowledges council"
    "\<not> assents council"
  shows "(\<exists> p. acknowledges p \<and> \<not> assents p) \<and> \<not> (\<forall> p. acknowledges p \<longrightarrow> assents p)"
  using assms by blast

lemma a_work_beyond_the_created_order_cannot_be_produced_by_a_creatures_own_power_under_the_definition_of_miracle:
  fixes creatureAgent :: "'p"
    and wonder :: "'e"
    and own :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and created :: "'p \<Rightarrow> bool"
    and within strict :: "'e \<Rightarrow> bool"
  assumes "created creatureAgent"
    "\<forall> p e. created p \<longrightarrow> own p e \<longrightarrow> within e"
    "\<forall> e. strict e \<longrightarrow> \<not> within e"
    "strict wonder"
  shows "\<not> own creatureAgent wonder"
proof
  assume act: "own creatureAgent wonder"
  have impossible: "\<not> strict wonder" by (rule what_a_creature_does_by_its_own_power_is_within_created_nature[where angel=creatureAgent and wonder=wonder and performsByOwnPower=own and creature=created and withinCreatedOrder=within and strictMiracle=strict, OF assms(1) act assms(2,3)])
  with assms(4) show False by contradiction
qed

lemma reading_marks_could_not_as_an_absolute_incapacity_would_be_incompatible_with_omnipotence:
  fixes hometown :: "'l"
    and able :: "'l \<Rightarrow> bool"
    and unlimited :: "bool"
  assumes "\<not> able hometown"
    "unlimited \<longrightarrow> (\<forall> l. able l)"
  shows "\<not> unlimited"
  using assms by blast

lemma the_lack_of_a_fitting_occasion_does_not_show_the_lack_of_absolute_power:
  fixes hometown :: "'l"
    and absolute fitting :: "'l \<Rightarrow> bool"
  assumes "absolute hometown"
    "\<not> fitting hometown"
  shows "(absolute hometown \<and> \<not> fitting hometown) \<and> \<not> (\<forall> l. \<not> fitting l \<longrightarrow> \<not> absolute l)"
  using assms by blast

lemma prayer_in_a_miracle_excludes_personal_divine_power_only_if_prayer_always_signifies_dependence_on_external_help:
  fixes lazarus :: "'e"
    and prays needsAid byOwnPower :: "'e \<Rightarrow> bool"
  assumes "prays lazarus"
    "\<forall> e. prays e \<longrightarrow> needsAid e"
    "\<forall> e. byOwnPower e \<longrightarrow> \<not> needsAid e"
  shows "\<not> byOwnPower lazarus"
  using assms by blast

lemma jesuss_prayer_for_the_bystanders_can_show_his_mission_without_stating_that_the_father_first_supplied_a_missing_capacity:
  fixes lazarus :: "'e"
    and publicPrayer toManifestMission needsAid :: "'e \<Rightarrow> bool"
  assumes "publicPrayer lazarus \<and> toManifestMission lazarus"
    "\<not> needsAid lazarus"
  shows "((publicPrayer lazarus \<and> toManifestMission lazarus) \<and> \<not> needsAid lazarus) \<and> \<not> (\<forall> e. publicPrayer e \<longrightarrow> needsAid e)"
  using assms by blast

lemma the_rival_attribution_of_an_effect_would_exclude_a_divine_source_only_if_the_rival_power_explained_this_same_effect:
  fixes deliverance :: "'e"
    and explainedByCreature requiresDivine :: "'e \<Rightarrow> bool"
  assumes "explainedByCreature deliverance"
    "\<forall> e. requiresDivine e \<longrightarrow> \<not> explainedByCreature e"
  shows "\<not> requiresDivine deliverance"
  using assms by blast

lemma the_rival_attribution_fails_if_it_preserves_the_very_dominion_that_the_deliverance_removes:
  fixes deliverance :: "'e"
    and rivalAccount retainsDominion removesDominion :: "'e \<Rightarrow> bool"
  assumes "removesDominion deliverance"
    "\<forall> e. rivalAccount e \<longrightarrow> retainsDominion e"
    "\<forall> e. removesDominion e \<longrightarrow> \<not> retainsDominion e"
  shows "\<not> rivalAccount deliverance"
  using assms by blast

lemma johns_saying_about_the_father_at_work_in_the_son_identifies_divine_agency_in_the_works:
  fixes father :: "'p"
    and work :: "'e"
    and divine :: "'p \<Rightarrow> bool"
    and acts :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "acts father work"
    "divine father"
  shows "\<exists> p. divine p \<and> acts p work"
  using assms by blast

end
