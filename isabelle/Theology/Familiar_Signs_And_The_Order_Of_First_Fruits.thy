theory Familiar_Signs_And_The_Order_Of_First_Fruits
  imports The_Representativeness_Of_Witnesses_And_The_Infancy_Accounts
begin

lemma a_spiritual_messenger_would_be_unfit_to_announce_a_bodily_birth_only_if_an_announcement_must_match_the_mode_of_the_event:
  fixes angel :: "'m"
    and birth :: "'e"
    and spiritual :: "'m \<Rightarrow> bool"
    and bodily :: "'e \<Rightarrow> bool"
    and announces :: "'m \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "spiritual angel"
    "bodily birth"
    "\<forall> m e. spiritual m \<longrightarrow> bodily e \<longrightarrow> \<not> announces m e"
  shows "\<not> announces angel birth"
  using assms by blast

lemma the_visible_body_and_the_hidden_divine_dignity_supply_distinct_contents_for_one_announcement:
  fixes flesh divinity :: "'c"
    and evident needsAnnouncement :: "'c \<Rightarrow> bool"
  assumes "evident flesh"
    "\<not> evident divinity"
    "\<forall> c. \<not> evident c \<longrightarrow> needsAnnouncement c"
  shows "(evident flesh \<and> needsAnnouncement divinity) \<and> flesh \<noteq> divinity"
  using assms by auto

lemma greater_affinity_to_angels_would_exclude_their_appearance_to_shepherds_only_if_such_appearances_were_monotone_in_affinity:
  fixes shepherd justOne :: "'p"
    and visibleAngel :: "'p \<Rightarrow> bool"
    and closer :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "closer justOne shepherd"
    "\<not> visibleAngel justOne"
    "\<forall> a b. closer a b \<longrightarrow> visibleAngel b \<longrightarrow> visibleAngel a"
  shows "\<not> visibleAngel shepherd"
  using assms by blast

lemma a_sufficient_interior_disclosure_removes_the_necessity_of_a_visible_angel_without_questioning_its_suitability_for_someone_else:
  fixes justOne shepherd :: "'p"
    and sufficientInterior needsExternal receivesExternal :: "'p \<Rightarrow> bool"
  assumes "sufficientInterior justOne"
    "\<forall> p. sufficientInterior p \<longrightarrow> \<not> needsExternal p"
    "receivesExternal shepherd"
  shows "\<not> needsExternal justOne \<and> receivesExternal shepherd"
  using assms by blast

lemma a_sign_that_really_strengthened_fatalism_would_be_inappropriate_under_the_claim_that_occasions_of_error_are_to_be_removed:
  fixes star :: "'s"
    and supportsFatalism avoid fitting :: "'s \<Rightarrow> bool"
  assumes "supportsFatalism star"
    "\<forall> s. supportsFatalism s \<longrightarrow> avoid s"
    "\<forall> s. avoid s \<longrightarrow> \<not> fitting s"
  shows "\<not> fitting star"
  using assms by blast

lemma a_star_whose_course_responds_to_an_already_occurred_birth_is_not_evidence_that_an_unchanged_course_fixed_that_birth:
  fixes star :: "'s"
    and respondsToBirth ordinaryCourse evidencesOrdinaryDetermination :: "'s \<Rightarrow> bool"
  assumes "respondsToBirth star"
    "\<forall> s. respondsToBirth s \<longrightarrow> \<not> ordinaryCourse s"
    "\<forall> s. evidencesOrdinaryDetermination s \<longrightarrow> ordinaryCourse s"
  shows "(respondsToBirth star \<and> \<not> ordinaryCourse star) \<and> \<not> evidencesOrdinaryDetermination star"
  using assms by blast

lemma requiring_a_sign_to_be_determinate_excludes_a_star_if_the_star_is_assumed_to_lack_a_determinate_meaning:
  fixes star :: "'s"
    and definite fitting :: "'s \<Rightarrow> bool"
  assumes "\<forall> s. fitting s \<longrightarrow> definite s"
    "\<not> definite star"
  shows "\<not> fitting star"
  using assms by blast

lemma an_extraordinary_appearance_and_balaams_interpretive_tradition_can_jointly_identify_the_sign_of_a_king:
  fixes star :: "'s"
    and unusual fitsTradition identifiedAsRoyal :: "'s \<Rightarrow> bool"
  assumes "unusual star"
    "fitsTradition star"
    "\<forall> s. unusual s \<longrightarrow> fitsTradition s \<longrightarrow> identifiedAsRoyal s"
  shows "identifiedAsRoyal star \<and> (\<exists> s. unusual s \<and> fitsTradition s)"
  using assms by blast

lemma applying_deuteronomys_attribution_of_perfection_to_a_divine_work_supplies_a_warrant_for_its_fitting_sign:
  fixes disclosure :: "'e"
    and divineWork perfect fittingSigns :: "'e \<Rightarrow> bool"
  assumes "divineWork disclosure"
    "\<forall> e. divineWork e \<longrightarrow> perfect e"
    "\<forall> e. perfect e \<longrightarrow> fittingSigns e"
  shows "fittingSigns disclosure"
  using assms by blast

lemma relative_familiarity_can_explain_the_suitability_of_two_different_visible_signs_without_making_one_sign_familiar_to_every_recipient:
  fixes magus shepherd :: "'p"
    and star angel :: "'s"
    and familiar fitting :: "'p \<Rightarrow> 's \<Rightarrow> bool"
  assumes "familiar magus star"
    "familiar shepherd angel"
    "\<forall> p s. familiar p s \<longrightarrow> fitting p s"
    "\<not> familiar shepherd star"
  shows "(fitting magus star \<and> fitting shepherd angel) \<and> \<not> (\<forall> p. familiar p star)"
proof -
  have signs: "fitting magus star \<and> fitting shepherd angel" by (rule the_choice_of_sign_is_relative_to_the_recipient[where magus=magus and shepherd=shepherd and star=star and angel=angel and familiar=familiar and fittingFor=fitting, OF assms(1-3)])
  from signs assms(4) show ?thesis by blast
qed

lemma simeons_desire_would_entail_priority_in_disclosure_only_if_the_temporal_order_always_followed_greater_desire:
  fixes simeon shepherd :: "'p"
    and greaterDesire earlier :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "greaterDesire simeon shepherd"
    "\<forall> p q. greaterDesire p q \<longrightarrow> earlier p q"
  shows "earlier simeon shepherd"
  using assms by blast

lemma simeons_expectation_and_his_later_recognition_block_an_unrestricted_rule_from_desire_to_priority:
  fixes simeon shepherd :: "'p"
    and moreEager :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and day :: "'p \<Rightarrow> nat"
  assumes "moreEager simeon shepherd"
    "day shepherd < day simeon"
  shows "\<not> (\<forall> p q. moreEager p q \<longrightarrow> day p < day q)"
  using assms by (metis less_asym)

lemma the_priority_of_gentile_fullness_would_order_the_first_witnesses_that_way_only_if_fullness_and_first_fruits_always_had_the_same_order:
  fixes israel nations :: "'g"
    and fullnessBefore firstBefore :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "fullnessBefore nations israel"
    "\<forall> p q. fullnessBefore p q \<longrightarrow> firstBefore p q"
  shows "firstBefore nations israel"
  using assms by blast

lemma two_groups_can_have_oppositely_ordered_beginnings_and_completions:
  fixes israel nations :: "'g"
    and first full :: "'g \<Rightarrow> nat"
  assumes "first israel < first nations"
    "full nations < full israel"
  shows "(first israel < first nations \<and> full nations < full israel) \<and> \<not> (\<forall> p q. full p < full q \<longrightarrow> first p < first q)"
  using assms by (metis less_asym)

lemma an_upper_age_bound_does_not_fix_the_elapsed_interval_without_an_assumption_of_equality_at_the_bound:
  fixes younger upper :: "nat"
  assumes "younger < upper"
  shows "younger \<le> upper \<and> younger \<noteq> upper"
  using assms by arith

lemma an_appearance_of_the_star_before_birth_gives_a_longer_interval_to_the_visit_than_the_interval_from_birth_to_the_visit:
  fixes appearance birth visit :: "nat"
  assumes "appearance < birth"
    "birth \<le> visit"
  shows "visit - birth < visit - appearance"
  using assms by arith

lemma daniels_ascription_of_changing_times_to_god_and_the_wisdom_premise_ground_a_fitting_order_of_disclosure:
  fixes disclosure :: "'e"
    and hasDivineTiming ordered apt :: "'e \<Rightarrow> bool"
  assumes "hasDivineTiming disclosure"
    "\<forall> e. hasDivineTiming e \<longrightarrow> ordered e"
    "\<forall> e. ordered e \<longrightarrow> apt e"
  shows "apt disclosure"
  using assms by blast

end
