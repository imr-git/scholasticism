theory Reputation_True_Excellence_And_The_Motive_Of_A_Boast_Disputed
  imports The_Object_Of_Pretense_And_Its_Further_Ends_Disputed Boasting_And_Excess
begin

lemma the_display_in_esther_challenges_a_definition_that_treats_every_show_of_excellence_as_a_false_claim:
  fixes isCalledBoasting falseReport :: "'a \<Rightarrow> bool"
    and display :: "'a"
  assumes "isCalledBoasting display"
    "\<not> falseReport display"
  shows "\<not> (\<forall> a. isCalledBoasting a \<longrightarrow> falseReport a)"
  using assms by blast

lemma the_argument_from_gregory_treats_the_vice_from_which_boasting_arises_as_its_sole_formal_opposition:
  fixes opposedTo causeOpposedTo :: "'a \<Rightarrow> 'v"
    and act :: "'a"
    and humility truth :: "'v"
  assumes "causeOpposedTo act = humility"
    "opposedTo act = causeOpposedTo act"
    "humility \<noteq> truth"
  shows "opposedTo act \<noteq> truth"
  using assms by metis

lemma wealth_as_an_occasion_is_insufficient_to_classify_the_boast_under_avarice_without_a_transfer_rule:
  fixes occasionedByWealth belongsToAvarice :: "'a \<Rightarrow> bool"
    and boast :: "'a"
  assumes "occasionedByWealth boast"
    "\<forall> a. occasionedByWealth a \<longrightarrow> belongsToAvarice a"
  shows "belongsToAvarice boast"
  using assms by blast

lemma aristotles_opposition_to_truth_uses_excess_in_the_assertion_about_oneself:
  fixes exceedsReality opposesTruth :: "'a \<Rightarrow> bool"
    and boast :: "'a"
  assumes "exceedsReality boast"
    "\<forall> a. exceedsReality a \<longrightarrow> opposesTruth a"
  shows "opposesTruth boast"
  using assms by blast

lemma exceeding_reputation_does_not_entail_exceeding_the_excellence_actually_possessed:
  "\<not>(\<forall>reputation claim actual::nat. reputation < claim \<longrightarrow> claim = actual \<longrightarrow> actual < claim)"
  using a_claim_above_reputation_can_still_be_accurate by blast

lemma a_habitual_boast_can_occur_without_pride_while_its_assertion_still_exceeds_the_truth:
  fixes exceedsReality prideMoves :: "'a \<Rightarrow> bool"
    and habitual :: "'a"
  assumes "exceedsReality habitual"
    "\<not> prideMoves habitual"
  shows "\<not> (\<forall> a. exceedsReality a \<longrightarrow> prideMoves a)"
  using assms by blast

lemma wealth_already_held_and_wealth_sought_play_different_causal_roles_in_boasting:
  fixes richesOccasion seeksGain :: "'a \<Rightarrow> bool"
    and proud gainSeeking :: "'a"
  assumes "richesOccasion proud"
    "\<not> seeksGain proud"
    "seeksGain gainSeeking"
  shows "(\<exists> a. richesOccasion a \<and> \<not> seeksGain a) \<and> (\<exists> a. seeksGain a)"
  using assms by blast

lemma the_guilt_of_intentionally_sowing_discord_transfers_to_all_boasts_only_if_they_share_that_intention:
  fixes boasts intendsDiscord grave :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. boasts a \<longrightarrow> intendsDiscord a"
    "\<forall> a. intendsDiscord a \<longrightarrow> grave a"
  shows "\<forall> a. boasts a \<longrightarrow> grave a"
  using assms by blast

lemma the_prohibition_in_the_gloss_yields_a_universal_gravity_only_under_an_unrestricted_reading:
  fixes boast fallsUnderProhibition grave :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. boast a \<longrightarrow> fallsUnderProhibition a"
    "\<forall> a. fallsUnderProhibition a \<longrightarrow> grave a"
  shows "\<forall> a. boast a \<longrightarrow> grave a"
  using assms by blast

lemma eliminating_jocose_and_helpful_lies_yields_injurious_boasting_only_given_both_exclusions:
  fixes injurious jocose helpful :: "'a \<Rightarrow> bool"
    and boast :: "'a"
  assumes "injurious boast \<or> jocose boast \<or> helpful boast"
    "\<not> jocose boast"
    "\<not> helpful boast"
  shows "injurious boast"
  using assms by blast

lemma gregorys_venial_pleasure_in_praise_provides_a_countercase_if_the_boast_has_no_further_ground_of_gravity:
  fixes boast mortal graveMotive otherGraveGround :: "'a \<Rightarrow> bool"
    and caseAct :: "'a"
  assumes "boast caseAct"
    "\<not> graveMotive caseAct"
    "\<not> otherGraveGround caseAct"
    "\<forall> a. mortal a \<longrightarrow> graveMotive a \<or> otherGraveGround a"
  shows "\<not> (\<forall> a. boast a \<longrightarrow> mortal a)"
  using assms by blast

lemma quarrels_may_follow_a_boast_accidentally_although_they_are_not_the_end_intended:
  fixes causesQuarrels intendsQuarrels :: "'a \<Rightarrow> bool"
    and boast :: "'a"
  assumes "causesQuarrels boast"
    "\<not> intendsQuarrels boast"
  shows "\<not> (\<forall> a. causesQuarrels a \<longrightarrow> intendsQuarrels a)"
  using assms by blast

lemma the_gloss_applies_to_boasting_proceeding_from_pride_already_judged_grave:
  fixes fromGravePride underGloss graveByCause :: "'a \<Rightarrow> bool"
    and boast :: "'a"
  assumes "fromGravePride boast"
    "\<forall> a. fromGravePride a \<longrightarrow> underGloss a"
    "\<forall> a. underGloss a \<longrightarrow> graveByCause a"
  shows "graveByCause boast"
  using assms by blast

lemma boasting_for_pleasure_or_advantage_requires_a_further_ground_to_be_classed_as_injurious:
  fixes seeksAdvantage harmsNeighbor disparagesGod injurious :: "'a \<Rightarrow> bool"
    and boast :: "'a"
  assumes "seeksAdvantage boast"
    "\<not> harmsNeighbor boast"
    "\<not> disparagesGod boast"
    "\<forall> a. injurious a \<longrightarrow> harmsNeighbor a \<or> disparagesGod a"
  shows "seeksAdvantage boast \<and> \<not> injurious boast"
  using assms by blast

end
