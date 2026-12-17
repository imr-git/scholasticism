theory Equity_Restraint_And_The_Motives_For_Relieving_Harm_Disputed
  imports The_Measure_Of_Anger_The_Penalty_And_The_Virtuous_Act_Disputed
begin

lemma classifying_every_mitigated_penalty_exclusively_under_equity_would_exclude_a_contribution_from_temperance:
  fixes mitigates equitable allowsRestraint :: "'a \<Rightarrow> bool"
    and decision :: "'a"
  assumes "mitigates decision"
    "\<forall> a. mitigates a \<longrightarrow> equitable a"
    "\<forall> a. equitable a \<longrightarrow> \<not> allowsRestraint a"
  shows "\<not> allowsRestraint decision"
  using assms by blast

lemma an_identical_matter_requirement_excludes_clemency_from_the_parts_of_temperance:
  fixes tactile partOfTemperance :: "'v \<Rightarrow> bool"
    and clem :: "'v"
  assumes "\<not> tactile clem"
    "\<forall> v. partOfTemperance v \<longrightarrow> tactile v"
  shows "\<not> partOfTemperance clem"
  by (rule requiring_identical_matter_would_exclude_clemency[where tactileMatter=tactile and partOfTemperance=partOfTemperance and clemency=clem, OF assms])

lemma calling_cruel_delight_unsound_does_not_of_itself_establish_loss_of_the_use_of_reason:
  fixes lacksHumaneFeeling retainsReason :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "lacksHumaneFeeling agent"
    "retainsReason agent"
  shows "\<not> (\<forall> p. lacksHumaneFeeling p \<longrightarrow> \<not> retainsReason p)"
  using assms by blast

lemma senecas_restraint_of_authority_and_ciceros_classification_can_agree_across_different_subject_matters:
  fixes restrains tactile allied :: "'v \<Rightarrow> bool"
    and clem :: "'v"
  assumes "restrains clem"
    "\<not> tactile clem"
    "\<forall> v. restrains v \<longrightarrow> allied v"
  shows "\<exists> v. allied v \<and> \<not> tactile v"
  by (rule clemency_shares_a_mode_of_restraint_without_sharing_tactile_matter[where restrainingMode=restrains and tactileMatter=tactile and allied=allied and clemency=clem, OF assms])

lemma the_same_mitigation_can_follow_the_lawgivers_intention_and_express_the_judges_restraint:
  fixes equity servesDue isJustice governsLetter restrains :: "'a \<Rightarrow> bool"
    and mitigation :: "'a"
  assumes "equity mitigation"
    "\<forall> a. equity a \<longrightarrow> servesDue a"
    "\<forall> a. servesDue a \<longrightarrow> isJustice a"
    "\<forall> a. equity a \<longrightarrow> governsLetter a"
    "restrains mitigation"
  shows "(isJustice mitigation \<and> governsLetter mitigation) \<and> restrains mitigation"
proof
  show "isJustice mitigation \<and> governsLetter mitigation" by (rule equity_can_be_justice_and_govern_a_particular_application_of_the_letter[where equity=equity and servesDueRight=servesDue, OF assms(1-4)])
  show "restrains mitigation" by (rule assms(5))
qed

lemma the_form_of_restraint_can_be_shared_by_both_virtues_despite_a_distinction_of_subject_matter:
  fixes restrains allied :: "'v \<Rightarrow> bool"
    and clem meek :: "'v"
  assumes "restrains clem"
    "restrains meek"
    "\<forall> v. restrains v \<longrightarrow> allied v"
  shows "allied clem \<and> allied meek"
  by (rule virtues_concerning_penalty_and_anger_can_share_temperances_mode[where moderatesImpetus=restrains and alliedToTemperance=allied and clemency=clem and meekness=meek, OF assms])

lemma the_defect_opposed_to_humane_affection_and_the_defect_opposed_to_prudence_have_distinct_criteria:
  fixes delightsInSuffering humane usesReason cognitiveIncapacity :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "delightsInSuffering person"
    "\<forall> p. delightsInSuffering p \<longrightarrow> \<not> humane p"
    "usesReason person"
    "\<forall> p. cognitiveIncapacity p \<longrightarrow> \<not> usesReason p"
  shows "\<not> humane person \<and> \<not> cognitiveIncapacity person"
  using assms by blast

lemma preparation_to_receive_the_word_does_not_by_itself_secure_unqualified_primacy:
  fixes removesObstacle directlyUnites highest :: "'v \<Rightarrow> bool"
    and meek :: "'v"
  assumes "removesObstacle meek"
    "\<not> directlyUnites meek"
    "\<forall> v. highest v \<longrightarrow> directlyUnites v"
  shows "\<exists> v. removesObstacle v \<and> \<not> highest v"
  by (rule removing_an_obstacle_to_good_does_not_make_a_virtue_supreme_simply[where avertsHarm=removesObstacle and directlyUnitesToHighestGood=directlyUnites and highestSimply=highest and clemency=meek, OF assms])

lemma praise_from_god_and_neighbor_only_yields_supremacy_given_a_comparative_rule:
  fixes praisedByGod praisedByPeople supreme :: "'v \<Rightarrow> bool"
    and meek charity :: "'v"
  assumes "praisedByGod meek \<and> praisedByPeople meek"
    "supreme charity"
    "meek \<noteq> charity"
    "\<forall> v w. supreme v \<longrightarrow> supreme w \<longrightarrow> v = w"
  shows "praisedByGod meek \<and> praisedByPeople meek \<and> \<not> supreme meek"
  using assms by blast

lemma the_gloss_on_piety_gives_a_ranking_across_all_virtues_only_on_the_unrestricted_reading_used_in_the_earlier_mercy_objection:
  fixes virtue withinDiscipline fallsUnderPiety :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. virtue v \<longrightarrow> withinDiscipline v"
    "\<forall> v. withinDiscipline v \<longrightarrow> fallsUnderPiety v"
  shows "\<forall> v. virtue v \<longrightarrow> fallsUnderPiety v"
  by (rule the_gloss_on_first_timothy_yields_a_universal_ranking_under_an_unrestricted_scope_for_christian_discipline[where virtue=virtue and withinDiscipline=withinDiscipline and rankedUnderMercy=fallsUnderPiety, OF assms])

lemma attachment_to_a_principal_virtue_supplies_a_higher_term_in_the_contrarys_ordering:
  fixes annexed higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and clem temperance :: "'v"
  assumes "annexed clem temperance"
    "\<forall> v w. annexed v w \<longrightarrow> higher w v"
  shows "\<not> (\<forall> w. \<not> higher w clem)"
  using assms by blast

lemma resisting_scripture_because_of_anger_can_be_removed_as_an_obstacle_even_when_understanding_remains_incomplete:
  fixes grasps refusesFromAnger preparedToHear :: "'p \<Rightarrow> bool"
    and reader :: "'p"
  assumes "\<not> grasps reader"
    "\<not> refusesFromAnger reader"
    "\<forall> p. \<not> refusesFromAnger p \<longrightarrow> preparedToHear p"
  shows "\<exists> p. preparedToHear p \<and> \<not> grasps p"
  using assms by blast

lemma charity_and_clemency_can_share_the_effect_of_sparing_a_neighbor_distress_while_differing_in_immediate_object:
  fixes immediate :: "'v \<Rightarrow> 'o"
    and contributes :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and charity clem :: "'v"
    and relief :: "'e"
  assumes "immediate charity \<noteq> immediate clem"
    "contributes charity relief \<and> contributes clem relief"
  shows "\<exists> e. contributes charity e \<and> contributes clem e \<and> charity \<noteq> clem"
  by (rule meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes[where proximateObject=immediate and contributesTo=contributes and meekness=charity and clemency=clem and outcome=relief, OF assms])

lemma friendship_makes_the_neighbors_distress_a_motive_for_mercy_in_a_way_distinct_from_restraint_of_anger:
  fixes united :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and suffers sorrows :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and self friend :: "'p"
    and affliction :: "'e"
  assumes "united self friend"
    "suffers friend affliction"
    "\<forall> p q e. united p q \<longrightarrow> suffers q e \<longrightarrow> sorrows p e"
  shows "sorrows self affliction"
  by (rule union_in_love_can_make_anothers_distress_ones_own[where united=united and suffers=suffers and sorrows=sorrows and self=self and friend=friend and loss=affliction, OF assms])

end
