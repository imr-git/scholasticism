theory Temperance_And_Measure
  imports Precepts_Of_Fortitude
begin

lemma temperance_serves_the_human_good_through_rational_moderation:
  fixes rationallyModerated accordsWithReason humanGood :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "rationallyModerated response"
    "\<forall> a. rationallyModerated a \<longrightarrow> accordsWithReason a"
    "\<forall> a. accordsWithReason a \<longrightarrow> humanGood a"
  shows "humanGood response"
  using assms by blast

lemma moderation_in_general_outreaches_temperance_in_its_strict_matter:
  fixes measured strictTemperance concernsStrongestAttractions :: "'a \<Rightarrow> bool"
    and judgmentAct :: "'a"
  assumes "measured judgmentAct"
    "\<not> concernsStrongestAttractions judgmentAct"
    "\<forall> a. strictTemperance a \<longrightarrow> concernsStrongestAttractions a"
  shows "\<exists> a. measured a \<and> \<not> strictTemperance a"
  using assms by blast

lemma sorrow_at_absent_pleasure_can_enter_temperance_as_a_secondary_object:
  fixes absenceOfDesiredPleasure givesRelatedSorrow indirectlyConcernsTemperance :: "'a \<Rightarrow> bool"
    and deprivation :: "'a"
  assumes "absenceOfDesiredPleasure deprivation"
    "\<forall> a. absenceOfDesiredPleasure a \<longrightarrow> givesRelatedSorrow a"
    "\<forall> a. givesRelatedSorrow a \<longrightarrow> indirectlyConcernsTemperance a"
  shows "indirectlyConcernsTemperance deprivation"
  using assms by blast

lemma pleasures_attending_preservation_identify_temperances_principal_sensory_matter:
  fixes preservesIndividualOrSpecies chiefEmbodiedPleasure involvesTouch :: "'a \<Rightarrow> bool"
    and useOfFood :: "'a"
  assumes "preservesIndividualOrSpecies useOfFood"
    "\<forall> a. preservesIndividualOrSpecies a \<longrightarrow> chiefEmbodiedPleasure a"
    "\<forall> a. chiefEmbodiedPleasure a \<longrightarrow> involvesTouch a"
  shows "involvesTouch useOfFood"
  using assms by blast

lemma another_senses_contribution_to_nourishment_connects_it_indirectly_with_temperance:
  fixes assistsUseOfFood indirectlyRelated principalUse :: "'a \<Rightarrow> bool"
    and aroma :: "'a"
  assumes "assistsUseOfFood aroma"
    "\<forall> a. assistsUseOfFood a \<longrightarrow> indirectlyRelated a"
    "\<not> principalUse aroma"
  shows "\<exists> a. indirectlyRelated a \<and> \<not> principalUse a"
  using assms by blast

lemma what_is_for_a_need_is_measured_by_the_end_it_serves:
  fixes exceedsDueNeed proportionateToEnd temperate :: "'a \<Rightarrow> bool"
    and useOfGood :: "'a"
  assumes "exceedsDueNeed useOfGood"
    "\<forall> a. exceedsDueNeed a \<longrightarrow> \<not> proportionateToEnd a"
    "\<forall> a. temperate a \<longrightarrow> proportionateToEnd a"
  shows "\<not> temperate useOfGood"
  using assms by blast

lemma temperance_is_cardinal_by_moderation_in_a_preeminently_difficult_matter:
  fixes moderatesStrongNaturalPleasures characteristicModeration cardinal :: "'v \<Rightarrow> bool"
    and temperance :: "'v"
  assumes "moderatesStrongNaturalPleasures temperance"
    "\<forall> v. moderatesStrongNaturalPleasures v \<longrightarrow> characteristicModeration v"
    "\<forall> v. characteristicModeration v \<longrightarrow> cardinal v"
  shows "cardinal temperance"
  using assms by blast

lemma the_more_immediate_relation_to_common_good_supplies_a_priority_of_justice:
  fixes moreImmediatelyCommon higherOnThisGround :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice temperance :: "'v"
  assumes "moreImmediatelyCommon justice temperance"
    "\<forall> v w. moreImmediatelyCommon v w \<longrightarrow> higherOnThisGround v w"
  shows "higherOnThisGround justice temperance"
  using assms by blast

end
