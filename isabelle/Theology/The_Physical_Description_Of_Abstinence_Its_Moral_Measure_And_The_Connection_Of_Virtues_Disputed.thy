theory The_Physical_Description_Of_Abstinence_Its_Moral_Measure_And_The_Connection_Of_Virtues_Disputed
  imports The_Useful_The_Pleasant_And_The_Honorable_As_Different_Respects_Of_One_Good_Disputed
begin

lemma pauls_exclusion_of_food_as_the_measure_of_the_kingdom_excludes_a_purely_material_criterion_of_virtue:
  fixes reducesFood suitsNeed virtuousAbstinence :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "reducesFood choice"
    "\<not> suitsNeed choice"
    "\<forall> a. virtuousAbstinence a \<longrightarrow> suitsNeed a"
  shows "\<not> (\<forall> a. reducesFood a \<longrightarrow> virtuousAbstinence a)"
  by (rule reducing_food_is_insufficient_for_abstinence_as_a_virtue[where omission=choice and reducesFood=reducesFood and fittingToNeed=suitsNeed and virtuousAbstinence=virtuousAbstinence]) (use assms in auto)+

lemma augustines_comparison_of_food_and_medicine_excludes_a_moral_assessment_only_if_technical_and_moral_assessments_are_exclusive:
  fixes admitsTechnicalEvaluation admitsMoralEvaluation :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "admitsTechnicalEvaluation act"
    "\<forall> a. admitsTechnicalEvaluation a \<longrightarrow> \<not> admitsMoralEvaluation a"
  shows "\<not> admitsMoralEvaluation act"
  using assms by blast

lemma the_etymology_of_taking_away_excludes_the_mean_only_if_every_decrease_is_a_defect_of_reason: "\<exists>(before::nat) after due. after < before \<and> after = due \<and> \<not> after < due"
  by (rule exI[where x=4], rule exI[where x=3], rule exI[where x=3]) simp

lemma gregorys_observation_of_pride_or_impatience_among_abstainers_challenges_only_an_identification_by_external_practice_alone:
  fixes followsPractice perfectlyAbstinent patient :: "'p \<Rightarrow> bool"
    and impatient :: "'p"
  assumes "followsPractice impatient"
    "\<not> patient impatient"
    "\<forall> p. perfectlyAbstinent p \<longrightarrow> patient p"
  shows "\<not> (\<forall> p. followsPractice p \<longrightarrow> perfectlyAbstinent p)"
  using assms by blast

lemma second_peters_sequence_including_knowledge_qualifies_the_abstinence_it_commends:
  fixes commendedInPeter informedByKnowledge qualifiedObservance :: "'a \<Rightarrow> bool"
    and abstinence :: "'a"
  assumes "commendedInPeter abstinence \<and> informedByKnowledge abstinence"
    "\<forall> a. commendedInPeter a \<longrightarrow> informedByKnowledge a \<longrightarrow> qualifiedObservance a"
  shows "qualifiedObservance abstinence"
  using assms by blast

lemma both_eating_and_refraining_can_belong_to_the_kingdom_under_the_same_principles_of_reason_faith_and_charity:
  fixes reasonable fromFaith fromCharity belongsToKingdom :: "'a \<Rightarrow> bool"
    and eating refraining :: "'a"
  assumes "reasonable eating \<and> fromFaith eating \<and> fromCharity eating"
    "reasonable refraining \<and> fromFaith refraining \<and> fromCharity refraining"
    "\<forall> a. reasonable a \<longrightarrow> fromFaith a \<longrightarrow> fromCharity a \<longrightarrow> belongsToKingdom a"
  shows "belongsToKingdom eating \<and> belongsToKingdom refraining"
  using assms by blast

lemma a_technical_and_a_moral_judgment_can_have_the_same_action_for_their_subject_and_distinct_formal_ends:
  fixes evaluatedFor :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and health goodOfReason :: "'e"
  assumes "evaluatedFor act health"
    "evaluatedFor act goodOfReason"
    "health \<noteq> goodOfReason"
  shows "\<exists> a e f. e \<noteq> f \<and> evaluatedFor a e \<and> evaluatedFor a f"
  using assms by blast

lemma direction_toward_less_can_terminate_at_the_rational_mean: "\<exists>(before::nat) after due. after < before \<and> after = due \<and> \<not> after < due"
  by (rule the_etymology_of_taking_away_excludes_the_mean_only_if_every_decrease_is_a_defect_of_reason)

lemma gregorys_proud_abstainer_fails_the_end_required_for_the_virtue:
  fixes externalPractice seeksOnlyOwnGlory orderedToGod virtuous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "externalPractice act"
    "seeksOnlyOwnGlory act"
    "\<forall> a. seeksOnlyOwnGlory a \<longrightarrow> \<not> orderedToGod a"
    "\<forall> a. virtuous a \<longrightarrow> orderedToGod a"
  shows "externalPractice act \<and> \<not> virtuous act"
  using assms by blast

lemma gregorys_claim_that_other_virtues_commend_abstinence_rules_out_distinctness_only_if_distinctness_requires_complete_independence:
  fixes needsHelp distinctVirtue :: "'v \<Rightarrow> bool"
    and abstinence :: "'v"
  assumes "needsHelp abstinence"
    "\<forall> v. distinctVirtue v \<longrightarrow> \<not> needsHelp v"
  shows "\<not> distinctVirtue abstinence"
  using assms by blast

lemma a_common_end_of_bodily_discipline_does_not_alone_establish_identity_of_abstinence_and_chastity:
  fixes serves :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and abstinence chastity :: "'v"
    and discipline :: "'e"
  assumes "serves abstinence discipline"
    "serves chastity discipline"
    "abstinence \<noteq> chastity"
  shows "\<not> (\<forall> x y e. serves x e \<longrightarrow> serves y e \<longrightarrow> x = y)"
  using assms by blast

lemma first_timothys_joint_admonition_of_contentment_does_not_make_food_and_clothing_identical_objects_of_moral_assessment:
  fixes contentmentRequired specialDifficulty :: "'a \<Rightarrow> bool"
    and food clothing :: "'a"
  assumes "contentmentRequired food \<and> contentmentRequired clothing"
    "specialDifficulty food"
    "\<not> specialDifficulty clothing"
  shows "(\<exists> x. contentmentRequired x \<and> specialDifficulty x) \<and> (\<exists> y. contentmentRequired y \<and> \<not> specialDifficulty y)"
  using assms by blast

lemma the_natural_necessity_and_pleasure_of_food_supply_the_special_difficulty_behind_macrobiuss_classification:
  fixes necessary attractive distinctDifficulty :: "'g \<Rightarrow> bool"
    and food :: "'g"
  assumes "necessary food"
    "attractive food"
    "\<forall> g. necessary g \<longrightarrow> attractive g \<longrightarrow> distinctDifficulty g"
  shows "distinctDifficulty food"
  by (rule necessity_and_pleasure_of_food_ground_a_distinct_problem_of_moderation[where food=food and necessaryForLife=necessary and attractive=attractive and createsDistinctDifficulty=distinctDifficulty]) (use assms in auto)+

lemma the_connection_of_perfect_virtues_through_prudence_allows_one_to_support_another:
  fixes hasPerfect rightEnd :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and prudent :: "'p \<Rightarrow> bool"
    and agent :: "'p"
    and abstinence otherVirtue :: "'v"
  assumes "hasPerfect agent abstinence"
    "\<forall> p v. hasPerfect p v \<longrightarrow> prudent p"
    "\<forall> p. prudent p \<longrightarrow> (\<forall> v. rightEnd p v)"
    "\<forall> p v. prudent p \<longrightarrow> rightEnd p v \<longrightarrow> hasPerfect p v"
  shows "hasPerfect agent otherVirtue"
proof -
  have connected: "\<forall>v. hasPerfect agent v" by (rule perfect_moral_virtues_are_connected_through_prudence[where hasPerfect=hasPerfect and rightEnd=rightEnd and prudent=prudent and v=abstinence]) (use assms in auto)+
  show ?thesis using connected by blast
qed

lemma a_habit_that_supports_chastity_can_also_address_the_growth_of_disordered_desire_for_food_in_its_own_matter:
  fixes unmeasured stronger needsDirection :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "unmeasured desire"
    "\<forall> a. unmeasured a \<longrightarrow> stronger a"
    "\<forall> a. stronger a \<longrightarrow> needsDirection a"
  shows "needsDirection desire"
  by (rule unchecked_desire_can_grow_by_being_indulged[where desire=desire and indulgedWithoutMeasure=unmeasured and strongerAppetite=stronger and needsGuidance=needsDirection]) (use assms in auto)+

lemma a_natural_need_and_an_artificial_provision_can_both_call_for_contentment_without_having_the_same_origin:
  fixes arisesFromNature suppliedByArt :: "'a \<Rightarrow> bool"
    and food garment :: "'a"
  assumes "arisesFromNature food"
    "suppliedByArt garment"
    "\<not> arisesFromNature garment"
  shows "food \<noteq> garment \<and> suppliedByArt garment"
  using assms by blast

end
