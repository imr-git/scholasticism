theory Modesty_The_Common_Name_Of_Measure_And_Its_Four_Fields_Disputed
  imports Aquinas_AngelicGovernance Cruelty_Mercilessness_And_The_Intention_Of_Severity_Disputed
begin

lemma the_generality_of_measure_in_augustines_account_does_not_make_every_measured_act_an_act_of_special_temperance:
  fixes measured specialTemperance strongest :: "'a \<Rightarrow> bool"
    and decision :: "'a"
  assumes "measured decision"
    "\<not> strongest decision"
    "\<forall> a. specialTemperance a \<longrightarrow> strongest a"
  shows "\<exists> a. measured a \<and> \<not> specialTemperance a"
  by (rule moderation_in_general_outreaches_temperance_in_its_strict_matter[where measured=measured and strictTemperance=specialTemperance and concernsStrongestAttractions=strongest and judgmentAct=decision, OF assms])

lemma sharing_the_feature_that_explains_the_name_does_not_identify_two_virtues_with_different_special_matters:
  fixes moderates :: "'v \<Rightarrow> bool"
    and matter :: "'v \<Rightarrow> 'm"
    and temperance modesty :: "'v"
  assumes "moderates temperance \<and> moderates modesty"
    "matter temperance \<noteq> matter modesty"
  shows "\<exists> v w. moderates v \<and> moderates w \<and> v \<noteq> w"
  using assms by metis

lemma the_earlier_distinction_between_two_ends_of_correction_leaves_the_manner_of_correcting_open:
  fixes endOf :: "'a \<Rightarrow> 'g"
    and fraternal judicial :: "'a"
    and amendment publicRight :: "'g"
  assumes "endOf fraternal = amendment"
    "endOf judicial = publicRight"
    "amendment \<noteq> publicRight"
  shows "fraternal \<noteq> judicial"
  by (rule correcting_for_the_persons_good_and_for_the_community_have_different_ends[where endOf=endOf and fraternal=fraternal and judicial=judicial and amendment=amendment and commonRight=publicRight, OF assms])

lemma ciceros_alliance_of_modesty_with_temperance_leaves_a_place_for_matters_outside_the_principal_virtues_strict_domain:
  fixes liberal costly magnificent :: "'a \<Rightarrow> bool"
    and ordinary :: "'a"
  assumes "liberal ordinary"
    "\<not> costly ordinary"
    "\<forall> a. magnificent a \<longrightarrow> costly a"
  shows "\<exists> a. liberal a \<and> \<not> magnificent a"
  by (rule aristotles_restriction_to_costly_works_leaves_room_for_other_uses_of_money_within_liberality[where liberal=liberal and costly=costly and magnificent=magnificent and ordinary=ordinary, OF assms])

lemma the_angelic_orders_supply_an_example_where_a_shared_perfection_does_not_give_each_order_its_proper_name:
  fixes higher lower :: "'e"
    and feature :: "'f"
    and possesses namedFor exceeds :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "possesses higher feature \<and> possesses lower feature"
    "exceeds higher feature"
    "\<forall> e f. exceeds e f \<longrightarrow> \<not> namedFor e f"
  shows "possesses higher feature \<and> \<not> namedFor higher feature"
  by (rule a_shared_perfection_need_not_supply_each_orders_proper_name[where higher=higher and lower=lower and illumination=feature and possesses=possesses and characteristicallyNamedFor=namedFor and possessedByExcess=exceeds, OF assms])

lemma the_need_for_measure_in_milder_matters_leaves_room_for_the_allied_virtue_of_modesty:
  fixes needsMeasure strict fallsUnderModesty :: "'a \<Rightarrow> bool"
    and ordinary :: "'a"
  assumes "needsMeasure ordinary"
    "\<not> strict ordinary"
    "\<forall> a. needsMeasure a \<longrightarrow> (\<not> strict a) \<longrightarrow> fallsUnderModesty a"
  shows "fallsUnderModesty ordinary"
  by (rule lesser_matters_of_moderation_still_require_a_virtue[where needsModeration=needsMeasure and temperancesStrictMatter=strict and fallsUnderModesty=fallsUnderModesty and conduct=ordinary, OF assms])

lemma modesty_in_second_timothy_can_qualify_an_admonition_by_its_manner_without_being_its_immediate_end:
  fixes endOf :: "'a \<Rightarrow> 'g"
    and corrects measured :: "'a \<Rightarrow> bool"
    and counsel :: "'a"
    and amendment :: "'g"
  assumes "corrects counsel"
    "endOf counsel = amendment"
    "\<forall> a. corrects a \<longrightarrow> measured a"
  shows "\<exists> a. endOf a = amendment \<and> measured a"
  using assms by blast

lemma the_public_manifestation_of_modesty_in_philippians_does_not_make_everything_it_regulates_publicly_observable:
  fixes inward visibleSign :: "'a \<Rightarrow> bool"
    and indicates :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and disposition gesture :: "'a"
  assumes "inward disposition \<and> \<not> visibleSign disposition"
    "visibleSign gesture"
    "indicates gesture disposition"
  shows "\<exists> s d. visibleSign s \<and> inward d \<and> indicates s d \<and> s \<noteq> d"
  using assms by metis

lemma an_outward_gesture_with_modesty_need_not_fulfill_a_strict_obligation_of_justice:
  fixes outward showsMeasure rendersDebt :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "outward gesture"
    "showsMeasure gesture"
    "\<not> rendersDebt gesture"
  shows "\<exists> a. outward a \<and> showsMeasure a \<and> \<not> rendersDebt a"
  by (rule an_exterior_act_can_be_considered_in_respect_of_measure_or_of_debt[where exterior=outward and displaysModesty=showsMeasure and rendersStrictDebt=rendersDebt and gesture=gesture, OF assms])

lemma the_desire_to_know_and_the_truth_of_what_is_known_can_be_measured_separately:
  fixes orderlyDesire knows :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and learner :: "'p"
    and subjectMatter :: "'s"
  assumes "orderlyDesire learner subjectMatter"
    "\<not> knows learner subjectMatter"
  shows "\<not> (\<forall> p s. orderlyDesire p s \<longrightarrow> knows p s)"
  using assms by blast

datatype modesty_field = AspirationField | LearningDesireField | MovementField | AppearanceField
fun inward_modesty_field where
  "inward_modesty_field AspirationField = True"
| "inward_modesty_field LearningDesireField = True"
| "inward_modesty_field MovementField = False"
| "inward_modesty_field AppearanceField = False"
lemma ciceros_four_fields_include_two_inward_domains_and_two_exterior_domains:
  "(\<forall>f. inward_modesty_field f \<longleftrightarrow> f = AspirationField \<or> f = LearningDesireField) \<and>
   (\<forall>f. \<not> inward_modesty_field f \<longleftrightarrow> f = MovementField \<or> f = AppearanceField)"
proof
  show "\<forall>f. inward_modesty_field f \<longleftrightarrow> f = AspirationField \<or> f = LearningDesireField"
    by (metis inward_modesty_field.simps modesty_field.exhaust)
  show "\<forall>f. \<not> inward_modesty_field f \<longleftrightarrow> f = MovementField \<or> f = AppearanceField"
    by (metis inward_modesty_field.simps modesty_field.exhaust)
qed

lemma visible_conduct_can_give_evidence_of_inward_moderation_without_exhausting_modestys_domain:
  fixes internal externalAct broadModesty :: "'a \<Rightarrow> bool"
    and hope gesture :: "'a"
  assumes "internal hope \<and> broadModesty hope"
    "externalAct gesture \<and> broadModesty gesture"
  shows "(\<exists> a. internal a \<and> broadModesty a) \<and> (\<exists> a. externalAct a \<and> broadModesty a)"
  by (rule modesty_in_ciceros_broad_sense_can_extend_to_inner_as_well_as_exterior_actions[where internal=internal and externalAct=externalAct and broadModesty=broadModesty and hope=hope and gesture=gesture, OF assms])

lemma distinct_virtues_of_ordinary_measure_can_be_grouped_under_one_common_name:
  fixes groupedUnder :: "'n \<Rightarrow> 'c"
    and play dress :: "'n"
    and modesty :: "'c"
  assumes "groupedUnder play = modesty"
    "groupedUnder dress = modesty"
    "play \<noteq> dress"
  shows "\<not> (\<forall> x y. groupedUnder x = groupedUnder y \<longrightarrow> x = y)"
  by (rule the_shorter_list_can_group_different_modifications_under_modesty[where groupedUnder=groupedUnder and dress=play and restraint=dress and modesty=modesty, OF assms])

end
