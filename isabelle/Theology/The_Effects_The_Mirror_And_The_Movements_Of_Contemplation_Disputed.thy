theory The_Effects_The_Mirror_And_The_Movements_Of_Contemplation_Disputed
  imports The_Love_That_Moves_Study_And_The_Many_Acts_Of_One_Inquiry_Disputed
begin

datatype richard_grade = SensibleR | OrderedSensibleR | IntellectualMeasureR | IntelligibleR | DisclosedR | MysteryR
fun open_to_discovery :: "richard_grade \<Rightarrow> bool" where
 "open_to_discovery DisclosedR=False" | "open_to_discovery MysteryR=False" | "open_to_discovery _=True"
fun graspable_by_reason :: "richard_grade \<Rightarrow> bool" where
 "graspable_by_reason MysteryR=False" | "graspable_by_reason _=True"

lemma the_psalmists_knowledge_of_works_can_be_secondary_to_the_knowledge_of_their_cause:
  fixes effectOf leads :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and principal secondary :: "'o \<Rightarrow> bool"
    and effect cause :: "'o"
  assumes "effectOf effect cause"
    "\<forall> x y. effectOf x y \<longrightarrow> leads x y"
    "principal cause"
    "\<forall> x y. leads x y \<longrightarrow> principal y \<longrightarrow> secondary x"
  shows "principal cause \<and> secondary effect"
  by (rule considering_a_created_effect_can_serve_the_contemplation_of_divine_truth[where effectOf=effectOf and leadsTo=leads and principal=principal and secondary=secondary and effect=effect and cause=cause, OF assms])

lemma david_can_seek_knowledge_of_a_divine_work_for_the_sake_of_turning_to_god:
  fixes effectOf leads :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and principal secondary :: "'o \<Rightarrow> bool"
    and effect cause :: "'o"
  assumes "effectOf effect cause"
    "\<forall> x y. effectOf x y \<longrightarrow> leads x y"
    "principal cause"
    "\<forall> x y. leads x y \<longrightarrow> principal y \<longrightarrow> secondary x"
  shows "principal cause \<and> secondary effect"
  by (rule the_psalmists_knowledge_of_works_can_be_secondary_to_the_knowledge_of_their_cause[where effectOf=effectOf and leads=leads and principal=principal and secondary=secondary and effect=effect and cause=cause, OF assms])

lemma bernards_judgments_and_benefits_can_lead_to_different_perfections_attributed_to_the_same_god:
  fixes pointsTo :: "'e \<Rightarrow> 'a \<Rightarrow> bool"
    and judgmentAct benefit promise :: "'e"
    and justice goodness :: "'a"
  assumes "pointsTo judgmentAct justice"
    "pointsTo benefit goodness"
    "pointsTo promise goodness"
    "benefit \<noteq> promise"
  shows "pointsTo judgmentAct justice \<and> (\<exists> x y. x \<noteq> y \<and> pointsTo x goodness \<and> pointsTo y goodness)"
  using assms by blast

lemma a_benefit_already_conferred_and_a_benefit_promised_can_both_bear_on_the_knowledge_of_goodness:
  fixes pointsTo :: "'e \<Rightarrow> 'a \<Rightarrow> bool"
    and judgmentAct benefit promise :: "'e"
    and justice goodness :: "'a"
  assumes "pointsTo judgmentAct justice"
    "pointsTo benefit goodness"
    "pointsTo promise goodness"
    "benefit \<noteq> promise"
  shows "pointsTo judgmentAct justice \<and> (\<exists> x y. x \<noteq> y \<and> pointsTo x goodness \<and> pointsTo y goodness)"
  by (rule bernards_judgments_and_benefits_can_lead_to_different_perfections_attributed_to_the_same_god[where pointsTo=pointsTo and judgmentAct=judgmentAct and benefit=benefit and promise=promise and justice=justice and goodness=goodness, OF assms])

lemma richards_two_highest_grades_both_exceed_discovery_from_the_senses_while_differing_in_rational_grasp:
 "(\<forall>g. open_to_discovery g \<longrightarrow> graspable_by_reason g) \<and> \<not>open_to_discovery DisclosedR \<and> \<not>open_to_discovery MysteryR \<and> graspable_by_reason DisclosedR \<and> \<not>graspable_by_reason MysteryR"
 proof (intro conjI)
  show "\<forall>g. open_to_discovery g \<longrightarrow> graspable_by_reason g" by (intro allI, rename_tac g, case_tac g, simp_all)
 qed simp_all

lemma the_fifth_and_sixth_grades_supply_a_counterexample_to_identifying_discovery_and_grasp:
 "\<exists>g. \<not>open_to_discovery g \<and> graspable_by_reason g"
 using richards_two_highest_grades_both_exceed_discovery_from_the_senses_while_differing_in_rational_grasp by blast

lemma a_truth_that_perfects_a_knowers_intellect_need_not_be_the_ultimate_perfection_of_that_intellect:
  fixes contributes ultimate :: "'c \<Rightarrow> bool"
    and effect divineTruth :: "'c"
  assumes "contributes effect \<and> \<not> ultimate effect"
    "contributes divineTruth \<and> ultimate divineTruth"
  shows "effect \<noteq> divineTruth \<and> \<not> (\<forall> c. contributes c \<longrightarrow> ultimate c)"
  using assms by metis

lemma the_perfective_character_of_each_truth_does_not_make_every_truth_the_final_end:
  fixes contributes ultimate :: "'c \<Rightarrow> bool"
    and effect divineTruth :: "'c"
  assumes "contributes effect \<and> \<not> ultimate effect"
    "contributes divineTruth \<and> ultimate divineTruth"
  shows "effect \<noteq> divineTruth \<and> \<not> (\<forall> c. contributes c \<longrightarrow> ultimate c)"
  by (rule a_truth_that_perfects_a_knowers_intellect_need_not_be_the_ultimate_perfection_of_that_intellect[where contributes=contributes and ultimate=ultimate and effect=effect and divineTruth=divineTruth, OF assms])

lemma gregorys_principle_as_the_end_of_contemplation_allows_an_earlier_knowledge_of_its_effects:
  fixes effectOf leads :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and principal secondary :: "'o \<Rightarrow> bool"
    and work firstCause :: "'o"
  assumes "effectOf work firstCause"
    "\<forall> x y. effectOf x y \<longrightarrow> leads x y"
    "principal firstCause"
    "\<forall> x y. leads x y \<longrightarrow> principal y \<longrightarrow> secondary x"
  shows "principal firstCause \<and> secondary work"
  by (rule the_psalmists_knowledge_of_works_can_be_secondary_to_the_knowledge_of_their_cause[where effectOf=effectOf and leads=leads and principal=principal and secondary=secondary and effect=work and cause=firstCause, OF assms])

lemma jacobs_words_face_to_face_can_signify_a_represented_form_or_an_experiential_recognition:
  fixes figure recognition report :: "bool"
  assumes "figure \<or> recognition"
    "figure \<longrightarrow> report"
    "recognition \<longrightarrow> report"
  shows "report"
  using assms by blast

lemma either_of_aquinass_two_readings_of_jacobs_face_saying_accounts_for_the_report:
  fixes figure recognition report :: "bool"
  assumes "figure \<or> recognition"
    "figure \<longrightarrow> report"
    "recognition \<longrightarrow> report"
  shows "report"
  by (rule jacobs_words_face_to_face_can_signify_a_represented_form_or_an_experiential_recognition[where figure=figure and recognition=recognition and report=report, OF assms])

lemma using_an_image_in_order_to_know_an_intelligible_truth_does_not_make_the_image_the_last_object_known:
  fixes usesImage stopsAtImage understands :: "'e \<Rightarrow> bool"
    and reading :: "'e"
  assumes "usesImage reading"
    "understands reading \<and> \<not> stopsAtImage reading"
  shows "understands reading \<and> \<not> (\<forall> e. usesImage e \<longrightarrow> stopsAtImage e)"
  using assms by blast

lemma dionysiuss_symbols_can_bring_the_knower_beyond_the_figurative_medium_without_erasing_its_use:
  fixes usesImage stopsAtImage understands :: "'e \<Rightarrow> bool"
    and reading :: "'e"
  assumes "usesImage reading"
    "understands reading \<and> \<not> stopsAtImage reading"
  shows "understands reading \<and> \<not> (\<forall> e. usesImage e \<longrightarrow> stopsAtImage e)"
  by (rule using_an_image_in_order_to_know_an_intelligible_truth_does_not_make_the_image_the_last_object_known[where usesImage=usesImage and stopsAtImage=stopsAtImage and understands=understands and reading=reading, OF assms])

lemma seeing_other_things_in_a_light_does_not_entail_seeing_the_source_of_that_light:
  fixes observer :: "'p"
    and judgesInLight seesSource :: "'p \<Rightarrow> bool"
  assumes "judgesInLight observer"
    "\<not> seesSource observer"
  shows "\<not> (\<forall> p. judgesInLight p \<longrightarrow> seesSource p)"
  by (rule illumination_by_a_source_does_not_require_seeing_the_source_itself[where observer=observer and judgesUnderLight=judgesInLight and seesSource=seesSource, OF assms])

lemma gregorys_light_in_benedicts_vision_can_be_the_condition_of_sight_without_being_the_object_seen_in_itself:
  fixes observer :: "'p"
    and judgesInLight seesSource :: "'p \<Rightarrow> bool"
  assumes "judgesInLight observer"
    "\<not> seesSource observer"
  shows "\<not> (\<forall> p. judgesInLight p \<longrightarrow> seesSource p)"
  by (rule seeing_other_things_in_a_light_does_not_entail_seeing_the_source_of_that_light[where observer=observer and judgesInLight=judgesInLight and seesSource=seesSource, OF assms])

lemma gregorys_restriction_on_mortal_contemplation_can_be_stated_with_respect_to_ordinary_sensory_activity:
  fixes sees uses attends :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "sees episode"
    "\<forall> e. sees e \<longrightarrow> \<not> uses e"
    "\<forall> e. attends e \<longrightarrow> uses e"
  shows "\<not> attends episode"
  by (rule vision_without_images_excludes_simultaneous_attention_to_sensed_objects[where seesEssence=sees and usesImages=uses and attendsToSenses=attends and episode=episode, OF assms])

lemma a_motion_used_to_describe_the_understanding_does_not_end_the_external_rest_of_contemplation:
  fixes thinking outward vital :: "'e \<Rightarrow> bool"
    and meditation :: "'e"
  assumes "thinking meditation \<and> \<not> outward meditation"
    "\<forall> e. thinking e \<longrightarrow> vital e"
  shows "\<exists> e. vital e \<and> \<not> outward e"
  by (rule rest_from_external_movement_can_coexist_with_an_act_of_intellect[where thinking=thinking and outwardChange=outward and vitalAct=vital and contemplation=meditation, OF assms])

lemma quiet_from_outward_occupation_can_include_the_motion_of_understanding:
  fixes thinking outward vital :: "'e \<Rightarrow> bool"
    and meditation :: "'e"
  assumes "thinking meditation \<and> \<not> outward meditation"
    "\<forall> e. thinking e \<longrightarrow> vital e"
  shows "\<exists> e. vital e \<and> \<not> outward e"
  by (rule a_motion_used_to_describe_the_understanding_does_not_end_the_external_rest_of_contemplation[where thinking=thinking and outward=outward and vital=vital and meditation=meditation, OF assms])

lemma a_shared_end_of_steady_contemplation_does_not_make_the_human_and_angelic_routes_identical:
  fixes steady needsDiscourse :: "'a \<Rightarrow> bool"
    and angel human :: "'a"
  assumes "steady angel \<and> \<not> needsDiscourse angel"
    "steady human \<and> needsDiscourse human"
  shows "angel \<noteq> human \<and> \<not> (\<forall> a. steady a \<longrightarrow> needsDiscourse a)"
  using assms by metis

lemma similarity_to_angelic_uniformity_at_the_end_of_a_human_process_leaves_a_difference_in_how_it_is_attained:
  fixes steady needsDiscourse :: "'a \<Rightarrow> bool"
    and angel human :: "'a"
  assumes "steady angel \<and> \<not> needsDiscourse angel"
    "steady human \<and> needsDiscourse human"
  shows "angel \<noteq> human \<and> \<not> (\<forall> a. steady a \<longrightarrow> needsDiscourse a)"
  by (rule a_shared_end_of_steady_contemplation_does_not_make_the_human_and_angelic_routes_identical[where steady=steady and needsDiscourse=needsDiscourse and angel=angel and human=human, OF assms])

lemma a_discourse_through_distinct_objects_can_remain_ordered_by_one_divine_illumination:
  fixes attends :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and unified :: "'a \<Rightarrow> bool"
    and movement :: "'a"
    and first second :: "'o"
  assumes "first \<noteq> second"
    "attends movement first"
    "attends movement second"
    "unified movement"
  shows "\<exists> a. unified a \<and> (\<exists> x y. x \<noteq> y \<and> attends a x \<and> attends a y)"
  by (rule movement_in_thought_can_combine_variety_with_a_unifying_reference[where attendsTo=attends and holdsCommonReference=unified and movement=movement and first=first and second=second, OF assms])

lemma richards_many_images_of_reasoning_can_include_variety_of_objects_under_a_single_reference:
  fixes attends :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and unified :: "'a \<Rightarrow> bool"
    and movement :: "'a"
    and first second :: "'o"
  assumes "first \<noteq> second"
    "attends movement first"
    "attends movement second"
    "unified movement"
  shows "\<exists> a. unified a \<and> (\<exists> x y. x \<noteq> y \<and> attends a x \<and> attends a y)"
  by (rule a_discourse_through_distinct_objects_can_remain_ordered_by_one_divine_illumination[where attends=attends and unified=unified and movement=movement and first=first and second=second, OF assms])

lemma dionysiuss_oblique_motion_is_consistent_with_both_change_of_subject_and_stability_of_reference:
  fixes attends :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and unified :: "'a \<Rightarrow> bool"
    and movement :: "'a"
    and first second :: "'o"
  assumes "first \<noteq> second"
    "attends movement first"
    "attends movement second"
    "unified movement"
  shows "\<exists> a. unified a \<and> (\<exists> x y. x \<noteq> y \<and> attends a x \<and> attends a y)"
  by (rule a_discourse_through_distinct_objects_can_remain_ordered_by_one_divine_illumination[where attends=attends and unified=unified and movement=movement and first=first and second=second, OF assms])

end
