theory Enacted_Figures_And_The_Signs_Of_Rising
  imports Faith_Evidence_Disputed Signs_Of_Character_And_The_Intention_Of_A_Profession_Disputed Chosen_Witnesses_And_The_Order_Of_Their_Evidence
begin

lemma the_appearance_of_another_form_would_assert_a_falsehood_if_every_appearance_asserted_its_literal_content:
  fixes christ stranger :: "'p"
    and assertedTrue :: "'p \<Rightarrow> bool"
  assumes "christ \<noteq> stranger"
    "\<forall> p. assertedTrue p \<longrightarrow> p = christ"
  shows "\<not> assertedTrue stranger"
  using assms by metis

lemma the_action_on_the_emmaus_road_can_signify_the_disciples_estrangement_without_asserting_a_false_identity:
  fixes figure :: "'w"
    and estrangement stranger :: "'t"
    and intended :: "'w \<Rightarrow> 't"
    and asserted :: "'w \<Rightarrow> 't \<Rightarrow> bool"
  assumes "intended figure = estrangement"
    "\<forall> w t. asserted w t \<longleftrightarrow> intended w = t"
    "estrangement \<noteq> stranger"
  shows "asserted figure estrangement \<and> \<not> asserted figure stranger"
  by (rule the_intended_meaning_of_an_enacted_figure_explains_how_ambroses_and_gregorys_readings_avoid_false_assertion[where figure=figure and spiritual=estrangement and surface=stranger and intended=intended and asserted=asserted, OF assms(1-3)])

lemma the_exclusion_of_another_appearance_requires_assigning_its_cause_to_the_one_appearing:
  fixes christ :: "'p"
    and differentAppearance employsTrick :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. differentAppearance p \<longrightarrow> employsTrick p"
    "\<not> employsTrick christ"
  shows "\<not> differentAppearance christ"
  using assms by blast

lemma failure_of_recognition_can_occur_while_the_form_of_the_person_seen_is_retained:
  fixes walk :: "'e"
    and recognize altered :: "'e \<Rightarrow> bool"
  assumes "\<not> recognize walk"
    "\<not> altered walk"
  shows "\<not> (\<forall> e. \<not> recognize e \<longrightarrow> altered e)"
  using assms by blast

lemma the_loss_of_credit_for_all_appearances_depends_on_treating_one_unrecognized_appearance_as_a_false_testimony:
  fixes walk :: "'e"
    and trustworthy correctlyRecognized :: "'e \<Rightarrow> bool"
  assumes "\<not> correctlyRecognized walk"
    "\<forall> e. trustworthy e \<longrightarrow> correctlyRecognized e"
  shows "\<not> (\<forall> e. trustworthy e)"
  using assms by blast

lemma recognition_in_breaking_the_bread_limits_the_duration_of_the_disciples_earlier_impediment:
  fixes road bread :: "'t"
    and sees recognizes :: "'t \<Rightarrow> bool"
  assumes "sees road"
    "\<not> recognizes road"
    "recognizes bread"
  shows "(sees road \<and> \<not> recognizes road) \<and> road \<noteq> bread"
  using assms by metis

lemma marks_two_travelers_are_a_witness_to_an_appearance_in_another_form:
  fixes encounter :: "'e"
    and onRoad otherForm :: "'e \<Rightarrow> bool"
  assumes "onRoad encounter \<and> otherForm encounter"
  shows "\<exists> e. onRoad e \<and> otherForm e"
  using assms by blast

lemma a_general_exclusion_of_argument_from_faith_would_also_exclude_sensory_signs_if_both_were_arguments_in_the_same_sense:
  fixes sign :: "'e"
    and argument admissible :: "'e \<Rightarrow> bool"
  assumes "argument sign"
    "\<forall> e. argument e \<longrightarrow> \<not> admissible e"
  shows "\<not> admissible sign"
  using assms by blast

lemma an_exclusion_of_natural_demonstrations_leaves_other_kinds_of_evidence_undecided:
  fixes appearance :: "'e"
    and perceptible demonstrates :: "'e \<Rightarrow> bool"
  assumes "perceptible appearance"
    "\<not> demonstrates appearance"
  shows "\<not> (\<forall> e. perceptible e \<longrightarrow> demonstrates e)"
  using assms by blast

lemma gregorys_exclusion_of_merit_would_apply_if_the_sensible_sign_made_the_article_demonstratively_known:
  fixes resurrection :: "'c"
    and demonstrated meritoriouslyBelieved :: "'c \<Rightarrow> bool"
  assumes "demonstrated resurrection"
    "\<forall> c. demonstrated c \<longrightarrow> \<not> meritoriouslyBelieved c"
  shows "\<not> meritoriouslyBelieved resurrection"
  using assms by blast

lemma making_a_sign_visible_and_demonstrating_the_proposition_proposed_to_faith_can_have_different_objects:
  fixes sign article :: "'c"
    and evident :: "'c \<Rightarrow> bool"
  assumes "evident sign"
    "\<not> evident article"
  shows "sign \<noteq> article"
  using assms by metis

lemma the_blessing_of_those_who_believe_without_seeing_would_rule_out_signs_if_every_sign_made_the_very_object_seen:
  fixes disciple :: "'p"
    and usesSign seesArticle hasBlessing :: "'p \<Rightarrow> bool"
  assumes "usesSign disciple"
    "\<forall> p. usesSign p \<longrightarrow> seesArticle p"
    "\<forall> p. seesArticle p \<longrightarrow> \<not> hasBlessing p"
  shows "\<not> hasBlessing disciple"
  using assms by blast

lemma thomass_sight_of_the_wounds_and_confession_of_god_do_not_require_seeing_the_object_he_believes:
  fixes humanity divinity :: "'c"
    and sees believes :: "'c \<Rightarrow> bool"
  assumes "sees humanity"
    "believes divinity"
    "\<forall> x. sees x \<longrightarrow> \<not> believes x"
  shows "humanity \<noteq> divinity \<and> \<not> sees divinity"
proof -
  have distinction: "humanity \<noteq> divinity" by (rule thomas_saw_humanity_and_confessed_divinity[where sees=sees and believes=believes and humanity=humanity and divinity=divinity, OF assms(1-3)])
  from distinction assms(2,3) show ?thesis by blast
qed

lemma acts_presents_the_appearances_with_signs_and_teaching_about_the_kingdom:
  fixes fortyDays :: "'e"
    and signs kingdom :: "'e \<Rightarrow> bool"
  assumes "signs fortyDays \<and> kingdom fortyDays"
  shows "\<exists> e. signs e \<and> kingdom e"
  using assms by blast

lemma an_angelic_appearance_with_similar_features_prevents_a_single_outward_sign_from_identifying_a_risen_human_body:
  fixes angel :: "'p"
    and apparentMeal risenHuman :: "'p \<Rightarrow> bool"
  assumes "apparentMeal angel"
    "\<not> risenHuman angel"
  shows "\<not> (\<forall> p. apparentMeal p \<longrightarrow> risenHuman p)"
  using assms by blast

lemma christs_ability_to_eat_and_his_freedom_from_need_are_consistent_with_the_difference_between_his_meal_and_the_angels:
  fixes christ angel :: "'p"
    and ate neededFood couldEat :: "'p \<Rightarrow> bool"
  assumes "ate christ"
    "\<forall> p. ate p \<longrightarrow> couldEat p"
    "\<not> neededFood christ"
    "\<not> ate angel"
  shows "(couldEat christ \<and> \<not> neededFood christ) \<and> angel \<noteq> christ"
proof -
  have capability: "(couldEat christ \<and> \<not> neededFood christ) \<and> \<not> (\<forall> p. ate p \<longrightarrow> neededFood p)" by (rule an_act_of_eating_can_manifest_bodily_power_without_implying_a_need_for_food[where christ=christ and ate=ate and neededFood=neededFood and couldEat=couldEat, OF assms(1-3)])
  from capability assms(1,4) show ?thesis by auto
qed

lemma the_apparent_conflict_of_palpability_and_glory_follows_only_if_the_conditions_of_mortal_life_bound_all_human_nature:
  fixes christ :: "'p"
    and unusual human :: "'p \<Rightarrow> bool"
  assumes "unusual christ"
    "\<forall> p. unusual p \<longrightarrow> \<not> human p"
  shows "\<not> human christ"
  using assms by blast

lemma a_body_both_palpable_and_incorruptible_defeats_the_transfer_from_present_weakness_to_every_human_body:
  fixes christ :: "'p"
    and palpable incorruptible :: "'p \<Rightarrow> bool"
  assumes "palpable christ"
    "incorruptible christ"
  shows "\<not> (\<forall> p. palpable p \<longrightarrow> \<not> incorruptible p)"
  using assms by blast

lemma a_direction_given_to_mary_would_exclude_every_disciples_touch_under_a_universal_scope_assumption:
  fixes mary disciple :: "'p"
    and forbidden :: "'p \<Rightarrow> bool"
  assumes "forbidden mary"
    "forbidden mary \<longrightarrow> (\<forall> p. forbidden p)"
  shows "forbidden disciple"
  using assms by blast

lemma the_womens_contact_in_matthew_precludes_a_universal_prohibition_read_into_the_address_to_mary:
  fixes woman :: "'p"
    and touched permissible :: "'p \<Rightarrow> bool"
  assumes "touched woman"
    "permissible woman"
  shows "(\<exists> p. touched p \<and> permissible p) \<and> \<not> (\<forall> p. \<not> permissible p)"
  using assms by blast

lemma the_absence_of_a_manifestation_of_brightness_counts_against_sufficiency_if_every_complete_sign_must_display_brightness:
  fixes appearances :: "'e"
    and showsBrightness sufficient :: "'e \<Rightarrow> bool"
  assumes "\<not> showsBrightness appearances"
    "\<forall> e. sufficient e \<longrightarrow> showsBrightness e"
  shows "\<not> sufficient appearances"
  using assms by blast

lemma signs_of_identity_and_signs_of_glory_can_be_chosen_for_different_purposes:
  fixes brightness familiar :: "'e"
    and showsGlory permitsRecognition :: "'e \<Rightarrow> bool"
  assumes "showsGlory brightness"
    "\<not> permitsRecognition brightness"
    "permitsRecognition familiar"
  shows "(\<exists> e. showsGlory e \<and> \<not> permitsRecognition e) \<and> familiar \<noteq> brightness"
  using assms by metis

lemma two_postures_reported_at_the_tomb_can_be_reconciled_if_the_witnesses_see_successive_moments:
  fixes john luke :: "'t"
    and seated standing :: "'t \<Rightarrow> bool"
  assumes "seated john"
    "standing luke"
    "\<forall> t. seated t \<longrightarrow> \<not> standing t"
  shows "(\<exists> t. seated t) \<and> (\<exists> t. standing t) \<and> john \<noteq> luke"
  using assms by metis

lemma wisdoms_universal_disposition_applies_to_the_choice_of_signs_under_the_identification_of_christ_with_divine_wisdom:
  fixes signs :: "'e"
    and disposedByWisdom fitting :: "'e \<Rightarrow> bool"
  assumes "disposedByWisdom signs"
    "\<forall> e. disposedByWisdom e \<longrightarrow> fitting e"
  shows "fitting signs"
  using assms by blast

end
