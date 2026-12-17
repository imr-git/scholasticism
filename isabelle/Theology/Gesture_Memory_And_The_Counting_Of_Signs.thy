theory Gesture_Memory_And_The_Counting_Of_Signs
  imports The_Words_Of_The_Assembly_And_The_Words_Of_Consecration
begin

lemma the_exodus_handwashing_rule_excludes_the_later_washing_only_if_sharing_the_action_means_observing_the_old_command_as_binding:
  fixes washing :: "'r"
    and resemblesMosaic observesAsBinding permitted :: "'r \<Rightarrow> bool"
  assumes "resemblesMosaic washing"
    "\<forall> r. resemblesMosaic r \<longrightarrow> observesAsBinding r"
    "\<forall> r. observesAsBinding r \<longrightarrow> \<not> permitted r"
  shows "\<not> permitted washing"
  using assms by blast

lemma the_handwashing_can_recall_the_old_washing_and_be_warranted_for_reverence_without_reinstating_the_entire_mosaic_ordinance:
  fixes washing :: "'r"
    and reverent signifiesPurity warranted handsAndFeet reinstates :: "'r \<Rightarrow> bool"
  assumes "reverent washing"
    "signifiesPurity washing"
    "\<forall> r. reverent r \<longrightarrow> signifiesPurity r \<longrightarrow> warranted r"
    "\<not> handsAndFeet washing"
    "\<forall> r. reinstates r \<longrightarrow> handsAndFeet r"
  shows "(warranted washing \<and> \<not> reinstates washing) \<and> \<not> (\<forall> r. warranted r \<longrightarrow> reinstates r)"
  using assms by blast

lemma exoduss_altar_incense_would_make_the_later_incense_an_obsolete_observance_only_if_a_material_in_common_carried_the_prior_obligation:
  fixes rite :: "'r"
    and employsOldMaterial fulfillsOldPrecept permitted :: "'r \<Rightarrow> bool"
  assumes "employsOldMaterial rite"
    "\<forall> r. employsOldMaterial r \<longrightarrow> fulfillsOldPrecept r"
    "\<forall> r. fulfillsOldPrecept r \<longrightarrow> \<not> permitted r"
  shows "\<not> permitted rite"
  using assms by blast

lemma incense_can_serve_reverence_at_a_place_and_signify_the_extension_of_grace_from_christ_to_the_faithful:
  fixes altar people :: "'o"
    and recallsChrist receivesByMinistry incensed :: "'o \<Rightarrow> bool"
  assumes "recallsChrist altar"
    "receivesByMinistry people"
    "\<forall> x. recallsChrist x \<longrightarrow> incensed x"
    "\<forall> x. receivesByMinistry x \<longrightarrow> incensed x"
    "\<not> recallsChrist people"
  shows "(incensed altar \<and> incensed people) \<and> \<not> (\<forall> x. incensed x \<longrightarrow> recallsChrist x)"
  using assms by blast

lemma the_rule_against_repeating_a_sacrament_would_exclude_repeated_cross_signs_if_each_were_a_new_sacrament:
  fixes gesture :: "'a"
    and repeatsSign repeatsSacrament admissible :: "'a \<Rightarrow> bool"
  assumes "repeatsSign gesture"
    "\<forall> a. repeatsSign a \<longrightarrow> repeatsSacrament a"
    "\<forall> a. repeatsSacrament a \<longrightarrow> \<not> admissible a"
  shows "\<not> admissible gesture"
  using assms by blast

lemma equal_numbers_of_cross_signs_can_refer_to_different_stages_in_the_passion_and_so_do_not_fix_one_meaning:
  fixes prayers hours :: "'g"
    and count :: "'g \<Rightarrow> nat"
    and meaning :: "'g \<Rightarrow> 's"
    and petitions duration :: "'s"
  assumes "count prayers = 3"
    "count hours = 3"
    "meaning prayers = petitions \<and> meaning hours = duration"
    "petitions \<noteq> duration"
  shows "(count prayers = count hours \<and> meaning prayers \<noteq> meaning hours) \<and> \<not> (\<forall> g h. count g = count h \<longrightarrow> meaning g = meaning h)"
  using assms by metis

lemma hebrews_rule_that_the_lesser_is_blessed_by_the_greater_excludes_any_postconsecration_gesture_taken_as_a_new_blessing_of_christ_by_the_priest:
  fixes priest christ :: "'p"
    and greater blesses :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<not> greater priest christ"
    "\<forall> a b. blesses a b \<longrightarrow> greater a b"
  shows "\<not> blesses priest christ"
  using assms by blast

lemma a_cross_sign_after_consecration_can_recall_the_cross_without_being_an_attempt_to_consecrate_christ_again:
  fixes later :: "'g"
    and signOfCross recallsPassion confersBlessing :: "'g \<Rightarrow> bool"
  assumes "signOfCross later"
    "recallsPassion later"
    "\<not> confersBlessing later"
  shows "(signOfCross later \<and> recallsPassion later) \<and> \<not> (\<forall> g. signOfCross g \<longrightarrow> confersBlessing g)"
  using assms by blast

lemma calling_all_the_movements_ridiculous_presupposes_that_the_apparent_gestures_have_no_fitting_ritual_purpose:
  fixes movement :: "'g"
    and appearsGestural ridiculous fitting :: "'g \<Rightarrow> bool"
  assumes "appearsGestural movement"
    "\<forall> g. appearsGestural g \<longrightarrow> ridiculous g"
    "\<forall> g. ridiculous g \<longrightarrow> \<not> fitting g"
  shows "\<not> fitting movement"
  using assms by blast

lemma a_visible_movement_can_be_proper_either_for_what_it_represents_or_for_its_role_in_guarding_the_gift:
  fixes posture care :: "'g"
    and imagesPassion protectsGift fitting :: "'g \<Rightarrow> bool"
  assumes "imagesPassion posture"
    "protectsGift care"
    "\<forall> g. imagesPassion g \<or> protectsGift g \<longrightarrow> fitting g"
    "\<not> imagesPassion care"
  shows "(fitting posture \<and> fitting care) \<and> \<not> (\<forall> g. fitting g \<longrightarrow> imagesPassion g)"
  using assms by blast

lemma repetition_of_a_greeting_would_make_it_inappropriate_only_if_its_later_uses_were_without_distinct_signification:
  fixes greeting :: "'g"
    and repeated purposeless proper :: "'g \<Rightarrow> bool"
  assumes "repeated greeting"
    "\<forall> g. repeated g \<longrightarrow> purposeless g"
    "\<forall> g. purposeless g \<longrightarrow> \<not> proper g"
  shows "\<not> proper greeting"
  using assms by blast

lemma five_greetings_with_a_turn_and_two_without_one_explain_why_the_counts_of_greetings_and_turns_are_unequal:
  fixes turned unturned greetings :: "nat"
  assumes "turned = 5"
    "unturned = 2"
    "greetings = turned + unturned"
  shows "greetings = 7 \<and> greetings \<noteq> turned"
  using assms by simp

lemma the_inference_from_ecclesial_practice_to_fittingness_depends_on_the_articles_premise_of_the_spirits_guidance:
  fixes custom :: "'r"
    and received guided mistaken fitting :: "'r \<Rightarrow> bool"
  assumes "received custom"
    "\<forall> r. received r \<longrightarrow> guided r"
    "\<forall> r. guided r \<longrightarrow> \<not> mistaken r"
    "\<forall> r. received r \<longrightarrow> \<not> mistaken r \<longrightarrow> fitting r"
  shows "fitting custom"
  using assms by blast

lemma a_bodily_sign_of_the_passion_is_one_instance_of_communication_by_deed_and_does_not_exhaust_the_other_purposes_of_ritual_actions:
  fixes gesture care :: "'g"
    and bodily verbal representsPassion servesReverence :: "'g \<Rightarrow> bool"
  assumes "bodily gesture"
    "\<not> verbal gesture"
    "representsPassion gesture"
    "bodily care \<and> servesReverence care"
    "\<not> representsPassion care"
  shows "(\<exists> x. bodily x \<and> representsPassion x \<and> \<not> verbal x) \<and> (bodily care \<and> servesReverence care) \<and> \<not> (\<forall> x. bodily x \<longrightarrow> representsPassion x)"
proof -
  have h: "\<exists>x. bodily x \<and> representsPassion x \<and> \<not> verbal x" by (rule a_liturgical_action_can_signify_the_passion_without_being_another_verbal_formula[where gesture=gesture and bodilyAction=bodily and verbalFormula=verbal and representsPassion=representsPassion, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

end
