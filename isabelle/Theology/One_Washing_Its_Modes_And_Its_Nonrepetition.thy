theory One_Washing_Its_Modes_And_Its_Nonrepetition
  imports The_Kind_Of_Water_And_The_Meaning_Of_The_Baptismal_Form
begin

lemma a_common_mode_would_be_the_only_valid_mode_if_the_unity_of_baptism_required_uniformity_of_every_circumstance:
  fixes valid hasCommonMode immersed :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. valid r \<longrightarrow> hasCommonMode r"
    "\<forall> r. hasCommonMode r \<longrightarrow> immersed r"
  shows "\<forall> r. valid r \<longrightarrow> immersed r"
  using assms by blast

lemma a_water_washing_without_immersion_defeats_uniformity_of_mode_while_preserving_the_essential_washing:
  fixes pouring :: "'r"
    and bodilyWashing immersed :: "'r \<Rightarrow> bool"
  assumes "bodilyWashing pouring"
    "\<not> immersed pouring"
  shows "\<not> (\<forall> r. bodilyWashing r \<longrightarrow> immersed r)"
  by (rule a_valid_washing_without_immersion_refutes_the_claim_that_immersion_is_essential[where pouring=pouring and bodilyWashing=bodilyWashing and immersed=immersed, OF assms(1,2)])

lemma the_image_of_burial_in_romans_six_requires_immersion_only_if_no_other_washing_can_signify_the_burial:
  fixes valid signifiesBurial immersed :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. valid r \<longrightarrow> signifiesBurial r"
    "\<forall> r. signifiesBurial r \<longrightarrow> immersed r"
  shows "\<forall> r. valid r \<longrightarrow> immersed r"
  using assms by blast

lemma one_mode_can_be_more_expressive_of_burial_without_being_the_only_way_of_representing_it:
  fixes immersion pouring :: "'r"
    and mostExpressive representsBurial :: "'r \<Rightarrow> bool"
  assumes "mostExpressive immersion \<and> \<not> mostExpressive pouring"
    "representsBurial pouring"
  shows "immersion \<noteq> pouring \<and> \<not> (\<forall> r. representsBurial r \<longrightarrow> mostExpressive r)"
  using assms by blast

lemma the_objection_to_washing_a_part_would_follow_if_the_extent_of_the_washing_had_to_match_the_seat_of_the_fault:
  fixes partWashing :: "'r"
    and faultConfinedToPart adequate :: "'r \<Rightarrow> bool"
  assumes "\<not> faultConfinedToPart partWashing"
    "\<forall> r. adequate r \<longrightarrow> faultConfinedToPart r"
  shows "\<not> adequate partWashing"
  using assms by blast

lemma the_person_freed_from_inherited_guilt_can_still_transmit_the_inherited_condition_to_a_child:
  fixes parent :: "'p"
    and freed transmits :: "'p \<Rightarrow> bool"
  assumes "freed parent"
    "transmits parent"
  shows "\<not> (\<forall> p. freed p \<longrightarrow> \<not> transmits p)"
  using assms by blast

lemma hebrews_ten_associates_a_sprinkled_heart_and_a_body_washed_in_clean_water:
  fixes worshipper :: "'p"
    and heartSprinkled bodyWashed :: "'p \<Rightarrow> bool"
  assumes "heartSprinkled worshipper"
    "bodyWashed worshipper"
  shows "\<exists> p. heartSprinkled p \<and> bodyWashed p"
  using assms by blast

lemma a_threefold_sign_of_the_trinity_and_the_three_days_would_be_required_if_both_mysteries_had_to_be_shown_by_that_same_material_gesture:
  fixes valid materialMustShowThree immersedThrice :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. valid r \<longrightarrow> materialMustShowThree r"
    "\<forall> r. materialMustShowThree r \<longrightarrow> immersedThrice r"
  shows "\<forall> r. valid r \<longrightarrow> immersedThrice r"
  using assms by blast

lemma the_form_can_express_the_trinity_and_a_single_immersion_the_death_without_counting_three_days_in_the_gesture:
  fixes single :: "'r"
    and expressesTrinity figuresDeath countsThreeDays :: "'r \<Rightarrow> bool"
  assumes "expressesTrinity single"
    "figuresDeath single"
    "\<not> countsThreeDays single"
  shows "(expressesTrinity single \<and> figuresDeath single) \<and> \<not> (\<forall> r. expressesTrinity r \<longrightarrow> figuresDeath r \<longrightarrow> countsThreeDays r)"
  using assms by blast

lemma pelagiuss_reference_to_the_gospel_implies_identical_necessity_only_if_the_quoted_command_extends_to_both_word_and_gesture:
  fixes invocation gesture :: "'f"
    and commanded essential :: "'f \<Rightarrow> bool"
  assumes "commanded invocation \<and> commanded gesture"
    "\<forall> x. commanded x \<longrightarrow> essential x"
  shows "essential invocation \<and> essential gesture"
  using assms by blast

lemma a_material_gesture_can_resemble_a_commanded_form_without_becoming_the_direct_object_of_that_command:
  fixes words gesture :: "'f"
    and resembles :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and directlyCommanded :: "'f \<Rightarrow> bool"
  assumes "directlyCommanded words"
    "resembles gesture words"
    "\<not> directlyCommanded gesture"
  shows "\<not> (\<forall> x y. resembles x y \<longrightarrow> directlyCommanded y \<longrightarrow> directlyCommanded x)"
  using assms by blast

lemma counting_each_immersion_as_an_independent_baptism_would_multiply_baptisms_with_the_immersions:
  fixes first second :: "'g"
    and riteOf :: "'g \<Rightarrow> 'r"
  assumes "first \<noteq> second"
    "\<forall> x y. riteOf x = riteOf y \<longrightarrow> x = y"
  shows "riteOf first \<noteq> riteOf second"
  using assms by blast

lemma distinct_gestures_intended_as_parts_of_one_rite_do_not_count_as_two_baptisms:
  fixes first second :: "'g"
    and whole :: "'r"
    and riteOf :: "'g \<Rightarrow> 'r"
  assumes "first \<noteq> second"
    "riteOf first = whole \<and> riteOf second = whole"
  shows "riteOf first = riteOf second \<and> \<not> (\<forall> x y. riteOf x = riteOf y \<longrightarrow> x = y)"
  using assms by metis

lemma gregorys_reply_to_leander_allows_the_rites_to_point_to_unity_and_to_distinct_mysteries_without_multiplying_baptisms:
  fixes single three :: "'r"
    and unity persons burial :: "'m"
    and baptism triple followsCustom :: "'r \<Rightarrow> bool"
    and signifies :: "'r \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "baptism single \<and> baptism three"
    "\<not> triple single"
    "triple three"
    "\<forall> r. followsCustom r \<longrightarrow> triple r"
    "\<forall> r. baptism r \<longrightarrow> \<not> triple r \<longrightarrow> signifies r unity"
    "\<forall> r. baptism r \<longrightarrow> triple r \<longrightarrow> signifies r persons \<and> signifies r burial"
    "persons \<noteq> burial"
  shows "(signifies single unity \<and> signifies three persons \<and> signifies three burial) \<and> (\<exists> r. baptism r \<and> \<not> followsCustom r) \<and> \<not> (\<forall> r x y. signifies r x \<longrightarrow> signifies r y \<longrightarrow> x = y)"
  by (rule the_two_customs_of_immersion_allow_one_baptism_to_express_more_than_one_mystery[where single=single and tripleRite=three and unity=unity and persons=persons and burial=burial and baptism=baptism and triple=triple and followsCustom=followsCustom and signifies=signifies, OF assms(1-7)])

lemma recurrent_actual_faults_imply_recurrent_baptism_only_if_every_new_fault_requires_repetition_of_its_original_remedy:
  fixes penitent :: "'p"
    and renewedFault needsAnotherBaptism :: "'p \<Rightarrow> bool"
  assumes "renewedFault penitent"
    "\<forall> p. renewedFault p \<longrightarrow> needsAnotherBaptism p"
  shows "needsAnotherBaptism penitent"
  using assms by blast

lemma removal_of_a_later_impediment_by_penance_allows_the_effect_without_a_second_baptism:
  fixes before after :: "'t"
    and holdsBaptism impeded bearsFruit needsNew :: "'t \<Rightarrow> bool"
  assumes "holdsBaptism before \<and> holdsBaptism after"
    "impeded before \<and> \<not> impeded after"
    "\<forall> t. holdsBaptism t \<longrightarrow> \<not> impeded t \<longrightarrow> bearsFruit t"
    "\<forall> t. holdsBaptism t \<longrightarrow> \<not> needsNew t"
  shows "(impeded before \<and> holdsBaptism before) \<and> (bearsFruit after \<and> \<not> needsNew after)"
  using assms by blast

lemma the_comparison_with_john_requires_a_rule_making_the_ministers_dignity_measure_the_rite:
  fixes john sinner :: "'p"
    and atLeastAsWorthy :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and furtherRite :: "'p \<Rightarrow> bool"
  assumes "atLeastAsWorthy john sinner"
    "furtherRite john"
    "\<forall> x y. atLeastAsWorthy x y \<longrightarrow> furtherRite x \<longrightarrow> furtherRite y"
  shows "furtherRite sinner"
  using assms by blast

lemma augustines_contrast_between_john_and_a_sinful_minister_turns_on_whose_baptism_was_given:
  fixes johns christs :: "'r"
    and preparatory furtherRite :: "'r \<Rightarrow> bool"
  assumes "preparatory johns"
    "\<forall> r. preparatory r \<longrightarrow> furtherRite r"
    "\<not> furtherRite christs"
  shows "furtherRite johns \<and> johns \<noteq> christs"
  using assms by blast

lemma the_ruling_for_particular_groups_extends_to_all_separated_communities_only_if_the_ground_is_membership_alone:
  fixes particular other :: "'c"
    and separated needsBaptism :: "'c \<Rightarrow> bool"
  assumes "separated particular \<and> needsBaptism particular"
    "separated other"
    "\<forall> x y. separated x \<longrightarrow> separated y \<longrightarrow> needsBaptism x \<longrightarrow> needsBaptism y"
  shows "needsBaptism other"
  using assms by blast

lemma a_returning_person_with_a_valid_trinitarian_baptism_can_require_reconciliation_without_another_baptism:
  fixes returning :: "'p"
    and christForm valid separated reconcile baptizeAgain :: "'p \<Rightarrow> bool"
  assumes "christForm returning"
    "separated returning"
    "\<forall> p. christForm p \<longrightarrow> valid p"
    "\<forall> p. valid p \<longrightarrow> \<not> baptizeAgain p"
    "\<forall> p. separated p \<longrightarrow> reconcile p"
  shows "valid returning \<and> reconcile returning \<and> \<not> baptizeAgain returning"
  by (rule the_unchanged_baptism_of_a_returning_recipient_is_compatible_with_the_need_for_reconciliation[where returning=returning and christForm=christForm and valid=valid and separated=separated and reconcile=reconcile and baptizeAgain=baptizeAgain, OF assms(1-5)])

lemma uncertainty_that_a_first_baptism_occurred_would_justify_unconditional_repetition_only_with_a_further_rule_for_doubt:
  fixes candidate :: "'p"
    and uncertain needsUnconditional :: "'p \<Rightarrow> bool"
  assumes "uncertain candidate"
    "\<forall> p. uncertain p \<longrightarrow> needsUnconditional p"
  shows "needsUnconditional candidate"
  using assms by blast

lemma the_two_branches_of_the_conditional_form_avoid_repetition_whatever_the_truth_of_the_uncertain_history:
  fixes previouslyBaptized giveNow :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. giveNow p \<longleftrightarrow> \<not> previouslyBaptized p"
  shows "(\<forall> p. previouslyBaptized p \<longrightarrow> \<not> giveNow p) \<and> (\<forall> p. \<not> previouslyBaptized p \<longrightarrow> giveNow p)"
  using assms by blast

lemma the_repeatability_of_the_more_perfect_eucharist_would_transfer_to_baptism_only_if_dignity_ordered_repeatability:
  fixes eucharist baptism :: "'r"
    and morePerfect :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and repeatable :: "'r \<Rightarrow> bool"
  assumes "morePerfect eucharist baptism"
    "repeatable eucharist"
    "\<forall> x y. morePerfect x y \<longrightarrow> repeatable x \<longrightarrow> repeatable y"
  shows "repeatable baptism"
  using assms by blast

lemma one_birth_and_many_meals_allow_two_rites_to_represent_the_same_passion_with_different_patterns_of_repetition:
  fixes baptism eucharist :: "'r"
    and representsPassion repeatable :: "'r \<Rightarrow> bool"
  assumes "representsPassion baptism \<and> representsPassion eucharist"
    "\<not> repeatable baptism"
    "repeatable eucharist"
  shows "\<not> (\<forall> x y. representsPassion x \<longrightarrow> representsPassion y \<longrightarrow> repeatable x \<longrightarrow> repeatable y)"
  using assms by blast

lemma one_baptism_in_ephesians_excludes_a_second_distinct_regeneration_of_the_same_person_under_the_articles_reading:
  fixes person :: "'p"
    and first second :: "'r"
    and regenerates :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<forall> p a b. regenerates a p \<longrightarrow> regenerates b p \<longrightarrow> a = b"
    "regenerates first person"
    "regenerates second person"
  shows "first = second"
  by (rule uniqueness_of_regeneration_excludes_two_distinct_valid_baptisms_of_one_person[where person=person and first=first and second=second and regenerates=regenerates, OF assms(1-3)])

end
