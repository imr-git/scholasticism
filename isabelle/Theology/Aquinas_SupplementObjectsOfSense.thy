theory Aquinas_SupplementObjectsOfSense
  imports Aquinas_SupplementImmunityAndPerception
begin

lemma touch_would_be_excluded_only_if_every_act_of_touch_required_a_material_change:
  fixes touch :: "'kind"
    and active materialChange :: "'kind \<Rightarrow> bool"
  assumes "active touch \<longrightarrow> materialChange touch"
    "\<not> materialChange touch"
  shows "\<not> (\<forall> k. active k)"
  using assms by auto

lemma the_cessation_of_ordinary_nutrition_would_make_taste_purposeless_only_if_nutrition_exhausted_its_uses:
  fixes feeding sleep generation :: "'kind"
    and firstOnly reachesLast ordinary :: "'kind \<Rightarrow> bool"
    and usefulTaste :: "bool"
  assumes "firstOnly feeding \<and> firstOnly sleep \<and> firstOnly generation"
    "\<forall> k. firstOnly k \<longrightarrow> \<not> reachesLast k"
    "\<forall> k. ordinary k \<longrightarrow> reachesLast k"
    "usefulTaste \<longrightarrow> ordinary feeding"
  shows "\<not> usefulTaste"
  using an_operation_solely_ordered_to_acquiring_or_maintaining_bodily_integrity_is_outside_the_articles_final_mode_of_life[where feeding=feeding and sleep=sleep and generation=generation and firstOnly=firstOnly and reachesLast=reachesLast and ordinary=ordinary] assms by blast

lemma incorruption_would_exclude_every_act_of_smelling_if_smell_always_required_a_decomposing_exhalation:
  fixes smells vapour dissolution :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. smells e \<longrightarrow> vapour e"
    "\<forall> e. vapour e \<longrightarrow> dissolution e"
    "\<forall> e. \<not> dissolution e"
  shows "\<forall> e. \<not> smells e"
  using assms by auto

lemma the_absence_of_learning_excludes_hearing_only_if_every_hearing_serves_new_instruction:
  fixes hearing learning :: "'kind \<Rightarrow> bool"
  assumes "\<forall> e. hearing e \<longrightarrow> learning e"
    "\<forall> e. \<not> learning e"
  shows "\<not> (\<exists> e. hearing e)"
  using assms by auto

lemma a_luminous_pupil_could_not_see_if_luminosity_excluded_reception_of_visible_form:
  fixes pupil :: "'kind"
    and luminous receives sees :: "'kind \<Rightarrow> bool"
  assumes "luminous pupil"
    "\<forall> k. luminous k \<longrightarrow> \<not> receives k"
    "\<forall> k. sees k \<longrightarrow> receives k"
  shows "\<not> sees pupil"
  using assms by auto

lemma a_fixed_minimum_visible_angle_can_impose_a_finite_range_without_fixing_the_same_range_for_all_eyes:
  fixes angle oldThreshold betterThreshold :: "nat"
  assumes "betterThreshold \<le> angle \<and> angle < oldThreshold"
  shows "\<not> oldThreshold \<le> angle \<and> betterThreshold \<le> angle"
  using assms by arith

lemma a_maximal_perfection_rule_selects_an_active_faculty_if_each_dormant_faculty_has_a_strictly_better_attainable_condition:
  fixes faculty :: "'kind"
    and dormant betterPossible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. dormant k \<longrightarrow> betterPossible k"
    "\<not> betterPossible faculty"
  shows "\<not> dormant faculty"
  using assms by auto

lemma the_argument_from_bodily_recompense_to_sensory_experience_requires_participation_at_the_power_nearer_the_soul:
  fixes body faculty :: "'kind"
    and receivesRecompense hasExperience :: "'kind \<Rightarrow> bool"
    and nearer :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "receivesRecompense body"
    "nearer faculty body"
    "\<forall> f b. nearer f b \<longrightarrow> receivesRecompense b \<longrightarrow> receivesRecompense f"
    "receivesRecompense faculty \<longrightarrow> hasExperience faculty"
  shows "hasExperience faculty"
  using assms by auto

datatype sense_faculty_82 = Seeing82 | Touching82 | Hearing82 | Smelling82 | Tasting82
fun object_available :: "bool \<Rightarrow> sense_faculty_82 \<Rightarrow> bool" where
  "object_available m Tasting82 = m"
| "object_available m Seeing82 = True"
| "object_available m Touching82 = True"
| "object_available m Hearing82 = True"
| "object_available m Smelling82 = True"

lemma a_shared_medium_cannot_be_absent_for_hearing_and_smell_if_it_is_present_for_sight:
  fixes sight hearing smell :: "'kind"
    and medium :: "'kind \<Rightarrow> nat"
    and available :: "nat \<Rightarrow> bool"
  assumes "medium hearing = medium sight \<and> medium smell = medium sight"
    "available (medium sight)"
  shows "available (medium hearing) \<and> available (medium smell)"
  using assms by auto

lemma fragrance_and_vocal_praise_provide_objects_for_two_senses_omitted_by_the_first_opinion:
  fixes fragrance praise air olfactory auditory smells hears :: "bool"
  assumes "fragrance \<and> praise"
    "air \<and> olfactory \<and> auditory"
    "fragrance \<longrightarrow> air \<longrightarrow> olfactory \<longrightarrow> smells"
    "praise \<longrightarrow> air \<longrightarrow> auditory \<longrightarrow> hears"
  shows "smells \<and> hears"
  using assms by auto

lemma the_four_unconditional_senses_and_the_conditional_taste_exhaust_the_five_cases:
  fixes k :: "sense_faculty_82"
    and moisture :: "bool"
  shows "object_available moisture k \<longleftrightarrow> k \<noteq> Tasting82 \<or> moisture"
  by (cases k) simp_all

lemma an_object_can_be_felt_without_material_damage_just_as_an_object_can_be_seen_without_materially_recolouring_the_pupil:
  fixes object organ :: "'kind"
    and hot :: "'kind \<Rightarrow> bool"
    and receives feels :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hot object"
    "receives organ object \<and> \<not> hot organ"
    "\<forall> r s. receives r s \<longrightarrow> hot s \<longrightarrow> feels r s"
  shows "feels organ object \<and> \<not> hot organ"
  using reception_of_an_external_sensible_quality_can_yield_perception_without_the_organ_acquiring_that_quality[where object=object and pupil=organ and white=hot and receivesFrom=receives and sees=feels] assms by blast

lemma the_status_of_taste_in_the_five_sense_division_depends_precisely_on_the_proposed_moisture:
  fixes moisture :: "bool"
  shows "object_available moisture Tasting82 \<longleftrightarrow> moisture"
  using the_four_unconditional_senses_and_the_conditional_taste_exhaust_the_five_cases[where k=Tasting82 and moisture=moisture] by simp

lemma a_vapour_only_explanation_fails_within_the_authors_proposed_finite_distribution_bound:
  fixes available required :: "nat"
    and reachesByVapour :: "bool"
  assumes "available < required"
    "reachesByVapour \<longrightarrow> required \<le> available"
  shows "\<not> reachesByVapour"
  using assms by arith

lemma vocal_praise_supplies_an_end_for_hearing_without_any_new_lesson:
  fixes praise :: "'kind"
    and audible heard learns :: "'kind \<Rightarrow> bool"
  assumes "audible praise \<and> \<not> learns praise"
    "\<forall> e. audible e \<longrightarrow> heard e"
  shows "(\<exists> e. heard e \<and> \<not> learns e) \<and> \<not> (\<forall> e. heard e \<longrightarrow> learns e)"
  using assms by auto

lemma failure_of_a_reflected_image_does_not_show_that_the_medium_failed_to_receive_light:
  fixes medium :: "'kind"
    and receives reflects showsImage :: "'kind \<Rightarrow> bool"
  assumes "receives medium \<and> \<not> reflects medium"
    "\<forall> m. showsImage m \<longrightarrow> reflects m"
  shows "receives medium \<and> \<not> showsImage medium"
  using assms by auto

lemma lowering_the_threshold_preserves_all_previously_visible_angles_and_can_admit_a_strictly_smaller_one:
  fixes lower ordinary :: "nat"
  assumes "lower < ordinary"
    "0 < lower"
  shows "(\<forall> angle. ordinary \<le> angle \<longrightarrow> lower \<le> angle) \<and> (\<exists> angle. 0 < angle \<and> lower \<le> angle \<and> \<not> ordinary \<le> angle)"
  proof -
    have monotone: "\<forall>angle. ordinary \<le> angle \<longrightarrow> lower \<le> angle" using assms by auto
    have witness: "0 < lower \<and> lower \<le> lower \<and> \<not> ordinary \<le> lower" using assms by arith
    with monotone show ?thesis by blast
  qed

end
