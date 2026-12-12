theory Aquinas_TheAstronomersEclipseTheRainBirdAndAugustinesQuestionAboutDreams
  imports Aquinas_TheContingencyOfSocratesRunningAndTheNecessityOfHisMovingIfHeRuns
begin

lemma an_account_applicable_to_every_time_does_not_make_every_instance_presently_accessible:
  fixes present future :: "'occasion"
    and applies instantiated recognized :: "'occasion \<Rightarrow> bool"
  assumes "applies present \<and> applies future"
    "instantiated present \<and> \<not> instantiated future"
    "\<forall> x. applies x \<longrightarrow> instantiated x \<longrightarrow> recognized x"
    "\<forall> x. recognized x \<longrightarrow> instantiated x"
  shows "(recognized present \<and> \<not> recognized future) \<and> present \<noteq> future \<and> \<not> (\<forall> x. applies x \<longrightarrow> recognized x)"
  proof -
  note h = the_same_species_can_be_available_for_a_present_and_a_future_instance_while_only_the_present_instance_now_has_the_represented_nature[where present=present and future=future and applies=applies and instantiated=instantiated and recognizedNow=recognized, OF assms]
  show ?thesis using h assms(2) by blast
qed

lemma an_accurate_dream_during_sensory_withdrawal_can_still_depend_on_a_received_sign:
  fixes dream :: "'occasion"
    and withdrawn correct dependsOnSign unaided :: "'occasion \<Rightarrow> bool"
  assumes "withdrawn dream \<and> correct dream"
    "dependsOnSign dream"
    "\<forall> d. unaided d \<longrightarrow> \<not> dependsOnSign d"
  shows "(withdrawn dream \<and> correct dream \<and> \<not> unaided dream) \<and> \<not> (\<forall> d. withdrawn d \<longrightarrow> correct d \<longrightarrow> unaided d)"
  using assms by blast

lemma a_birds_call_can_be_a_sign_to_an_observer_without_an_intellectual_prediction_by_the_bird:
  fixes crow observer :: "'agent"
    and cry :: "'sign"
    and makes reads :: "'agent \<Rightarrow> 'sign \<Rightarrow> bool"
    and predicts :: "'agent \<Rightarrow> bool"
  assumes "makes crow cry \<and> \<not> predicts crow"
    "reads observer cry"
    "\<forall> a. reads a cry \<longrightarrow> predicts a"
  shows "(predicts observer \<and> \<not> predicts crow) \<and> observer \<noteq> crow \<and> \<not> (\<forall> a. makes a cry \<longrightarrow> predicts a)"
  using assms by blast

lemma the_unavailability_of_an_informing_messenger_leaves_open_inference_from_a_known_cause:
  fixes eclipse :: "'event"
    and announced :: "'messenger \<Rightarrow> 'event \<Rightarrow> bool"
    and learnedByReport knownFromCause :: "'event \<Rightarrow> bool"
  assumes "\<not> (\<exists> m. announced m eclipse)"
    "\<forall> x. learnedByReport x \<longrightarrow> (\<exists> m. announced m x)"
    "knownFromCause eclipse"
  shows "(knownFromCause eclipse \<and> \<not> learnedByReport eclipse) \<and> \<not> (\<forall> x. knownFromCause x \<longrightarrow> learnedByReport x)"
  using assms by blast

lemma a_future_contingent_actually_present_to_the_eternal_view_can_escape_certain_prediction_by_its_human_observer:
  fixes event :: "'event"
    and instant :: "'time"
    and actual eternal divineKnown :: "'event \<Rightarrow> 'time \<Rightarrow> bool"
    and openCause certain knownCause determined seesPresent :: "'event \<Rightarrow> bool"
  assumes "actual event instant \<and> openCause event"
    "\<forall> x t. actual x t \<longrightarrow> eternal x t"
    "\<forall> x t. eternal x t \<longrightarrow> divineKnown x t"
    "\<forall> x. certain x \<longrightarrow> (knownCause x \<and> determined x) \<or> seesPresent x"
    "\<forall> x. \<not> seesPresent x"
    "\<forall> x. openCause x \<longrightarrow> \<not> determined x"
  shows "(divineKnown event instant \<and> \<not> certain event) \<and> \<not> (\<forall> x t. divineKnown x t \<longrightarrow> certain x)"
  proof -
  note h = an_event_open_in_its_cause_can_be_known_as_present_to_god_without_being_naturally_certain_to_a_created_knower[where e=event and t=instant and actual=actual and eternal=eternal and divineKnown=divineKnown and openCause=openCause and certain=certain and knownCause=knownCause and determined=determined and seesPresent=seesPresent, OF assms]
  show ?thesis using h by blast
qed

lemma the_astronomical_eclipse_and_two_possible_weather_outcomes_ground_different_strengths_of_forecast:
  fixes eclipse storm :: "'event"
    and dry :: "'day"
    and necessary usual certain forecast :: "'event \<Rightarrow> bool"
    and sign rain :: "'day \<Rightarrow> bool"
    and wetCount dryCount :: "nat"
  assumes "necessary eclipse"
    "usual storm"
    "\<forall> x. necessary x \<longrightarrow> certain x"
    "\<forall> x. usual x \<longrightarrow> forecast x"
    "dryCount < wetCount"
    "sign dry \<and> \<not> rain dry"
  shows "(certain eclipse \<and> forecast storm) \<and> (dryCount < wetCount \<and> \<not> (\<forall> d. sign d \<longrightarrow> rain d))"
  proof -
  note h = knowledge_from_a_necessary_cause_differs_from_conjecture[where eclipse=eclipse and storm=storm and necessaryCause=necessary and usualCause=usual and certain=certain and forecast=forecast, OF assms(1-4)]
  note rainLimit = a_usual_recovery_can_ground_a_prognosis_while_a_single_compatible_failure_defeats_causal_certainty[where exceptional=dry and fits=sign and recovers=rain and recoveries=wetCount and failures=dryCount, OF assms(5,6)]
  show ?thesis using h rainLimit by blast
qed

lemma a_time_invariant_causal_rule_predicts_the_particular_eclipse_only_if_its_antecedent_is_established_for_that_case:
  fixes appointed other :: "'time"
    and aligned eclipse :: "'time \<Rightarrow> bool"
  assumes "\<forall> t. aligned t \<longrightarrow> eclipse t"
    "aligned appointed"
    "\<not> eclipse other"
  shows "(eclipse appointed \<and> \<not> aligned other) \<and> \<not> (\<forall> t. eclipse t)"
  using assms by blast

lemma the_souls_wish_to_foresee_without_the_power_to_do_so_tests_the_innate_divination_thesis_reported_by_augustine:
  fixes missed assisted :: "'occasion"
    and wants foresees aided :: "'occasion \<Rightarrow> bool"
  assumes "wants missed \<and> \<not> foresees missed"
    "aided assisted \<and> foresees assisted"
  shows "\<not> (\<forall> t. wants t \<longrightarrow> foresees t) \<and> (\<exists> t. aided t \<and> foresees t) \<and> missed \<noteq> assisted"
  using assms by blast

lemma identical_recorded_birth_configurations_cannot_by_themselves_predict_the_different_lives_in_augustines_account_of_firminus:
  fixes firminus otherChild :: "'child"
    and chart :: "'child \<Rightarrow> 'chart"
    and bornFree :: "'child \<Rightarrow> bool"
  assumes "chart firminus = chart otherChild"
    "bornFree firminus \<and> \<not> bornFree otherChild"
  shows "firminus \<noteq> otherChild \<and> \<not> (\<exists> predictor. (\<forall> c. predictor (chart c) \<longleftrightarrow> bornFree c))"
  proof -
  note h = two_results_compatible_with_the_same_observed_cause_defeat_unique_prediction_of_the_contingent_outcome[where happens=firminus and fails=otherChild and observed=chart and outcome=bornFree, OF assms]
  show ?thesis using h assms(2) by blast
qed

lemma a_sleeper_can_receive_an_image_without_having_natural_access_to_every_cause_of_the_future:
  fixes obscure illuminated :: "'occasion"
    and receives understands :: "'occasion \<Rightarrow> bool"
  assumes "receives obscure \<and> \<not> understands obscure"
    "receives illuminated \<and> understands illuminated"
  shows "(\<exists> t. receives t \<and> understands t) \<and> \<not> (\<forall> t. receives t \<longrightarrow> understands t) \<and> obscure \<noteq> illuminated"
  using assms by blast

lemma one_weak_impression_can_register_during_sleep_while_falling_below_the_waking_threshold:
  fixes signal nightThreshold dayThreshold :: "nat"
  assumes "nightThreshold \<le> signal"
    "signal < dayThreshold"
  shows "nightThreshold < dayThreshold \<and> (nightThreshold \<le> signal \<and> \<not> dayThreshold \<le> signal)"
  using assms by auto

lemma the_animal_response_and_the_action_revised_after_deliberation_need_not_track_the_same_physical_impression_equally:
  fixes bird human :: "'agent"
    and affected displays revises :: "'agent \<Rightarrow> bool"
  assumes "affected bird \<and> affected human"
    "\<forall> x. affected x \<longrightarrow> \<not> revises x \<longrightarrow> displays x"
    "\<forall> x. revises x \<longrightarrow> \<not> displays x"
    "\<not> revises bird \<and> revises human"
  shows "(displays bird \<and> \<not> displays human) \<and> \<not> (\<forall> x. affected x \<longrightarrow> displays x)"
  using assms by blast

end
