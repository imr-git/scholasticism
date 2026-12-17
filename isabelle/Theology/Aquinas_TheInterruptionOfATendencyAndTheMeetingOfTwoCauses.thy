theory Aquinas_TheInterruptionOfATendencyAndTheMeetingOfTwoCauses
  imports Aquinas_TheTimeOfAnAppearanceAndThePowerOverAnAgent
begin

lemma the_necessity_of_an_effect_follows_from_a_necessary_configuration_only_if_its_presence_is_sufficient_on_every_admitted_course:
  fixes configuration effect :: "'course \<Rightarrow> bool"
  assumes "\<forall> h. configuration h"
    "\<forall> h. configuration h \<longrightarrow> effect h"
  shows "(\<forall> h. effect h) \<and> \<not> (\<exists> h. \<not> effect h)"
  using assms by blast

lemma being_within_an_agents_range_is_weaker_than_having_every_disposition_that_its_effect_requires:
  fixes obstructed :: "'material"
    and inRange disposed changed :: "'material \<Rightarrow> bool"
  assumes "inRange obstructed"
    "\<not> disposed obstructed"
    "\<forall> m. changed m \<longrightarrow> disposed m"
  shows "(inRange obstructed \<and> \<not> changed obstructed) \<and> \<not> (\<forall> m. inRange m \<longrightarrow> changed m)"
  using assms by blast

lemma accounting_for_both_the_obstacle_and_the_process_does_not_yet_account_for_their_meeting_on_every_course:
  fixes crossing clear :: "'course"
    and tendency obstacle meets :: "'course \<Rightarrow> bool"
  assumes "tendency crossing \<and> obstacle crossing \<and> meets crossing"
    "tendency clear \<and> obstacle clear \<and> \<not> meets clear"
  shows "(tendency clear \<and> obstacle clear \<and> crossing \<noteq> clear) \<and> \<not> (\<forall> c. tendency c \<longrightarrow> obstacle c \<longrightarrow> meets c)"
  using assms by metis

lemma a_weather_sign_may_be_present_even_when_a_stronger_intervening_motion_prevents_what_it_indicates:
  fixes forecast :: "'occasion"
    and sign interrupted eventuates :: "'occasion \<Rightarrow> bool"
  assumes "sign forecast"
    "interrupted forecast"
    "\<forall> e. interrupted e \<longrightarrow> \<not> eventuates e"
  shows "(sign forecast \<and> \<not> eventuates forecast) \<and> \<not> (\<forall> e. sign e \<longrightarrow> eventuates e)"
  using assms by blast

lemma choosing_against_a_bodily_inclination_and_executing_an_intervention_in_another_body_have_distinct_conditions:
  fixes carried blocked :: "'course"
    and chooses executes prevents :: "'course \<Rightarrow> bool"
  assumes "chooses carried \<and> chooses blocked"
    "executes carried \<and> \<not> executes blocked"
    "\<forall> c. executes c \<longrightarrow> prevents c"
    "\<forall> c. prevents c \<longrightarrow> executes c"
  shows "(chooses carried \<and> prevents carried \<and> chooses blocked \<and> \<not> prevents blocked) \<and> \<not> (\<forall> c. chooses c \<longrightarrow> prevents c)"
  using assms by blast

lemma falling_fire_and_available_fuel_can_have_explanations_on_two_courses_although_only_one_meeting_results_in_burning:
  fixes strike miss :: "'course"
    and falling fuel meets burns :: "'course \<Rightarrow> bool"
  assumes "falling strike \<and> fuel strike \<and> meets strike"
    "falling miss \<and> fuel miss \<and> \<not> meets miss"
    "\<forall> x. burns x \<longleftrightarrow> falling x \<and> fuel x \<and> meets x"
  shows "(burns strike \<and> \<not> burns miss \<and> strike \<noteq> miss) \<and> \<not> (\<forall> x. falling x \<longrightarrow> fuel x \<longrightarrow> burns x)"
  using separate_causal_tendencies_do_not_necessitate_their_coincidence[where strike=strike and miss=miss and fallingFire=falling and fuelPresent=fuel and meets=meets and burns=burns, OF assms] assms(2) by metis

lemma causal_explanations_for_whiteness_and_musicianship_do_not_require_a_single_per_se_natural_cause_of_their_conjunction:
  fixes white musical conjunction :: "'feature"
    and perSeUnity hasSpecificCause :: "'feature \<Rightarrow> bool"
  assumes "hasSpecificCause white \<and> hasSpecificCause musical"
    "\<not> perSeUnity conjunction"
    "\<forall> x. hasSpecificCause x \<longrightarrow> perSeUnity x"
  shows "(hasSpecificCause white \<and> hasSpecificCause musical \<and> \<not> hasSpecificCause conjunction) \<and> conjunction \<noteq> white \<and> conjunction \<noteq> musical"
  using assms by metis

lemma a_regular_higher_influence_does_not_secure_every_outcome_if_the_particular_cause_through_which_it_acts_can_fail:
  fixes failed :: "'course"
    and above operative effect :: "'course \<Rightarrow> bool"
  assumes "above failed"
    "\<not> operative failed"
    "\<forall> h. effect h \<longrightarrow> operative h"
  shows "(above failed \<and> \<not> effect failed) \<and> \<not> (\<forall> h. above h \<longrightarrow> effect h)"
  using assms by blast

lemma unequal_heating_at_two_locations_refutes_an_outcome_rule_depending_on_the_identity_of_the_sun_alone:
  fixes dacia ethiopia :: "'place"
    and source :: "'place \<Rightarrow> 'source"
    and heating :: "'place \<Rightarrow> nat"
  assumes "source dacia = source ethiopia"
    "heating dacia \<noteq> heating ethiopia"
  shows "dacia \<noteq> ethiopia \<and> \<not> (\<forall> x y. source x = source y \<longrightarrow> heating x = heating y)"
  using assms by metis

lemma a_causal_history_for_an_obstruction_does_not_entail_a_per_se_cause_pairing_it_with_this_particular_tendency:
  fixes hit miss :: "'course"
    and obstacleOrigin contact :: "'course \<Rightarrow> bool"
  assumes "obstacleOrigin hit \<and> contact hit"
    "obstacleOrigin miss \<and> \<not> contact miss"
  shows "(obstacleOrigin hit \<and> obstacleOrigin miss \<and> hit \<noteq> miss) \<and> \<not> (\<forall> x. obstacleOrigin x \<longrightarrow> contact x)"
  using assms by metis

end
