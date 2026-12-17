theory Aquinas_ContactDesireAndTheTimeOfBodilyMovement
  imports Aquinas_TheFormInMatterAndThePowerToDetermineIt
begin

lemma the_exclusion_of_touch_from_the_divine_names_excludes_immediate_motion_only_under_a_geometrical_contact_rule:
  fixes god :: "'being"
    and directlyMoves geometricallyTouches :: "'being \<Rightarrow> bool"
  assumes "\<not> geometricallyTouches god"
    "\<forall> x. directlyMoves x \<longrightarrow> geometricallyTouches x"
  shows "\<not> directlyMoves god"
  using assms by blast

lemma the_body_requires_intellectual_apprehension_only_if_it_must_itself_know_each_end_for_which_it_is_moved:
  fixes mover body :: "'being"
    and knowsEnd bringsAbout :: "'being \<Rightarrow> bool"
    and directed :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "knowsEnd mover \<and> \<not> knowsEnd body"
    "\<forall> a b. directed a b \<longrightarrow> knowsEnd a \<longrightarrow> bringsAbout b"
    "directed mover body"
  shows "(bringsAbout body \<and> \<not> knowsEnd body) \<and> mover \<noteq> body"
  using assms by metis

lemma instantaneous_bodily_transition_would_identify_two_incompatible_endpoint_states_if_they_occupied_the_same_time:
  fixes start finish :: "'stage"
    and position :: "'stage \<Rightarrow> 'place"
  assumes "position start \<noteq> position finish"
  shows "start \<noteq> finish \<and> \<not> (start = finish \<and> position start \<noteq> position finish)"
  using assms by auto

lemma the_gathering_of_waters_supplies_a_change_of_place_in_a_creature_whose_substance_persists:
  fixes before afterward :: "'stage"
    and subject place :: "'stage \<Rightarrow> 'thing"
    and divineWork :: "'stage \<Rightarrow> bool"
  assumes "subject before = subject afterward"
    "place before \<noteq> place afterward"
    "divineWork afterward"
  shows "(subject before = subject afterward \<and> before \<noteq> afterward) \<and> divineWork afterward \<and> \<not> (\<forall> x y. subject x = subject y \<longrightarrow> place x = place y)"
  using a_change_only_of_location_does_not_require_making_a_new_substance_under_the_bodily_reading[where before=before and after=afterward and subject=subject and place=place, OF assms(1,2)] assms(3) by blast

lemma the_ability_to_impress_form_reaches_both_movement_toward_the_form_and_movement_following_its_acquisition:
  fixes god :: "'agent"
    and body :: "'body"
    and canGive canDispose canMove :: "'agent \<Rightarrow> 'body \<Rightarrow> bool"
    and prepares follows feasible :: "'motion \<Rightarrow> bool"
  assumes "canGive god body"
    "\<forall> a b. canGive a b \<longrightarrow> canDispose a b"
    "\<forall> a b. canGive a b \<longrightarrow> canMove a b"
    "\<forall> m. prepares m \<or> follows m"
    "\<forall> m. prepares m \<longrightarrow> canDispose god body \<longrightarrow> feasible m"
    "\<forall> m. follows m \<longrightarrow> canMove god body \<longrightarrow> feasible m"
  shows "(canDispose god body \<and> canMove god body) \<and> (\<forall> m. feasible m)"
  using giving_form_includes_disposing_for_and_following_upon_form[where god=god and body=body and canGiveForm=canGive and canDispose=canDispose and canMoveAccordingToForm=canMove, OF assms(1,2,3)] assms by blast

lemma moving_a_creature_can_constitute_contact_by_power_without_geometrical_contact_or_a_reciprocal_action_of_the_creature_on_god:
  fixes creature :: "'being"
    and moved effective geometrical actsBack :: "'being \<Rightarrow> bool"
  assumes "moved creature"
    "\<forall> p. moved p \<longrightarrow> effective p"
    "\<not> geometrical creature"
    "\<not> actsBack creature"
  shows "(effective creature \<and> \<not> geometrical creature \<and> \<not> actsBack creature) \<and> \<not> (\<forall> p. effective p \<longrightarrow> geometrical p)"
  using contact_by_a_power_moving_a_body_does_not_require_the_mover_to_share_its_dimensions[where organ=creature and moves=moved and effective=effective and geometric=geometrical, OF assms(1,2,3)] assms(4) by blast

lemma an_end_known_and_desired_by_the_governing_agent_does_not_require_the_moved_body_to_know_that_end:
  fixes god body :: "'being"
    and good :: "'goal"
    and knows wills movesFor :: "'being \<Rightarrow> 'goal \<Rightarrow> bool"
  assumes "knows god good \<and> wills god good"
    "\<not> knows body good"
    "\<forall> e. knows god e \<longrightarrow> wills god e \<longrightarrow> movesFor body e"
  shows "(movesFor body good \<and> knows god good) \<and> \<not> (\<forall> b e. movesFor b e \<longrightarrow> knows b e)"
  using assms by blast

lemma the_reduction_against_infinite_power_in_a_magnitude_does_not_place_an_incorporeal_intelligent_agent_under_its_speed_rule:
  fixes first :: "'agent"
    and inMagnitude unboundedPower :: "'agent \<Rightarrow> bool"
    and comparisonSpeed :: "'agent \<Rightarrow> nat"
  assumes "unboundedPower first"
    "\<forall> a. inMagnitude a \<longrightarrow> unboundedPower a \<longrightarrow> (\<forall> n. n \<le> comparisonSpeed a)"
  shows "\<not> inMagnitude first \<and> \<not> (\<exists> v :: nat. \<forall> n. n \<le> v)"
  proof -
  have noBound: "\<forall>v::nat. \<not> (\<forall>n. n \<le> v)" by (metis not_less_eq_eq order_refl)
  with assms show ?thesis by blast
qed

end
