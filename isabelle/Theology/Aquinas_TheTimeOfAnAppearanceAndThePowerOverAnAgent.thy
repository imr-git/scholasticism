theory Aquinas_TheTimeOfAnAppearanceAndThePowerOverAnAgent
  imports Aquinas_BodilyDispositionJudgmentAndThePowerToRefuse
begin

lemma a_pattern_in_the_time_of_an_attack_cannot_discriminate_between_external_compulsion_and_an_agents_choice_of_time:
  fixes selected :: "'episode"
    and atPhase chosen compelled :: "'episode \<Rightarrow> bool"
  assumes "atPhase selected \<and> chosen selected"
    "\<forall> e. chosen e \<longrightarrow> \<not> compelled e"
  shows "(atPhase selected \<and> \<not> compelled selected) \<and> \<not> (\<forall> e. atPhase e \<longrightarrow> compelled e)"
  using assms by blast

lemma attendance_at_selected_times_does_not_show_that_the_time_has_power_over_the_one_who_attends:
  fixes event :: "'event"
    and scheduled answered compelled :: "'event \<Rightarrow> bool"
  assumes "scheduled event \<and> answered event"
    "\<not> compelled event"
  shows "(scheduled event \<and> answered event \<and> \<not> compelled event) \<and> \<not> (\<forall> x. scheduled x \<longrightarrow> answered x \<longrightarrow> compelled x)"
  using assms by blast

lemma greater_physical_power_supports_the_argument_from_lesser_objects_only_if_the_reported_responses_are_physical_effects:
  fixes token star :: "'item"
    and strength :: "'item \<Rightarrow> nat"
    and acknowledged compels :: "'item \<Rightarrow> bool"
  assumes "strength token < strength star"
    "acknowledged token \<and> \<not> compels token"
    "\<not> compels star"
  shows "(strength token < strength star \<and> acknowledged token \<and> \<not> compels star) \<and> \<not> (\<forall> x y. acknowledged x \<longrightarrow> strength x < strength y \<longrightarrow> compels y)"
  using assms by blast

lemma a_strict_order_requiring_the_agent_to_be_higher_than_the_patient_excludes_physical_rule_in_the_reverse_direction:
  fixes intellect star :: "'being"
    and rank :: "'being \<Rightarrow> nat"
    and actsOn :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "rank star < rank intellect"
    "\<forall> x y. actsOn x y \<longrightarrow> rank y < rank x"
  shows "\<not> actsOn star intellect \<and> star \<noteq> intellect"
  using assms by force

lemma the_accounts_of_reduction_to_stars_aerial_embodiment_and_separate_intellect_propose_different_routes_of_influence:
  fixes spirit imagined :: "'being"
    and bodily connected influenced :: "'being \<Rightarrow> bool"
  assumes "\<not> bodily spirit \<and> \<not> connected spirit"
    "connected imagined"
    "\<forall> x. influenced x \<longrightarrow> bodily x \<or> connected x"
  shows "(\<not> influenced spirit \<and> spirit \<noteq> imagined) \<and> \<not> (\<forall> x. influenced x)"
  using a_disembodied_intellect_lacks_the_organic_route_of_celestial_influence[where spirit=spirit and bodilySubject=bodily and unitedToBody=connected and affectedByStars=influenced, OF assms(1,3)] assms(1,2) by metis

lemma selecting_a_time_to_cast_blame_on_the_moon_is_distinct_from_the_proposed_medical_susceptibility_of_the_patient:
  fixes patient spirit :: "'agent"
    and susceptible choosesTime accusedMoon :: "'agent \<Rightarrow> bool"
  assumes "susceptible patient"
    "choosesTime spirit \<and> accusedMoon spirit"
    "\<not> susceptible spirit"
  shows "(susceptible patient \<and> choosesTime spirit \<and> patient \<noteq> spirit) \<and> \<not> (\<forall> a. accusedMoon a \<longrightarrow> susceptible a)"
  using assms by metis

lemma a_reason_for_choosing_an_occasion_and_the_aptitude_of_material_at_that_occasion_can_coexist_without_compulsion_of_the_agent:
  fixes chosen :: "'occasion"
    and deceptive apt selected compelled :: "'occasion \<Rightarrow> bool"
  assumes "deceptive chosen \<and> apt chosen"
    "\<forall> t. deceptive t \<or> apt t \<longrightarrow> selected t"
    "\<not> compelled chosen"
  shows "(selected chosen \<and> deceptive chosen \<and> apt chosen) \<and> \<not> (\<forall> t. selected t \<longrightarrow> compelled t)"
  using assms by blast

lemma the_sign_of_honor_can_be_wanted_under_its_meaning_without_being_food_for_a_body:
  fixes token food :: "'object"
    and desired honored nourishes :: "'object \<Rightarrow> bool"
  assumes "honored token \<and> \<not> nourishes token"
    "desired food \<and> nourishes food"
    "\<forall> x. honored x \<longrightarrow> desired x"
  shows "(desired token \<and> desired food \<and> token \<noteq> food) \<and> \<not> (\<forall> x. desired x \<longrightarrow> nourishes x)"
  using assms by metis

end
