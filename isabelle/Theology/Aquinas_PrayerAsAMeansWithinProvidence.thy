theory Aquinas_PrayerAsAMeansWithinProvidence
  imports Aquinas_NumberMembershipAndTheMeasureOfTheWhole
begin

lemma no_temporal_prayer_can_be_a_prior_cause_of_the_eternal_preordination:
  fixes prayer plan :: "'kind"
    and temporal eternal :: "'kind \<Rightarrow> bool"
    and prior bringsAbout :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "temporal prayer"
    "eternal plan"
    "\<forall> x y. bringsAbout x y \<longrightarrow> prior x y"
    "\<forall> x y. temporal x \<longrightarrow> eternal y \<longrightarrow> \<not> prior x y"
  shows "\<not> bringsAbout prayer plan"
  using assms by auto

lemma defect_supplying_assistance_and_counsel_are_excluded_on_different_grounds:
  fixes god :: "'kind"
    and assisted counseled lacksPower lacksKnowledge :: "'kind \<Rightarrow> bool"
  assumes "\<not> lacksPower god"
    "\<not> lacksKnowledge god"
    "\<forall> x. assisted x \<longrightarrow> lacksPower x"
    "\<forall> x. counseled x \<longrightarrow> lacksKnowledge x"
  shows "\<not> assisted god \<and> \<not> counseled god"
  using assms by auto

lemma absence_of_obstruction_excludes_help_only_when_help_and_obstructibility_have_the_same_domain:
  fixes plan :: "'kind"
    and helps hinders :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x d. helps x d \<longrightarrow> (\<exists> y. hinders y d)"
    "\<forall> y. \<not> hinders y plan"
  shows "\<not> (\<exists> x. helps x plan)"
  using assms by auto

lemma isaacs_intercession_precedes_the_conception_through_which_jacob_is_born:
  fixes isaacsPrayer conception birth :: "'kind"
    and answeredBy leadsTo necessaryForJacob :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and finalEnd :: "'kind"
  assumes "answeredBy isaacsPrayer conception"
    "leadsTo conception birth"
    "necessaryForJacob birth finalEnd"
  shows "\<exists> x y. answeredBy isaacsPrayer x \<and> leadsTo x y \<and> necessaryForJacob y finalEnd"
  using assms by auto

lemma an_unchanging_ordination_can_include_an_appointed_act_that_no_actual_attainment_omits:
  fixes person :: "'person"
    and prayer :: "'kind"
    and predestined attains :: "'person \<Rightarrow> bool"
    and prescribed performed :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and canRevise :: "'kind \<Rightarrow> bool"
  assumes "predestined person"
    "prescribed prayer person"
    "\<forall> x. predestined x \<longrightarrow> attains x"
    "\<forall> f x. prescribed f x \<longrightarrow> attains x \<longrightarrow> performed f x"
    "\<not> canRevise prayer"
  shows "(attains person \<and> performed prayer person) \<and> \<not> canRevise prayer"
  using prayer_as_a_secondary_cause_in_the_plan[where predestined=predestined and attains=attains and prescribed=prescribed and performed=performed and prayer=prayer, OF assms(3,4)] assms(1,2,5) by blast

lemma an_admonition_to_make_the_calling_firm_can_enjoin_an_effectual_act_without_making_the_eternal_choice_revisable:
  fixes practice :: "'kind"
    and enjoined appointed aidsPerseverance originatesDecree :: "'kind \<Rightarrow> bool"
  assumes "enjoined practice"
    "\<forall> p. enjoined p \<longrightarrow> appointed p"
    "\<forall> p. appointed p \<longrightarrow> aidsPerseverance p"
    "\<forall> p. enjoined p \<longrightarrow> \<not> originatesDecree p"
  shows "aidsPerseverance practice \<and> \<not> originatesDecree practice"
  using assms by auto

lemma excluding_prayer_from_the_origin_of_the_plan_is_compatible_with_a_temporal_effect_of_that_prayer:
  fixes prayer plan gift :: "'kind"
    and temporal eternal :: "'kind \<Rightarrow> bool"
    and prior produces answeredBy :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "temporal prayer"
    "eternal plan"
    "\<forall> x y. produces x y \<longrightarrow> prior x y"
    "\<forall> x y. temporal x \<longrightarrow> eternal y \<longrightarrow> \<not> prior x y"
    "answeredBy prayer gift"
  shows "answeredBy prayer gift \<and> \<not> (\<forall> p g. answeredBy p g \<longrightarrow> produces p plan)"
  using no_temporal_prayer_can_be_a_prior_cause_of_the_eternal_preordination[where prayer=prayer and plan=plan and temporal=temporal and eternal=eternal and prior=prior and bringsAbout=produces, OF assms(1-4)] assms(5) by blast

lemma a_created_minister_can_execute_a_work_within_divine_design_without_supplying_deficient_power:
  fixes isWork inPlan :: "'person \<Rightarrow> bool"
    and granted executes suppliesDefect :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> e. isWork e \<longrightarrow> inPlan e"
    "\<exists> c e. isWork e \<and> granted c e"
    "\<forall> c e. granted c e \<longrightarrow> executes c e"
    "\<forall> c e. \<not> suppliesDefect c e"
  shows "\<exists> e c. inPlan e \<and> executes c e \<and> \<not> suppliesDefect c e"
  using direct_design_and_created_execution_have_a_common_witness_in_the_same_effect[where isEffect=isWork and inPlan=inPlan and granted=granted and achieves=executes, OF assms(1-3)] assms(4) by blast

lemma a_secondary_cause_can_help_realize_the_order_while_no_secondary_cause_can_frustrate_the_whole:
  fixes agent :: "'person"
    and work :: "'kind"
    and appointed produces :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and inPlan :: "'kind \<Rightarrow> bool"
    and frustrates :: "'person \<Rightarrow> bool"
  assumes "appointed agent work"
    "\<forall> c e. appointed c e \<longrightarrow> produces c e"
    "\<forall> c e. produces c e \<longrightarrow> inPlan e"
    "\<forall> c. frustrates c \<longrightarrow> (\<exists> e. produces c e \<and> \<not> inPlan e)"
  shows "(produces agent work \<and> inPlan work) \<and> \<not> (\<exists> c. frustrates c)"
  using assms by auto

end
