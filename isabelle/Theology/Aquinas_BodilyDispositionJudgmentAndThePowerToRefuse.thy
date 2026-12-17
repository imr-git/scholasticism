theory Aquinas_BodilyDispositionJudgmentAndThePowerToRefuse
  imports Aquinas_TheSunAsCauseAndTheConfigurationAsSign
begin

lemma a_power_exercised_by_a_principal_agent_need_not_be_exercised_through_every_instrument_of_that_agent:
  fixes motion illumination :: "'work"
    and doneByMover viaBody :: "'work \<Rightarrow> bool"
  assumes "doneByMover motion \<and> doneByMover illumination"
    "viaBody motion \<and> \<not> viaBody illumination"
  shows "(doneByMover illumination \<and> \<not> viaBody illumination \<and> illumination \<noteq> motion) \<and> \<not> (\<forall> w. doneByMover w \<longrightarrow> viaBody w)"
  using assms by metis

lemma a_uniform_principle_of_diverse_acts_need_not_be_a_bodys_uniform_motion:
  fixes orbit intellect :: "'principle"
    and uniform governsChoices :: "'principle \<Rightarrow> bool"
  assumes "uniform orbit \<and> uniform intellect"
    "governsChoices intellect \<and> \<not> governsChoices orbit"
  shows "(\<exists> x. uniform x \<and> governsChoices x) \<and> intellect \<noteq> orbit \<and> \<not> (\<forall> x. uniform x \<longrightarrow> governsChoices x)"
  using assms by metis

lemma some_successful_predictions_of_public_events_cannot_by_themselves_demonstrate_the_direct_determination_of_every_choice:
  fixes war :: "'event"
    and predicted occurred directNecessity :: "'event \<Rightarrow> bool"
  assumes "predicted war \<and> occurred war"
    "\<not> directNecessity war"
  shows "(predicted war \<and> occurred war \<and> \<not> directNecessity war) \<and> \<not> (\<forall> e. predicted e \<longrightarrow> occurred e \<longrightarrow> directNecessity e)"
  using assms by blast

lemma the_point_of_deliberation_and_the_attribution_of_praise_supply_johns_objection_to_an_all_necessitating_celestial_rule:
  fixes choice :: "'act"
    and responsible deliberated necessitated :: "'act \<Rightarrow> bool"
  assumes "responsible choice \<and> deliberated choice"
    "\<forall> x. necessitated x \<longrightarrow> \<not> responsible x"
  shows "(deliberated choice \<and> \<not> necessitated choice) \<and> \<not> (\<forall> x. necessitated x)"
  using assms by blast

lemma an_obstructed_organ_can_hinder_judgment_while_an_actually_stirred_passion_leaves_the_choice_open:
  fixes impairment choice :: "'episode"
    and imageryUnavailable judgmentWorks stirred resists follows :: "'episode \<Rightarrow> bool"
  assumes "imageryUnavailable impairment"
    "\<forall> e. imageryUnavailable e \<longrightarrow> \<not> judgmentWorks e"
    "stirred choice"
    "resists choice"
    "\<forall> e. resists e \<longrightarrow> \<not> follows e"
  shows "(imageryUnavailable impairment \<and> \<not> judgmentWorks impairment) \<and> (stirred choice \<and> \<not> follows choice) \<and> \<not> (\<forall> e. stirred e \<longrightarrow> follows e)"
  using a_stirred_passion_can_be_resisted_by_the_human_will[where impulse=choice and stirred=stirred and resists=resists and obeys=follows, OF assms(3-5)] assms(1,2) by blast

lemma the_spiritual_movers_direct_illumination_and_its_bodily_instrument_do_not_force_the_will_to_accept_what_is_proposed:
  fixes offered :: "'episode"
    and illuminated understands assents :: "'episode \<Rightarrow> bool"
  assumes "illuminated offered"
    "\<forall> e. illuminated e \<longrightarrow> understands e"
    "\<not> assents offered"
  shows "(understands offered \<and> \<not> assents offered) \<and> \<not> (\<forall> e. illuminated e \<longrightarrow> assents e)"
  using assms by blast

lemma two_varieties_of_effect_can_be_referred_to_their_own_uniform_principles_without_reducing_all_of_them_to_celestial_motion:
  fixes motion choice :: "'event"
    and sky divine :: "'principle"
    and under :: "'event \<Rightarrow> 'principle \<Rightarrow> bool"
  assumes "under motion sky"
    "under choice divine \<and> \<not> under choice sky"
  shows "(under motion sky \<and> under choice divine \<and> divine \<noteq> sky) \<and> \<not> (\<forall> e. under e divine \<longrightarrow> under e sky)"
  using assms by metis

lemma a_majority_that_follows_a_shared_inclination_leaves_room_for_a_particular_person_who_resists_it:
  fixes wise :: "'person"
    and inclined assents resists :: "'person \<Rightarrow> bool"
    and compliantCount resistingCount :: "nat"
  assumes "resistingCount < compliantCount"
    "inclined wise"
    "resists wise"
    "\<forall> x. resists x \<longrightarrow> \<not> assents x"
  shows "(resistingCount < compliantCount \<and> inclined wise \<and> \<not> assents wise) \<and> \<not> (\<forall> x. inclined x \<longrightarrow> assents x)"
  using bodily_influence_on_passion_cannot_determine_every_choice[where episode=wise and passionPresent=inclined and assents=assents and resists=resists, OF assms(2-4)] assms by blast

end
