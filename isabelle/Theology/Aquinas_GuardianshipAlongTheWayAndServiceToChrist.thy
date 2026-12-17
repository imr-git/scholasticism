theory Aquinas_GuardianshipAlongTheWayAndServiceToChrist
  imports Aquinas_TheReachOfAGuardiansOfficeAndTheRankOfItsHolder
begin

lemma christs_humanity_and_superiority_to_all_angels_test_the_claim_that_every_human_has_a_superior_angel:
  fixes christ :: "'person"
    and human angel :: "'person \<Rightarrow> bool"
    and guards above :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "human christ"
    "\<forall> a. angel a \<longrightarrow> \<not> above a christ"
    "\<forall> a p. guards a p \<longrightarrow> above a p"
  shows "\<not> (\<exists> a. angel a \<and> guards a christ) \<and> \<not> (\<forall> p. human p \<longrightarrow> (\<exists> a. angel a \<and> guards a p))"
  using assms by blast

lemma the_inference_from_adams_original_order_to_absence_of_danger_needs_every_threat_to_arise_within_him:
  fixes serpent :: "'threat"
    and inward threatens :: "'threat \<Rightarrow> bool"
  assumes "\<forall> e. inward e \<longrightarrow> \<not> threatens e"
    "threatens serpent"
  shows "(\<exists> e. threatens e \<and> \<not> inward e) \<and> \<not> (\<forall> e. threatens e \<longrightarrow> inward e)"
  using assms by blast

lemma failure_of_salvation_right_intention_or_immunity_from_temptation_refutes_only_the_corresponding_guarantees:
  fixes lost unbeliever adversary :: "'person"
    and outwardGood saved rightIntention freeOfSatan :: "'person \<Rightarrow> bool"
  assumes "\<not> saved lost"
    "outwardGood unbeliever \<and> \<not> rightIntention unbeliever"
    "\<not> freeOfSatan adversary"
  shows "\<not> (\<forall> p. saved p) \<and> \<not> (\<forall> p. outwardGood p \<longrightarrow> rightIntention p) \<and> \<not> (\<forall> p. freeOfSatan p)"
  using assms by blast

lemma a_commission_to_each_soul_reaches_a_nonbeliever_as_soon_as_the_nonbeliever_is_included_among_those_souls:
  fixes unbeliever :: "'person"
    and humanSoul believes :: "'person \<Rightarrow> bool"
    and charged :: "'agent \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "humanSoul unbeliever"
    "\<not> believes unbeliever"
    "\<forall> p. humanSoul p \<longrightarrow> (\<exists> a. charged a p)"
  shows "(\<exists> a. charged a unbeliever) \<and> \<not> (\<forall> a p. charged a p \<longrightarrow> believes p)"
  using assms by blast

lemma the_office_that_accompanies_a_journey_ceases_at_arrival_while_the_relation_to_a_fellow_ruler_can_begin_there:
  fixes pilgrim blessed lost :: "'state"
    and danger onWay guarded fellowRuler punished :: "'state \<Rightarrow> bool"
  assumes "onWay pilgrim"
    "\<forall> x. onWay x \<longrightarrow> danger x"
    "\<forall> x. onWay x \<longrightarrow> danger x \<longrightarrow> guarded x"
    "\<not> onWay blessed \<and> \<not> onWay lost"
    "\<forall> x. guarded x \<longrightarrow> onWay x"
    "fellowRuler blessed \<and> punished lost"
  shows "guarded pilgrim \<and> (fellowRuler blessed \<and> \<not> guarded blessed) \<and> (punished lost \<and> \<not> guarded lost)"
  using the_guardians_office_is_ordered_to_the_wayfarers_journey[where pilgrim=pilgrim and arrived=blessed and inDanger=danger and onWay=onWay and hasWayfaringGuard=guarded] assms by blast

lemma the_ministers_who_serve_christ_in_his_passible_condition_need_not_be_superior_to_him_as_guardians:
  fixes christ envoy :: "'person"
    and sees passible ledByWord :: "'person \<Rightarrow> bool"
    and serves superiorGuard :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "sees christ \<and> passible christ"
    "ledByWord christ"
    "\<forall> p. ledByWord p \<longrightarrow> (\<forall> a. \<not> superiorGuard a p)"
    "serves envoy christ"
  shows "(sees christ \<and> passible christ \<and> serves envoy christ) \<and> \<not> (\<exists> a. superiorGuard a christ) \<and> \<not> (\<forall> a p. serves a p \<longrightarrow> superiorGuard a p)"
  using assms by blast

lemma protection_against_an_external_ambush_has_an_object_even_when_inward_disorder_is_absent:
  fixes adam :: "'person"
    and internallyOrdered internalThreat ambushed needsGuard :: "'person \<Rightarrow> bool"
  assumes "internallyOrdered adam"
    "\<forall> p. internallyOrdered p \<longrightarrow> \<not> internalThreat p"
    "ambushed adam"
    "\<forall> p. ambushed p \<longrightarrow> needsGuard p"
  shows "(\<not> internalThreat adam \<and> needsGuard adam) \<and> \<not> (\<forall> p. needsGuard p \<longrightarrow> internalThreat p)"
  using assms by blast

lemma preventing_one_of_the_harms_an_agent_intends_is_an_effect_of_guardianship_even_if_another_harm_occurs:
  fixes blocked realized :: "'act"
    and intended occurs restrained :: "'act \<Rightarrow> bool"
  assumes "intended blocked \<and> restrained blocked"
    "\<forall> e. restrained e \<longrightarrow> \<not> occurs e"
    "intended realized \<and> occurs realized"
  shows "(\<exists> e. intended e \<and> \<not> occurs e) \<and> (\<exists> e. intended e \<and> occurs e) \<and> blocked \<noteq> realized"
  using assms by metis

end
