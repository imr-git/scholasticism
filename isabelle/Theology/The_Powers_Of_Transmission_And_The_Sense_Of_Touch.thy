theory The_Powers_Of_Transmission_And_The_Sense_Of_Touch
  imports The_Will_As_Mover_And_Intellect_As_Proposer_Of_An_Object
begin

lemma priority_of_will_for_actual_fault_extends_to_the_powers_called_infected_only_if_every_such_priority_uses_the_same_relation:
  fixes will :: "'p"
    and firstForAction mostForTransmission :: "'p \<Rightarrow> bool"
  assumes "firstForAction will"
    "\<forall> p. firstForAction p \<longrightarrow> mostForTransmission p"
  shows "mostForTransmission will"
  using assms by blast

lemma will_can_take_precedence_for_personal_action_while_a_different_power_is_more_immediately_involved_in_transmission:
  fixes will organ :: "'p"
    and firstForAction remoteForTransmission closeForTransmission :: "'p \<Rightarrow> bool"
  assumes "firstForAction will \<and> remoteForTransmission will"
    "closeForTransmission organ"
    "\<forall> p. remoteForTransmission p \<longrightarrow> \<not> closeForTransmission p"
  shows "(firstForAction will \<and> closeForTransmission organ) \<and> \<not> (\<forall> p. firstForAction p \<longrightarrow> closeForTransmission p)"
  using assms by blast

lemma the_inability_of_a_vegetative_power_to_obey_reason_excludes_infection_only_under_a_rule_pertaining_to_personal_culpable_exercise:
  fixes generative :: "'p"
    and obeysReason infected :: "'p \<Rightarrow> bool"
  assumes "\<not> obeysReason generative"
    "\<forall> p. infected p \<longrightarrow> obeysReason p"
  shows "\<not> infected generative"
  using assms by blast

lemma a_power_serving_generation_can_have_a_role_in_transmission_even_if_it_cannot_be_commanded_in_the_way_required_for_an_actual_personal_fault:
  fixes power :: "'p"
    and servesOrigin obeysOwnWill transmissive actualSubject :: "'p \<Rightarrow> bool"
  assumes "servesOrigin power"
    "\<not> obeysOwnWill power"
    "\<forall> p. servesOrigin p \<longrightarrow> transmissive p"
    "\<forall> p. actualSubject p \<longrightarrow> obeysOwnWill p"
  shows "(transmissive power \<and> \<not> actualSubject power) \<and> \<not> (\<forall> p. transmissive p \<longrightarrow> actualSubject p)"
  using assms by blast

lemma sights_ability_to_reveal_more_differences_assigns_it_priority_only_if_the_inquiry_uses_the_cognitive_measure:
  fixes sight touch :: "'p"
    and distinguishesMore closerReason implicatedMore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "distinguishesMore sight touch"
    "\<forall> p q. distinguishesMore p q \<longrightarrow> closerReason p q"
    "\<forall> p q. closerReason p q \<longrightarrow> implicatedMore p q"
  shows "implicatedMore sight touch"
  using assms by blast

lemma a_seen_appearance_can_dispose_remotely_toward_a_pleasure_whose_immediate_completion_is_assigned_to_touch:
  fixes sight touch :: "'s"
    and presents completes remote :: "'s \<Rightarrow> bool"
  assumes "presents sight"
    "completes touch"
    "remote sight"
    "\<forall> s. remote s \<longrightarrow> \<not> completes s"
  shows "(presents sight \<and> completes touch \<and> sight \<noteq> touch) \<and> \<not> (\<forall> s. presents s \<longrightarrow> completes s)"
  using assms by metis

lemma the_unbidden_response_described_by_augustine_is_a_witness_to_incomplete_governance_and_does_not_itself_establish_personal_consent:
  fixes person :: "'p"
    and feels resists consents fullyGoverned :: "'p \<Rightarrow> bool"
  assumes "feels person"
    "resists person"
    "\<forall> p. resists p \<longrightarrow> \<not> consents p"
    "\<forall> p. feels p \<longrightarrow> resists p \<longrightarrow> \<not> fullyGoverned p"
  shows "(feels person \<and> \<not> consents person \<and> \<not> fullyGoverned person) \<and> \<not> (\<forall> p. feels p \<longrightarrow> consents p)"
  using assms by blast

lemma the_generating_power_the_appetite_and_touch_fall_under_a_common_description_through_three_different_roles_in_the_same_act:
  fixes generative appetite touch :: "'p"
    and participates transmits named :: "'p \<Rightarrow> bool"
  assumes "participates generative \<and> participates appetite \<and> participates touch"
    "\<forall> p. participates p \<longrightarrow> transmits p"
    "\<forall> p. transmits p \<longrightarrow> named p"
  shows "named generative \<and> named appetite \<and> named touch"
proof -
 have h: "\<And>p. participates p \<Longrightarrow> named p" by (rule transmissive_language_specially_designates_powers_of_generation[where participates=participates and transmits=transmits and speciallyNamed=named]; use assms(2,3) in blast)
 from h assms(1) show ?thesis by blast
qed

end
