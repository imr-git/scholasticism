theory Aquinas_TheActionOfOneBodyUponAnother
  imports Aquinas_TheDurationOfARespiteAfterResistance
begin

lemma excluding_bodies_from_an_enumeration_of_voluntary_efficient_causes_does_not_by_itself_exclude_bodily_agency_in_a_further_sense:
  fixes body :: "'agent"
    and voluntary subordinate enumerated :: "'agent \<Rightarrow> bool"
  assumes "\<forall> a. enumerated a \<longrightarrow> voluntary a"
    "subordinate body \<and> \<not> voluntary body"
  shows "(subordinate body \<and> \<not> enumerated body) \<and> \<not> (\<forall> a. subordinate a \<longrightarrow> enumerated a)"
  using assms by blast

lemma the_nonexistence_of_a_lower_kind_excludes_action_only_if_every_action_requires_a_patient_of_a_lower_kind:
  fixes body :: "'being"
    and kind :: "'being \<Rightarrow> 'kind"
    and below :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and changes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "\<forall> k. \<not> below k (kind body)"
    "\<forall> x y. changes x y \<longrightarrow> below (kind y) (kind x)"
  shows "\<not> (\<exists> y. changes body y)"
  using assms by blast

lemma an_observation_that_the_larger_body_is_harder_to_move_does_not_show_the_absence_of_a_power_to_heat_another_body:
  fixes small large :: "'body"
    and size resistance :: "'body \<Rightarrow> nat"
    and heats :: "'body \<Rightarrow> bool"
  assumes "size small < size large"
    "resistance small < resistance large"
    "heats large"
  shows "(size small < size large \<and> resistance small < resistance large \<and> heats large) \<and> \<not> (\<forall> x. resistance small < resistance x \<longrightarrow> \<not> heats x)"
  using assms by blast

lemma a_decreasing_series_of_positive_powers_can_still_have_a_positive_last_member:
  fixes nearer farther :: "nat"
  assumes "farther < nearer"
    "0 < farther"
  shows "(0 < nearer \<and> farther \<noteq> nearer) \<and> \<not> (\<forall> n. n < nearer \<longrightarrow> n = 0)"
  using assms by auto

lemma an_accidents_inherence_in_one_subject_and_its_instrumental_effect_on_another_are_logically_different_relations:
  fixes source target :: "'subject"
    and heat :: "'quality"
    and inheres affects :: "'quality \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes "source \<noteq> target"
    "inheres heat source"
    "\<forall> x y. inheres heat x \<longrightarrow> inheres heat y \<longrightarrow> x = y"
    "affects heat target"
  shows "(affects heat target \<and> \<not> inheres heat target) \<and> \<not> (\<forall> x. affects heat x \<longrightarrow> inheres heat x)"
  using assms by metis

lemma fire_can_manifest_its_power_in_receptive_material_without_affecting_every_material_present:
  fixes kindling resistant :: "'material"
    and receptive manifests :: "'material \<Rightarrow> bool"
  assumes "receptive kindling"
    "\<forall> m. receptive m \<longrightarrow> manifests m"
    "\<not> manifests resistant"
  shows "(\<exists> m. manifests m) \<and> \<not> (\<forall> m. manifests m) \<and> kindling \<noteq> resistant"
  using assms by metis

lemma particular_fire_can_heat_a_particular_recipient_without_being_the_cause_of_every_ignition:
  fixes fire fuel distant :: "'body"
    and heat :: "'form"
    and actual potential :: "'body \<Rightarrow> 'form \<Rightarrow> bool"
    and acts :: "'body \<Rightarrow> 'body \<Rightarrow> 'form \<Rightarrow> bool"
    and joined :: "'body \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "actual fire heat"
    "potential fuel heat"
    "joined fire fuel"
    "\<forall> x y f. actual x f \<longrightarrow> potential y f \<longrightarrow> joined x y \<longrightarrow> acts x y f"
    "\<not> acts fire distant heat"
  shows "(acts fire fuel heat \<and> fuel \<noteq> distant) \<and> \<not> (\<forall> x. acts fire x heat)"
  using the_reduction_of_bodily_potency_uses_an_actual_bodily_agent[where fire=fire and fuel=fuel and heat=heat and actual=actual and potential=potential and actsOn=acts and suitablyJoined=joined, OF assms(1-4)] assms(5) by metis

lemma avicebrons_comparison_with_a_shadow_requires_some_transmission_of_likeness_even_where_quantity_limits_penetration:
  fixes shadedBody luminous :: "'item"
    and corporeal :: "'item \<Rightarrow> bool"
    and communicates :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
    and reachesAll :: "'item \<Rightarrow> bool"
  assumes "corporeal shadedBody"
    "communicates shadedBody luminous"
    "\<not> reachesAll shadedBody"
  shows "(\<exists> x y. corporeal x \<and> communicates x y \<and> \<not> reachesAll x) \<and> \<not> (\<forall> x y. corporeal x \<longrightarrow> communicates x y \<longrightarrow> reachesAll x)"
  using assms by blast

lemma allowing_the_bodily_preparation_of_matter_gives_a_distinct_position_between_complete_inactivity_and_substantial_agency:
  fixes strict middle substantial :: "'account"
    and prepares givesForm :: "'account \<Rightarrow> bool"
  assumes "\<not> prepares strict \<and> \<not> givesForm strict"
    "prepares middle \<and> \<not> givesForm middle"
    "givesForm substantial"
  shows "(strict \<noteq> middle \<and> middle \<noteq> substantial \<and> strict \<noteq> substantial) \<and> \<not> (\<forall> x. \<not> givesForm x \<longrightarrow> \<not> prepares x)"
  using assms by metis

lemma the_atom_efflux_explanation_conflicts_with_an_action_leaving_the_agent_undiminished_if_every_emission_subtracts_some_amount:
  fixes action :: "'event"
    and before after :: "'event \<Rightarrow> nat"
    and affects emits :: "'event \<Rightarrow> bool"
  assumes "affects action \<and> before action = after action"
    "\<forall> e. emits e \<longrightarrow> after e < before e"
  shows "(affects action \<and> \<not> emits action) \<and> \<not> (\<forall> e. affects e \<longrightarrow> emits e)"
  using assms by force

lemma the_absence_of_a_nature_below_the_bodily_order_leaves_room_for_a_patient_of_the_same_order:
  fixes fire fuel :: "'body"
    and bodily :: "'level"
    and heat :: "'form"
    and level :: "'body \<Rightarrow> 'level"
    and actual potential :: "'body \<Rightarrow> 'form \<Rightarrow> bool"
    and changes :: "'body \<Rightarrow> 'body \<Rightarrow> bool"
  assumes "level fire = bodily \<and> level fuel = bodily"
    "actual fire heat \<and> potential fuel heat"
    "\<forall> x y. actual x heat \<longrightarrow> potential y heat \<longrightarrow> changes x y"
  shows "(changes fire fuel \<and> level fire = level fuel) \<and> \<not> (\<forall> x y. changes x y \<longrightarrow> level x \<noteq> level y)"
  using assms by metis

lemma the_passive_extreme_supplied_by_pure_matter_is_distinct_from_a_body_in_which_form_is_actual:
  fixes matter body :: "'being"
    and receptivePower actualForm acts suffers :: "'being \<Rightarrow> bool"
  assumes "\<not> actualForm matter"
    "actualForm body \<and> receptivePower body"
    "\<forall> x. actualForm x \<longrightarrow> acts x"
    "\<forall> x. receptivePower x \<longrightarrow> suffers x"
  shows "(acts body \<and> suffers body \<and> body \<noteq> matter) \<and> \<not> (\<forall> x. suffers x \<longrightarrow> \<not> acts x)"
  using assms by metis

lemma a_particular_actualization_and_a_local_displacement_supply_two_tests_of_the_proposed_argument_from_weight:
  fixes warming :: "'change"
    and becomesActual movedInPlace bodilyAction :: "'change \<Rightarrow> bool"
  assumes "becomesActual warming \<and> \<not> movedInPlace warming"
    "\<forall> e. becomesActual e \<longrightarrow> bodilyAction e"
  shows "(bodilyAction warming \<and> \<not> movedInPlace warming) \<and> \<not> (\<forall> e. bodilyAction e \<longrightarrow> movedInPlace e)"
  using assms by blast

lemma what_has_an_actual_form_shares_a_basis_for_action_that_is_absent_from_pure_potency:
  fixes body matter :: "'being"
    and hasForm active :: "'being \<Rightarrow> bool"
  assumes "hasForm body \<and> active body"
    "\<not> hasForm matter"
    "\<forall> x. active x \<longrightarrow> hasForm x"
  shows "(active body \<and> \<not> active matter \<and> body \<noteq> matter) \<and> \<not> (\<forall> x. \<not> active x)"
  using assms by metis

lemma a_quality_can_produce_a_distinct_instance_in_a_second_body_without_migrating_as_the_same_accident:
  fixes sourceHeat acquiredHeat :: "'quality"
    and fire fuel :: "'body"
    and bearer :: "'quality \<Rightarrow> 'body"
    and produces sameKind :: "'quality \<Rightarrow> 'quality \<Rightarrow> bool"
  assumes "bearer sourceHeat = fire \<and> bearer acquiredHeat = fuel"
    "fire \<noteq> fuel"
    "produces sourceHeat acquiredHeat \<and> sameKind sourceHeat acquiredHeat"
  shows "(produces sourceHeat acquiredHeat \<and> sameKind sourceHeat acquiredHeat \<and> sourceHeat \<noteq> acquiredHeat) \<and> \<not> (\<forall> x y. produces x y \<longrightarrow> sameKind x y \<longrightarrow> x = y)"
  using assms by metis

end
