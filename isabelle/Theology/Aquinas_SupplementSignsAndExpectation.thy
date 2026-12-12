theory Aquinas_SupplementSignsAndExpectation
  imports Aquinas_SupplementExpressAndInterpretativePrayer
begin

lemma the_existence_of_a_sign_does_not_preclude_some_people_feeling_secure_if_they_disregard_it:
  fixes secure fearful :: "'e"
    and aware alarmed :: "'e \<Rightarrow> bool"
  assumes "(aware secure \<and> \<not> alarmed secure) \<and> (aware fearful \<and> alarmed fearful)"
  shows "((\<exists> p. aware p \<and> \<not> alarmed p)) \<and> ((\<exists> p. aware p \<and> alarmed p))"
  using assms by blast

lemma warning_of_an_event_does_not_disclose_its_date_if_multiple_dates_fit_the_warning:
  fixes one other sign :: "'e"
    and fits :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "one \<noteq> other"
      "fits sign one \<and> fits sign other"
  shows "\<not> ((\<forall> d e. fits sign d \<longrightarrow> fits sign e \<longrightarrow> d = e))"
  using assms by blast

lemma the_first_and_second_advents_can_reverse_the_relative_publicity_of_the_event_and_knowledge_of_its_time:
  fixes first second :: "'e"
    and publicAppearance timeForeknown :: "'e \<Rightarrow> bool"
  assumes "\<not> publicAppearance first \<and> timeForeknown first"
      "publicAppearance second \<and> \<not> timeForeknown second"
  shows "\<not> ((\<forall> e. publicAppearance e \<longrightarrow> timeForeknown e)) \<and> \<not> ((\<forall> e. timeForeknown e \<longrightarrow> publicAppearance e))"
  using assms by blast

lemma lukes_foretelling_of_signs_supplies_an_existential_claim_without_identifying_every_sign_with_one_of_the_listed_days:
  fixes celestialSign :: "'e"
    and foretoldByLuke :: "'e \<Rightarrow> bool"
  assumes "foretoldByLuke celestialSign"
  shows "(\<exists> s. foretoldByLuke s)"
  using assms by blast

datatype sign_in_reported_list = HighSeas | LowSeas | SeasRestored | SeaCreatures | BirdsInFields | FieryStreams | StellarTails | GreatEarthquake | FourfoldStones | PlantsDew | HillsAndBuildings | LandAnimals | GravesOpen | RestlessPeople | DeathAndResurrection
definition fifteen_reported_signs :: "sign_in_reported_list list" where
 "fifteen_reported_signs = [HighSeas,LowSeas,SeasRestored,SeaCreatures,BirdsInFields,FieryStreams,StellarTails,GreatEarthquake,FourfoldStones,PlantsDew,HillsAndBuildings,LandAnimals,GravesOpen,RestlessPeople,DeathAndResurrection]"
lemma the_fifteen_reported_signs_form_an_ordered_list_without_an_assertion_that_any_day_will_occur:
 "length fifteen_reported_signs = 15 \<and> fifteen_reported_signs ! 0 = HighSeas \<and> fifteen_reported_signs ! 12 = GravesOpen \<and> fifteen_reported_signs ! 14 = DeathAndResurrection"
 by (simp add: fifteen_reported_signs_def numeral_eq_Suc)

lemma a_warning_interpretable_in_several_historical_settings_does_not_supply_a_unique_date_for_final_judgment:
  fixes sign earlier later :: "'e"
    and fits :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and warns :: "'e \<Rightarrow> bool"
  assumes "warns sign"
      "fits sign earlier \<and> fits sign later"
      "earlier \<noteq> later"
  shows "warns sign \<and> \<not> ((\<forall> x y. fits sign x \<longrightarrow> fits sign y \<longrightarrow> x = y))"
  using assms by blast

lemma security_before_the_first_warning_and_fear_during_the_final_period_can_coexist_in_sequence:
  fixes earlier later :: "'e"
    and feelsSecure alarmed :: "'e \<Rightarrow> bool"
  assumes "feelsSecure earlier \<and> \<not> alarmed earlier"
      "alarmed later"
  shows "earlier \<noteq> later \<and> feelsSecure earlier"
  using assms by auto

lemma public_manifestation_is_compatible_with_a_hidden_date_and_a_hidden_appearance_with_prior_prophetic_notice:
  fixes incarnation advent :: "'e"
    and publiclyManifest foretoldTime :: "'e \<Rightarrow> bool"
  assumes "\<not> publiclyManifest incarnation \<and> foretoldTime incarnation"
      "publiclyManifest advent \<and> \<not> foretoldTime advent"
  shows "((\<exists> e. \<not> publiclyManifest e \<and> foretoldTime e)) \<and> ((\<exists> e. publiclyManifest e \<and> \<not> foretoldTime e))"
  using assms by blast

lemma a_true_earlier_darkening_would_not_require_loss_of_light_at_the_moment_of_renewal:
  fixes prior arrival :: "'e"
    and deprivedOfLight :: "'e \<Rightarrow> bool"
  assumes "deprivedOfLight prior"
      "\<not> deprivedOfLight arrival"
  shows "prior \<noteq> arrival"
  using assms by auto

lemma the_end_of_generation_entails_loss_of_light_only_if_light_has_no_other_relevant_perfection:
  fixes luminary :: "'e"
    and light generation :: "'e \<Rightarrow> bool"
  assumes "light luminary \<and> \<not> generation luminary"
  shows "\<not> ((\<forall> s. \<not> generation s \<longrightarrow> \<not> light s))"
  using assms by blast

lemma an_analogy_from_the_end_of_motion_to_the_end_of_light_requires_the_same_reason_for_termination:
  fixes motion light :: "'e"
    and presupposesImperfection :: "'e \<Rightarrow> bool"
  assumes "presupposesImperfection motion \<and> \<not> presupposesImperfection light"
  shows "motion \<noteq> light"
  using assms by auto

lemma the_sources_noncoincidence_rule_for_natural_eclipses_rules_out_treating_simultaneous_darkening_as_two_ordinary_eclipses:
  fixes moment :: "'e"
    and ordinarySolar ordinaryLunar :: "'e \<Rightarrow> bool"
  assumes "(\<forall> t. ordinarySolar t \<longrightarrow> \<not> ordinaryLunar t)"
  shows "\<not> (ordinarySolar moment \<and> ordinaryLunar moment)"
  using assms by blast

lemma a_promised_increase_in_light_at_renewal_is_incompatible_with_zero_light_at_that_same_moment:
  fixes before renewal :: "nat"
  assumes "before < renewal"
  shows "0 < renewal"
  using assms by arith

lemma real_darkening_before_judgment_and_undiminished_light_at_the_moment_of_renewal_are_consistent_with_distinct_times:
  fixes preceding advent :: "nat"
    and light :: "nat \<Rightarrow> nat"
  assumes "preceding < advent"
      "light preceding = 0"
      "0 < light advent"
  shows "((\<exists> t. t < advent \<and> light t = 0)) \<and> light advent \<noteq> 0"
  using assms by auto

lemma a_luminous_perfection_can_remain_for_beauty_even_if_its_role_in_generation_has_ended:
  fixes body :: "'e"
    and servesGeneration possessesBeauty emitsLight :: "'e \<Rightarrow> bool"
  assumes "possessesBeauty body \<and> \<not> servesGeneration body"
      "(\<forall> b. possessesBeauty b \<longrightarrow> emitsLight b)"
  shows "emitsLight body \<and> \<not> servesGeneration body"
  using assms by blast

lemma contrary_elemental_action_and_the_regulation_of_contraries_differ_even_if_one_grants_an_end_to_elemental_qualities:
  fixes elemental light :: "'e"
    and actsByContrariety :: "'e \<Rightarrow> bool"
  assumes "actsByContrariety elemental \<and> \<not> actsByContrariety light"
  shows "elemental \<noteq> light"
  using assms by auto

lemma immutability_of_the_angels_essential_beatitude_does_not_rule_out_a_change_in_their_effects:
  fixes before after :: "'e"
    and beatitude effects :: "'e \<Rightarrow> nat"
  assumes "beatitude before = beatitude after"
      "effects before \<noteq> effects after"
  shows "\<not> ((\<forall> x y. beatitude x = beatitude y \<longrightarrow> effects x = effects y))"
  using assms by blast

lemma wonder_at_a_power_beyond_comprehension_does_not_entail_ignorance_of_its_manifestation:
  fixes event :: "'e"
    and incomprehensibleSource knownManifestation :: "'e \<Rightarrow> bool"
  assumes "incomprehensibleSource event \<and> knownManifestation event"
  shows "\<not> ((\<forall> e. incomprehensibleSource e \<longrightarrow> \<not> knownManifestation e))"
  using assms by blast

lemma a_common_attendance_does_not_preclude_a_distinctive_function_assigned_to_one_order:
  fixes lower other :: "'e"
    and attends particularOffice :: "'e \<Rightarrow> bool"
  assumes "attends lower \<and> attends other"
      "particularOffice lower \<and> \<not> particularOffice other"
  shows "\<not> ((\<forall> a. attends a \<longrightarrow> particularOffice a)) \<and> lower \<noteq> other"
  using assms by auto

lemma the_gloss_identifying_the_pillars_with_the_heavenly_powers_transfers_the_predicate_of_trembling:
  fixes pillars powers :: "'e"
    and tremble :: "'e \<Rightarrow> bool"
  assumes "pillars = powers"
      "tremble pillars"
  shows "tremble powers"
  using assms by simp

lemma the_gospel_prediction_warrants_the_predicate_of_movement_under_its_appropriate_sense:
  fixes powers :: "'e"
    and calledMoved :: "'e \<Rightarrow> bool"
  assumes "calledMoved powers"
  shows "(\<exists> x. calledMoved x)"
  using assms by blast

lemma the_name_of_an_order_can_select_only_some_angels_even_when_every_angel_shares_the_broader_name_and_wonders:
  fixes special other :: "'e"
    and angel particularOrder wonders :: "'e \<Rightarrow> bool"
  assumes "angel special \<and> angel other"
      "particularOrder special \<and> \<not> particularOrder other"
      "(\<forall> a. angel a \<longrightarrow> wonders a)"
  shows "(wonders special \<and> wonders other) \<and> \<not> ((\<forall> a. angel a \<longrightarrow> particularOrder a))"
  using assms by blast

lemma new_consideration_of_an_object_can_coexist_with_an_unchanged_essential_state:
  fixes before after object :: "'e"
    and considers :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and essentialState :: "'e \<Rightarrow> nat"
  assumes "\<not> considers before object \<and> considers after object"
      "essentialState before = essentialState after"
  shows "before \<noteq> after \<and> essentialState before = essentialState after"
  using assms by auto

lemma an_angel_can_know_a_divine_work_without_comprehending_or_being_able_to_imitate_its_power:
  fixes work :: "'e"
    and knows comprehends imitates :: "'e \<Rightarrow> bool"
  assumes "knows work"
      "\<not> comprehends work \<and> \<not> imitates work"
  shows "knows work \<and> \<not> (comprehends work \<or> imitates work)"
  using assms by blast

end
