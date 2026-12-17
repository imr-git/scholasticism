theory Responsibility_For_An_Antecedent_And_The_Time_Of_A_Meal
  imports The_Gravity_Of_An_Offense_And_Public_Grounds_For_Judgment
begin

lemma augustines_innocent_dream_example_refutes_the_attribution_of_fault_to_every_such_event:
  fixes dream :: "'e"
    and occurs sinful bars :: "'e \<Rightarrow> bool"
  assumes "occurs dream"
    "\<not> sinful dream"
    "\<forall> e. bars e \<longrightarrow> sinful e"
  shows "\<not> bars dream \<and> \<not> (\<forall> e. occurs e \<longrightarrow> sinful e)"
  using assms by blast

lemma the_absence_of_a_necessary_obstacle_does_not_decide_every_question_of_fittingness:
  fixes event :: "'e"
    and grave necessarilyBars affectsFittingness :: "'e \<Rightarrow> bool"
  assumes "\<not> grave event"
    "\<forall> e. necessarilyBars e \<longrightarrow> grave e"
    "affectsFittingness event"
  shows "affectsFittingness event \<and> \<not> necessarilyBars event"
  using assms by blast

lemma the_argument_from_marriage_uses_a_permission_for_a_defined_innocent_case_and_an_additional_comparison_with_a_dream:
  fixes marital dream :: "'e"
    and barred :: "'e \<Rightarrow> bool"
  assumes "\<not> barred marital"
    "barred dream \<longrightarrow> barred marital"
  shows "\<not> barred dream"
  using assms by blast

lemma full_permission_and_a_reason_for_recollection_can_coexist_under_the_readings_of_gregory_and_jerome:
  fixes innocentCase :: "'e"
    and needsRecollection mustAbstain leftToJudgment :: "'e \<Rightarrow> bool"
  assumes "needsRecollection innocentCase"
    "leftToJudgment innocentCase"
    "\<forall> e. leftToJudgment e \<longrightarrow> \<not> mustAbstain e"
  shows "needsRecollection innocentCase \<and> \<not> (\<forall> e. needsRecollection e \<longrightarrow> mustAbstain e)"
  using assms by blast

lemma transferring_the_release_from_older_ritual_impediments_to_every_case_requires_an_unqualified_rule_for_bodily_conditions:
  fixes event :: "'e"
    and bodily excludes :: "'e \<Rightarrow> bool"
  assumes "bodily event"
    "\<forall> e. bodily e \<longrightarrow> \<not> excludes e"
  shows "\<not> excludes event"
  using assms by blast

lemma spiritual_interpretation_of_the_older_figure_can_remove_its_continuing_legal_ban_while_a_temporary_condition_has_a_different_status:
  fixes enduring passing :: "'e"
    and oldBar fittingToWait :: "'e \<Rightarrow> bool"
  assumes "oldBar enduring"
    "\<not> fittingToWait enduring"
    "fittingToWait passing"
  shows "(oldBar enduring \<and> \<not> fittingToWait enduring) \<and> passing \<noteq> enduring"
  using assms by metis

lemma removal_of_a_prior_fault_exhausts_all_impediments_only_if_no_other_kind_of_effect_survives:
  fixes event :: "'e"
    and guilt impediment :: "'e \<Rightarrow> bool"
  assumes "\<not> guilt event"
    "\<forall> e. impediment e \<longrightarrow> guilt e"
  shows "\<not> impediment event"
  using assms by blast

lemma remission_of_guilt_can_precede_the_end_of_a_lingering_distraction:
  fixes after :: "'t"
    and remitted guilty distracted :: "'t \<Rightarrow> bool"
  assumes "remitted after"
    "\<forall> t. remitted t \<longrightarrow> \<not> guilty t"
    "distracted after"
  shows "(distracted after \<and> \<not> guilty after) \<and> \<not> (\<forall> t. distracted t \<longrightarrow> guilty t)"
  using assms by blast

lemma ranking_wrongful_deeds_carries_over_to_dreams_only_if_dreaming_of_a_deed_inherits_its_rank_as_an_impediment:
  fixes higher lower :: "'e"
    and graver :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and dreamBars :: "'e \<Rightarrow> bool"
  assumes "graver higher lower"
    "\<not> dreamBars higher"
    "\<forall> x y. graver x y \<longrightarrow> dreamBars y \<longrightarrow> dreamBars x"
  shows "\<not> dreamBars lower"
  using assms by blast

lemma the_kind_of_act_depicted_in_a_dream_and_the_prior_cause_of_that_dream_are_distinct_objects_of_moral_assessment:
  fixes innocent culpable :: "'e"
    and sameContent :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and priorGrave obstacle :: "'e \<Rightarrow> bool"
  assumes "sameContent innocent culpable"
    "\<not> priorGrave innocent \<and> priorGrave culpable"
    "\<forall> e. obstacle e \<longleftrightarrow> priorGrave e"
  shows "sameContent innocent culpable \<and> \<not> obstacle innocent \<and> obstacle culpable"
  using assms by blast

lemma the_levitical_exclusion_applies_to_christian_communion_only_given_a_bridge_between_the_two_disciplines:
  fixes person :: "'p"
    and underOldRule excluded :: "'p \<Rightarrow> bool"
  assumes "underOldRule person"
    "\<forall> p. underOldRule p \<longrightarrow> excluded p"
  shows "excluded person"
  using assms by blast

lemma a_passive_event_without_a_grave_antecedent_can_still_be_considered_for_recollection_without_necessitating_exclusion:
  fixes event :: "'e"
    and involuntary grave bars counselsDelay need mayProceed :: "'e \<Rightarrow> bool"
  assumes "involuntary event"
    "\<not> grave event"
    "\<forall> e. bars e \<longrightarrow> grave e"
    "counselsDelay event"
    "need event"
    "\<forall> e. need e \<longrightarrow> \<not> bars e \<longrightarrow> mayProceed e"
  shows "(involuntary event \<and> \<not> bars event) \<and> counselsDelay event \<and> mayProceed event"
proof -
  have scope: "involuntary event \<and> \<not> bars event"
    by (rule an_involuntary_event_without_a_grave_cause_does_not_establish_a_necessary_obstacle[where event=event and nocturnalEvent=involuntary and graveFault=grave and necessaryObstacle=bars, OF assms(1-3)])
  from scope assms(4-6) show ?thesis by blast
qed

lemma requiring_the_order_of_the_last_supper_today_presupposes_that_the_order_of_institution_binds_subsequent_celebrations:
  fixes order :: "'e"
    and atInstitution commanded :: "'e \<Rightarrow> bool"
  assumes "atInstitution order"
    "\<forall> e. atInstitution e \<longrightarrow> commanded e"
  shows "commanded order"
  using assms by blast

lemma the_memorial_purpose_of_the_order_at_the_last_supper_is_compatible_with_a_later_apostolic_settlement_of_the_order:
  fixes order :: "'e"
    and observed memorable universallyRequired :: "'e \<Rightarrow> bool"
  assumes "observed order"
    "\<forall> e. observed e \<longrightarrow> memorable e"
    "\<not> universallyRequired order"
  shows "memorable order \<and> \<not> (\<forall> e. observed e \<longrightarrow> universallyRequired e)"
  using assms by blast

lemma the_permission_to_eat_at_home_leads_to_a_subsequent_communion_only_on_a_sequential_reading_of_paul:
  fixes person :: "'p"
    and atHome laterReceives :: "'p \<Rightarrow> bool"
  assumes "atHome person"
    "\<forall> p. atHome p \<longrightarrow> laterReceives p"
  shows "laterReceives person"
  using assms by blast

lemma the_glosss_alternative_for_the_impatient_does_not_license_both_the_meal_at_home_and_communion_in_the_same_case:
  fixes person :: "'p"
    and impatient eatsHome communes :: "'p \<Rightarrow> bool"
  assumes "impatient person"
    "\<forall> p. impatient p \<longrightarrow> eatsHome p \<and> \<not> communes p"
  shows "\<not> (\<forall> p. eatsHome p \<longrightarrow> communes p)"
  using assms by blast

lemma a_named_anniversary_exception_yields_a_present_permission_only_if_that_conciliar_exception_remains_in_force:
  fixes anniversary :: "'d"
    and former nowPermitted :: "'d \<Rightarrow> bool"
  assumes "former anniversary"
    "\<forall> d. former d \<longrightarrow> nowPermitted d"
  shows "nowPermitted anniversary"
  using assms by blast

lemma the_earlier_anniversary_custom_can_be_attested_even_after_its_abrogation:
  fixes anniversary :: "'r"
    and onceObserved abrogated obligatory :: "'r \<Rightarrow> bool"
  assumes "onceObserved anniversary"
    "abrogated anniversary"
    "\<forall> r. abrogated r \<longrightarrow> \<not> obligatory r"
  shows "onceObserved anniversary \<and> \<not> obligatory anniversary"
  using assms by blast

lemma not_breaking_a_disciplinary_fast_would_preserve_eucharistic_eligibility_only_if_the_two_rules_fixed_the_same_condition:
  fixes item :: "'e"
    and breaksCommon breaksEucharistic :: "'e \<Rightarrow> bool"
  assumes "\<not> breaksCommon item"
    "\<forall> e. breaksEucharistic e \<longrightarrow> breaksCommon e"
  shows "\<not> breaksEucharistic item"
  using assms by blast

lemma what_is_taken_as_food_and_what_is_incidentally_swallowed_can_have_different_status_under_the_same_historical_fast:
  fixes deliberate incidental :: "'e"
    and asFood bars :: "'e \<Rightarrow> bool"
  assumes "asFood deliberate \<and> \<not> asFood incidental"
    "\<forall> e. bars e \<longleftrightarrow> asFood e"
  shows "(bars deliberate \<and> \<not> bars incidental) \<and> deliberate \<noteq> incidental"
  using assms by metis

lemma a_comparison_by_elapsed_time_would_govern_eligibility_if_recovery_of_sobriety_exhausted_the_disciplinary_rule:
  fixes later earlier :: "'e"
    and longer :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and mayReceive :: "'e \<Rightarrow> bool"
  assumes "longer later earlier"
    "mayReceive earlier"
    "\<forall> x y. longer x y \<longrightarrow> mayReceive y \<longrightarrow> mayReceive x"
  shows "mayReceive later"
  using assms by blast

lemma a_civil_day_boundary_and_elapsed_time_since_food_are_different_criteria_for_eligibility:
  fixes meal reception :: "'t"
    and day :: "'t \<Rightarrow> 'd"
    and prior :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and sameDayMeal :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "prior meal reception"
    "day meal \<noteq> day reception"
    "\<forall> a b. sameDayMeal a b \<longleftrightarrow> prior a b \<and> day a = day b"
  shows "prior meal reception \<and> \<not> sameDayMeal meal reception"
  using assms by blast

lemma equal_reverence_before_and_after_the_rite_determines_equal_fasting_rules_only_if_reverence_is_the_sole_relevant_consideration:
  fixes prior later :: "'t"
    and equalReverence :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and foodPermitted :: "'t \<Rightarrow> bool"
  assumes "equalReverence later prior"
    "foodPermitted later"
    "\<forall> a b. equalReverence a b \<longrightarrow> foodPermitted a \<longrightarrow> foodPermitted b"
  shows "foodPermitted prior"
  using assms by blast

lemma preparation_for_reception_and_a_subsequent_thanksgiving_allow_for_an_asymmetric_rule_despite_continuing_reverence:
  fixes before after :: "'t"
    and revered prepares :: "'t \<Rightarrow> bool"
  assumes "revered before \<and> revered after"
    "prepares before \<and> \<not> prepares after"
  shows "(revered before \<and> prepares before) \<and> (revered after \<and> \<not> prepares after) \<and> before \<noteq> after"
  using assms by metis

lemma augustines_precedence_rule_gives_the_ordinary_order_of_foods_on_a_day_on_which_both_are_received:
  fixes day :: "'d"
    and meal ordinary :: "'f"
    and observed :: "'d \<Rightarrow> bool"
    and precedes :: "'d \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "observed day"
    "\<forall> d. observed d \<longrightarrow> precedes d meal ordinary"
  shows "precedes day meal ordinary"
  using assms by blast

lemma the_exception_for_viaticum_limits_a_disciplinary_fast_without_treating_prior_food_as_an_intrinsic_contradiction_of_union:
  fixes dying :: "'p"
    and ate needsViaticum mayReceive :: "'p \<Rightarrow> bool"
  assumes "ate dying"
    "needsViaticum dying"
    "\<forall> p. needsViaticum p \<longrightarrow> mayReceive p"
  shows "mayReceive dying \<and> \<not> (\<forall> p. ate p \<longrightarrow> \<not> mayReceive p)"
proof -
  have limit: "\<not> (\<forall> p. ate p \<longrightarrow> \<not> mayReceive p)"
    by (rule viaticum_supplies_an_exception_to_an_ordinary_fasting_requirement[where dying=dying and alreadyAte=ate and needsViaticum=needsViaticum and canReceive=mayReceive, OF assms(1-3)])
  from limit assms(2,3) show ?thesis by blast
qed

end
