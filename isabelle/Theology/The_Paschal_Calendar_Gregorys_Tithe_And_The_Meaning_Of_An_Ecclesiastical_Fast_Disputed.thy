theory The_Paschal_Calendar_Gregorys_Tithe_And_The_Meaning_Of_An_Ecclesiastical_Fast_Disputed
  imports The_Common_Determination_Of_An_Observance_And_The_Intention_Of_Its_Legislator_Disputed
begin

lemma imitating_christ_after_his_baptism_fixes_a_calendar_date_only_if_imitating_the_act_requires_its_same_relative_time:
  fixes imitates placedAfterBaptismFeast :: "'a \<Rightarrow> bool"
    and communityFast :: "'a"
  assumes "imitates communityFast"
    "\<forall> a. imitates a \<longrightarrow> placedAfterBaptismFeast a"
  shows "placedAfterBaptismFeast communityFast"
  using assms by blast

lemma zechariahs_four_named_months_challenge_the_quarterly_observance_only_if_their_calendar_or_commemoration_is_identified:
  fixes numberOfOccasions :: "'r \<Rightarrow> nat"
    and purpose :: "'r \<Rightarrow> 'r"
    and ancient quarterly :: "'r"
  assumes "numberOfOccasions ancient = numberOfOccasions quarterly"
    "purpose ancient \<noteq> purpose quarterly"
  shows "numberOfOccasions ancient = numberOfOccasions quarterly \<and> ancient \<noteq> quarterly"
  using assms by blast

lemma a_joyful_fast_yields_a_requirement_at_the_resurrection_feast_only_if_every_fitting_practice_is_mandated:
  fixes suitableForJoyfulPractice commanded :: "'t \<Rightarrow> bool"
    and paschalSeason :: "'t"
  assumes "suitableForJoyfulPractice paschalSeason"
    "\<forall> t. suitableForJoyfulPractice t \<longrightarrow> commanded t"
  shows "commanded paschalSeason"
  using assms by blast

lemma preparation_for_paschal_baptism_and_the_arithmetic_of_gregorys_tithe_are_distinct_parts_of_the_account_of_lenten_custom:
  fixes precedesBaptism preparatory fittingForFast :: "'t \<Rightarrow> bool"
    and lent :: "'t"
  assumes "precedesBaptism lent"
    "\<forall> t. precedesBaptism t \<longrightarrow> preparatory t"
    "\<forall> t. preparatory t \<longrightarrow> fittingForFast t"
  shows "fittingForFast lent \<and> (4 * 10 :: nat) = 40 \<and> (6 * 6 :: nat) * 10 = 360"
proof (intro conjI)
  show "fittingForFast lent" by (rule preparation_for_easter_gives_a_reason_for_a_seasonal_fast[where beforePaschalBaptism=precedesBaptism and seasonOfPreparation=preparatory]) (use assms in auto)+
  show "(4 * 10 :: nat) = 40" by simp
  show "(6 * 6 :: nat) * 10 = 360" by simp
qed

lemma the_exemplary_role_of_christs_baptism_can_require_different_preparation_in_christ_and_in_the_recipient:
  fixes preparesBefore bearsWitnessToBaptism :: "'p \<Rightarrow> bool"
    and exemplar recipient :: "'p"
  assumes "bearsWitnessToBaptism exemplar \<and> \<not> preparesBefore exemplar"
    "preparesBefore recipient"
  shows "bearsWitnessToBaptism exemplar \<and> exemplar \<noteq> recipient"
  using assms by blast

lemma the_same_annual_frequency_is_compatible_with_distinct_occasions_and_historical_reasons:
  fixes recurringFourfold :: "'r \<Rightarrow> bool"
    and commemorates :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and ancient ecclesial historicalEvent :: "'r"
  assumes "recurringFourfold ancient \<and> recurringFourfold ecclesial"
    "commemorates ancient historicalEvent"
    "\<not> commemorates ecclesial historicalEvent"
  shows "recurringFourfold ancient \<and> recurringFourfold ecclesial \<and> ancient \<noteq> ecclesial"
  using assms by blast

lemma a_joyful_practice_under_the_impulse_of_the_spirit_need_not_fall_under_a_common_penitential_precept:
  fixes mournful joyous fittingForPerfect :: "'a \<Rightarrow> bool"
    and contemplative :: "'a"
  assumes "joyous contemplative \<and> fittingForPerfect contemplative"
    "\<forall> a. joyous a \<longrightarrow> \<not> mournful a"
  shows "\<exists> a. fittingForPerfect a \<and> \<not> mournful a"
  by (rule the_three_readings_of_the_bridegroom_saying_do_not_all_exclude_every_spiritually_joyful_observance[where contemplative=contemplative and mournful=mournful and joyous=joyous and fittingForPerfect=fittingForPerfect]) (use assms in auto)+

lemma fixing_one_coordinate_of_an_observance_need_not_fix_its_other_coordinate: "\<exists>(x::nat \<times> nat) y. fst x = fst y \<and> snd x \<noteq> snd y"
  by (rule exI[where x="(1,2)"], rule exI[where x="(1,3)"]) simp

lemma an_item_that_ends_one_kind_of_fast_need_not_end_a_distinct_kind_without_a_common_rule:
  fixes defeats :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
    and act :: "'a"
    and first second :: "'r"
  assumes "defeats act first"
    "\<not> defeats act second"
  shows "\<not> (\<forall> a. defeats a first \<longrightarrow> defeats a second)"
  using assms by blast

lemma the_fact_that_a_preparation_has_some_nutritive_effect_does_not_decide_its_principal_use:
  fixes nourishes principallyFood :: "'a \<Rightarrow> bool"
    and preparation :: "'a"
  assumes "nourishes preparation"
    "\<not> principallyFood preparation"
  shows "\<not> (\<forall> a. nourishes a \<longrightarrow> principallyFood a)"
  using assms by blast

lemma the_report_of_common_custom_is_defended_under_two_explicit_conditions_in_aquinass_historical_rationale:
  fixes restrains sustains fitsEnds :: "'r \<Rightarrow> bool"
    and rule :: "'r"
  assumes "restrains rule"
    "sustains rule"
    "\<forall> r. restrains r \<longrightarrow> sustains r \<longrightarrow> fitsEnds r"
  shows "fitsEnds rule"
  by (rule the_historical_meal_rule_answers_two_distinct_conditions[where rule=rule and reducesOccasions=restrains and preservesSustenance=sustains and fitsBothEnds=fitsEnds]) (use assms in auto)+

lemma distinct_personal_requirements_cannot_both_equal_one_uniform_quantity:
  fixes requirement :: "'p \<Rightarrow> nat"
    and first second :: "'p"
  assumes "requirement first \<noteq> requirement second"
  shows "\<not> (\<exists> n. \<forall> p. requirement p = n)"
  using assms by metis

lemma the_historical_rule_for_one_observance_does_not_transfer_to_another_merely_because_both_are_called_fasting:
  fixes calledFast :: "'r \<Rightarrow> bool"
    and infringes :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
    and eucharistic ecclesial :: "'r"
    and act :: "'a"
  assumes "calledFast eucharistic \<and> calledFast ecclesial"
    "infringes act eucharistic"
    "\<not> infringes act ecclesial"
  shows "calledFast ecclesial \<and> eucharistic \<noteq> ecclesial"
  using assms by blast

lemma the_same_material_preparation_can_be_used_medicinally_or_as_food_with_different_legal_descriptions:
  fixes uses :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and medicinal foodUse :: "'a \<Rightarrow> bool"
    and first second :: "'a"
    and preparation :: "'o"
  assumes "uses first preparation \<and> medicinal first"
    "uses second preparation \<and> foodUse second"
    "\<forall> a. foodUse a \<longrightarrow> \<not> medicinal a"
  shows "uses first preparation \<and> uses second preparation \<and> first \<noteq> second"
  using assms by blast

end
