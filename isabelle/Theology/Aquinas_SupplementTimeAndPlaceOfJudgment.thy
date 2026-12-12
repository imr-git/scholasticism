theory Aquinas_SupplementTimeAndPlaceOfJudgment
  imports Aquinas_SupplementTwoJudgments
begin

lemma an_announced_time_for_the_first_advent_predicts_the_second_only_if_the_two_share_a_timing_rule:
  fixes first last :: "'kind"
    and expected dateKnown :: "'kind \<Rightarrow> bool"
  assumes "expected first \<and> expected last"
    "dateKnown first"
    "\<forall> x y. expected x \<longrightarrow> expected y \<longrightarrow> dateKnown x \<longrightarrow> dateKnown y"
  shows "dateKnown last"
  using assms by auto

lemma scriptural_signs_fix_a_date_only_when_they_identify_a_unique_compatible_time:
  fixes sign :: "'kind"
    and proposed :: "nat"
    and fits :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "fits sign proposed"
    "\<forall> x y. fits sign x \<longrightarrow> fits sign y \<longrightarrow> x = y"
  shows "\<forall> other. fits sign other \<longrightarrow> other = proposed"
  using assms by blast

lemma elapsed_time_gives_a_bound_on_the_remaining_wait_only_when_the_last_age_has_an_upper_duration:
  fixes elapsed remaining limit short :: "nat"
  assumes "elapsed + remaining \<le> limit"
    "limit \<le> elapsed + short"
  shows "remaining \<le> short"
  using assms by arith

lemma an_unknown_personal_death_can_preserve_a_reason_for_readiness_even_when_a_common_date_is_known:
  fixes firstDeath secondDeath commonDate :: "nat"
  assumes "firstDeath < secondDeath"
    "secondDeath \<le> commonDate"
  shows "firstDeath \<le> commonDate \<and> firstDeath \<noteq> secondDeath"
  using assms by arith

lemma the_transmitted_interpretation_of_mark_distinguishes_having_knowledge_from_revealing_it_to_others:
  fixes son disciple :: "'person"
    and knows :: "'person \<Rightarrow> bool"
    and reveals :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "knows son"
    "\<not> reveals son disciple"
  shows "\<not> (\<forall> p q. knows p \<longrightarrow> reveals p q)"
  using assms by auto

lemma coming_as_a_thief_is_compatible_with_occurrence_and_failure_of_advance_warning_to_the_observer:
  fixes day :: "'kind"
    and foretold unsuspected occurs :: "'kind \<Rightarrow> bool"
  assumes "unsuspected day \<and> occurs day"
    "\<forall> d. unsuspected d \<longrightarrow> \<not> foretold d"
  shows "occurs day \<and> \<not> foretold day"
  using assms by auto

lemma exclusive_divine_causation_and_the_reserve_of_revelation_together_exclude_two_creaturely_routes_to_an_exact_date:
  fixes fromCause revealed knowsExact :: "'person \<Rightarrow> bool"
    and createdDeterminer :: "bool"
  assumes "\<not> createdDeterminer"
    "\<forall> p. fromCause p \<longrightarrow> createdDeterminer"
    "\<forall> p. \<not> revealed p"
    "\<forall> p. knowsExact p \<longrightarrow> fromCause p \<or> revealed p"
  shows "\<forall> p. \<not> knowsExact p"
  using assms by auto

lemma the_difference_between_a_hidden_and_a_public_advent_explains_why_prior_dating_need_not_match:
  fixes incarnation advent :: "'kind"
    and manifest dated :: "'kind \<Rightarrow> bool"
  assumes "\<not> manifest incarnation \<and> dated incarnation"
    "manifest advent \<and> \<not> dated advent"
  shows "(\<exists> e. \<not> manifest e \<and> dated e) \<and> (\<exists> e. manifest e \<and> \<not> dated e)"
  using public_manifestation_is_compatible_with_a_hidden_date_and_a_hidden_appearance_with_prior_prophetic_notice[where incarnation=incarnation and advent=advent and publiclyManifest=manifest and foretoldTime=dated] assms by blast

lemma recurrent_perils_and_more_than_one_historical_reference_prevent_a_sign_from_selecting_one_date:
  fixes sign apostolic future :: "'kind"
    and fits :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and warns :: "'kind \<Rightarrow> bool"
  assumes "warns sign"
    "fits sign apostolic \<and> fits sign future"
    "apostolic \<noteq> future"
  shows "warns sign \<and> \<not> (\<forall> x y. fits sign x \<longrightarrow> fits sign y \<longrightarrow> x = y)"
  using a_warning_interpretable_in_several_historical_settings_does_not_supply_a_unique_date_for_final_judgment[where sign=sign and earlier=apostolic and later=future and fits=fits and warns=warns] assms by blast

lemma a_last_age_can_have_arbitrarily_different_remaining_durations_at_the_same_elapsed_time:
  fixes elapsed :: "nat"
  shows "\<forall> (upper::nat). \<exists> (finish::nat). elapsed + upper < finish"
  by (meson lessI)

lemma depending_on_two_possible_deadlines_can_change_the_personal_horizon_and_the_horizon_of_a_longer_lived_community:
  fixes earlyJudgment death communityEnd :: "nat"
  assumes "earlyJudgment < death"
    "death < communityEnd"
  shows "min earlyJudgment death = earlyJudgment \<and> earlyJudgment < death \<and> death < communityEnd"
  using assms by simp

lemma a_fixed_capacity_of_the_valley_excludes_a_terrestrial_assembly_only_under_the_proposed_ground_requirement:
  fixes judged groundCapacity :: "nat"
    and assembly :: "bool"
  assumes "groundCapacity < judged"
    "assembly \<longrightarrow> judged \<le> groundCapacity"
  shows "\<not> assembly"
  using assms by arith

lemma the_place_of_an_unjust_sentence_fixes_a_future_court_only_if_authority_retains_the_site_of_its_merit:
  fixes praetorium golgotha :: "'kind"
    and unjustTrial fitCourt :: "'kind \<Rightarrow> bool"
  assumes "unjustTrial praetorium \<and> unjustTrial golgotha"
    "\<forall> p. unjustTrial p \<longrightarrow> fitCourt p"
  shows "fitCourt praetorium \<and> fitCourt golgotha"
  using assms by auto

lemma the_absence_of_evaporation_excludes_clouds_only_if_every_cloud_requires_that_kind_of_origin:
  fixes cloud vapour elevatedInCloud :: "bool"
  assumes "\<not> vapour"
    "cloud \<longrightarrow> vapour"
    "elevatedInCloud \<longrightarrow> cloud"
  shows "\<not> cloud \<and> \<not> elevatedInCloud"
  using assms by auto

lemma joels_named_valley_is_a_positive_textual_witness_to_the_site_of_a_common_judgment:
  fixes valley :: "'kind"
    and gathersNations judgedThere :: "'kind \<Rightarrow> bool"
  assumes "gathersNations valley \<and> judgedThere valley"
  shows "\<exists> s. gathersNations s \<and> judgedThere s"
  using assms by auto

lemma a_parallel_in_place_between_ascent_and_return_points_to_the_region_of_the_mount:
  fixes mount valley :: "'kind"
    and ascended returnsAt :: "'kind \<Rightarrow> bool"
    and overlooks :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "ascended mount"
    "\<forall> p. ascended p \<longrightarrow> returnsAt p"
    "overlooks mount valley"
  shows "\<exists> p. returnsAt p \<and> overlooks p valley"
  using assms by auto

lemma a_common_place_can_serve_as_a_sign_of_identity_without_making_geographical_identity_a_proof_of_personal_identity:
  fixes a b :: "'person"
    and place :: "'person \<Rightarrow> 'kind"
  assumes "a \<noteq> b"
    "place a = place b"
  shows "\<not> (\<forall> x y. place x = place y \<longrightarrow> x = y)"
  using assms by blast

lemma admitting_the_surrounding_visible_region_changes_the_capacity_constraint_of_the_objection:
  fixes valley around crowd :: "nat"
  assumes "valley < crowd"
    "crowd - valley \<le> around"
  shows "crowd \<le> valley + around \<and> \<not> crowd \<le> valley"
  using assms by arith

lemma judgment_in_the_glorious_condition_gives_a_reason_to_associate_its_site_with_ascent:
  fixes mount trial :: "'kind"
    and stateAt :: "'kind \<Rightarrow> nat"
    and judicialState :: "nat"
  assumes "stateAt mount = judicialState"
    "stateAt trial \<noteq> judicialState"
  shows "stateAt mount \<noteq> stateAt trial"
  using assms by metis

lemma radiance_described_as_cloud_supplies_a_counterexample_to_formation_from_evaporated_water:
  fixes brightness :: "'kind"
    and calledCloud vapour :: "'kind \<Rightarrow> bool"
  assumes "calledCloud brightness \<and> \<not> vapour brightness"
  shows "\<not> (\<forall> k. calledCloud k \<longrightarrow> vapour k)"
  using assms by auto

lemma divine_production_of_a_real_cloud_is_a_second_way_to_preserve_the_comparison_with_the_ascension:
  fixes ascent returnSite :: "'kind"
    and divineCloud ordinaryVapour appearsInCloud :: "'kind \<Rightarrow> bool"
  assumes "appearsInCloud ascent"
    "divineCloud returnSite \<and> \<not> ordinaryVapour returnSite"
    "\<forall> p. divineCloud p \<longrightarrow> appearsInCloud p"
  shows "appearsInCloud ascent \<and> appearsInCloud returnSite \<and> \<not> (\<forall> p. appearsInCloud p \<longrightarrow> ordinaryVapour p)"
  using assms by blast

lemma the_clouds_refreshment_supports_a_sign_of_the_judges_mercy_under_the_printed_analogy:
  fixes cloud :: "'kind"
    and refreshes relieves signifiesMercy :: "'kind \<Rightarrow> bool"
  assumes "refreshes cloud"
    "\<forall> k. refreshes k \<longrightarrow> relieves k"
    "\<forall> k. relieves k \<longrightarrow> signifiesMercy k"
  shows "relieves cloud \<and> signifiesMercy cloud"
  using assms by auto

end
