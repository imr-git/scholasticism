theory Aquinas_SupplementEndAndOrigin
  imports Aquinas_SupplementWholeAndEnd
begin

lemma a_trait_found_in_every_individual_need_not_arise_from_a_created_natural_principle:
  fixes witness :: "'e"
    and sharesTrait fromNature :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. sharesTrait x)"
      "\<not> fromNature witness"
  shows "((\<forall> x. sharesTrait x)) \<and> \<not> ((\<forall> x. sharesTrait x \<longrightarrow> fromNature x))"
  using assms by blast

lemma resemblance_to_an_observed_change_can_support_an_analogy_without_transferring_its_efficient_cause:
  fixes seed rising :: "'e"
    and naturalSource :: "'e \<Rightarrow> bool"
    and resembles :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "naturalSource seed \<and> resembles seed rising"
      "\<not> naturalSource rising"
  shows "\<not> ((\<forall> x y. naturalSource x \<longrightarrow> resembles x y \<longrightarrow> naturalSource y))"
  using assms by blast

lemma enduring_only_what_is_nonviolent_excludes_a_violent_state_but_leaves_open_a_supernatural_cause_of_that_state:
  fixes rising :: "'e"
    and enduring violent :: "'e \<Rightarrow> bool"
  assumes "enduring rising"
      "(\<forall> x. violent x \<longrightarrow> \<not> enduring x)"
  shows "\<not> violent rising"
  using assms by blast

lemma expectation_of_an_end_does_not_make_nature_capable_of_efficiently_producing_every_end_it_expects:
  fixes glory :: "'e"
    and expected attainableByNature :: "'e \<Rightarrow> bool"
  assumes "expected glory"
      "\<not> attainableByNature glory"
  shows "\<not> ((\<forall> x. expected x \<longrightarrow> attainableByNature x))"
  using assms by blast

lemma affirming_a_natural_rest_at_the_end_does_not_validate_the_converse_of_the_rule_about_natural_motion:
  fixes rising :: "'e"
    and naturalMotion naturalRest :: "'e \<Rightarrow> bool"
  assumes "naturalRest rising \<and> \<not> naturalMotion rising"
  shows "\<not> ((\<forall> x. naturalRest x \<longrightarrow> naturalMotion x))"
  using assms by blast

lemma the_maxim_against_natural_recovery_from_a_privation_applies_only_when_death_is_such_a_privation:
  fixes resurrection :: "'e"
    and fromPrivation natural :: "'e \<Rightarrow> bool"
  assumes "fromPrivation resurrection"
      "(\<forall> x. fromPrivation x \<longrightarrow> \<not> natural x)"
  shows "\<not> natural resurrection"
  using assms by blast

lemma excluding_the_ordinary_mode_of_generation_excludes_a_natural_origin_under_the_asserted_single_origin_rule:
  fixes rising :: "'e"
    and seminal natural :: "'e \<Rightarrow> bool"
  assumes "\<not> seminal rising"
      "(\<forall> x. natural x \<longrightarrow> seminal x)"
  shows "\<not> natural rising"
  using assms by blast

datatype source_end_profile = BothNatural | EndOnly | NeitherNatural
fun natural_source_end :: "bool \<Rightarrow> bool \<Rightarrow> source_end_profile option" where
  "natural_source_end True True = Some BothNatural"
| "natural_source_end False True = Some EndOnly"
| "natural_source_end False False = Some NeitherNatural"
| "natural_source_end True False = None"
lemma the_three_admissible_combinations_of_natural_source_and_natural_end_and_the_excluded_fourth:
 "natural_source_end True True = Some BothNatural \<and> natural_source_end False True = Some EndOnly \<and>
  natural_source_end False False = Some NeitherNatural \<and> natural_source_end True False = None"
 by simp

lemma the_lack_of_both_an_active_natural_cause_and_a_naturally_sufficient_disposition_places_resurrection_in_the_natural_end_only_class:
  fixes rising :: "'e"
    and naturalEnd naturalSource activeCause sufficientDisposition :: "'e \<Rightarrow> bool"
  assumes "naturalEnd rising"
      "(\<forall> x. naturalSource x \<longrightarrow> activeCause x \<or> sufficientDisposition x)"
      "\<not> activeCause rising \<and> \<not> sufficientDisposition rising"
  shows "naturalEnd rising \<and> \<not> naturalSource rising"
  using assms by blast

lemma one_common_location_produced_from_outside_can_be_shared_by_every_member_without_characterizing_their_species:
  fixes person :: "'e"
    and atSite :: "'e \<Rightarrow> bool"
    and speciesProperty :: "bool"
  assumes "(\<forall> x. atSite x)"
      "\<not> speciesProperty"
  shows "atSite person \<and> \<not> speciesProperty"
  using assms by blast

lemma an_analogy_can_have_persuasive_force_under_the_source_without_entailing_demonstrative_necessity:
  fixes seed :: "'e"
    and persuasive entailsClaim :: "'e \<Rightarrow> bool"
  assumes "persuasive seed"
      "\<not> entailsClaim seed"
  shows "\<not> ((\<forall> x. persuasive x \<longrightarrow> entailsClaim x))"
  using assms by blast

lemma a_restored_end_that_is_fitting_for_the_nature_escapes_a_rule_restricted_to_contrary_end_states:
  fixes risenLife :: "'e"
    and contraryEnd shortLived :: "'e \<Rightarrow> bool"
  assumes "\<not> contraryEnd risenLife"
      "\<not> shortLived risenLife"
  shows "\<not> (contraryEnd risenLife \<or> shortLived risenLife)"
  using assms by blast

lemma the_work_of_a_lower_craft_can_be_ordered_to_a_result_achievable_only_by_the_higher_craft:
  fixes lower higher :: "'e"
    and aimsAt canComplete :: "'e \<Rightarrow> bool"
  assumes "aimsAt lower \<and> \<not> canComplete lower"
      "canComplete higher"
  shows "lower \<noteq> higher \<and> \<not> ((\<forall> x. aimsAt x \<longrightarrow> canComplete x))"
  using assms by auto

end
