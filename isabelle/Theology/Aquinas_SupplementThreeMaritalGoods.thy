theory Aquinas_SupplementThreeMaritalGoods
  imports Aquinas_SupplementObjectAndEndsOfConsent
begin

lemma comparing_species_and_individual_preservation_transfers_the_nutrition_case_only_if_their_costs_are_ignored:
  fixes nutrition generation :: "'e"
    and worth :: "'e \<Rightarrow> nat"
    and needsSpecialGoods :: "'e \<Rightarrow> bool"
  assumes "worth nutrition \<le> worth generation"
      "\<not> needsSpecialGoods nutrition"
      "(\<forall> x y. worth x \<le> worth y \<longrightarrow> \<not> needsSpecialGoods x \<longrightarrow> \<not> needsSpecialGoods y)"
  shows "\<not> needsSpecialGoods generation"
  using assms by blast

lemma the_goodness_of_natural_spousal_friendship_excludes_an_extrinsic_excuse_but_does_not_yet_exclude_constitutive_goods:
  fixes friendship :: "'e"
    and honorable extrinsicExcuseNeeded :: "'e \<Rightarrow> bool"
  assumes "honorable friendship"
      "(\<forall> x. honorable x \<longrightarrow> \<not> extrinsicExcuseNeeded x)"
  shows "\<not> extrinsicExcuseNeeded friendship"
  using assms by blast

lemma the_office_and_remedy_argument_exhausts_the_cases_only_if_neither_aspect_depends_on_the_goods_in_question:
  fixes marriage :: "'e"
    and office remedy needsGoods :: "'e \<Rightarrow> bool"
  assumes "office marriage \<or> remedy marriage"
      "(\<forall> x. office x \<longrightarrow> \<not> needsGoods x)"
      "(\<forall> x. remedy x \<longrightarrow> \<not> needsGoods x)"
  shows "\<not> needsGoods marriage"
  using assms by blast

lemma direction_by_a_virtue_excludes_attention_to_circumstances_only_if_the_eliciting_principle_is_alone_sufficient:
  fixes act :: "'e"
    and directedByVirtue needsCircumstances :: "'e \<Rightarrow> bool"
  assumes "directedByVirtue act"
      "(\<forall> x. directedByVirtue x \<longrightarrow> \<not> needsCircumstances x)"
  shows "\<not> needsCircumstances act"
  using assms by blast

lemma a_concession_under_infirmity_calls_for_an_explanatory_good_under_the_contrarys_reading_of_paul:
  fixes marriage :: "'e"
    and byConcession requiresGround :: "'e \<Rightarrow> bool"
  assumes "byConcession marriage"
      "(\<forall> x. byConcession x \<longrightarrow> requiresGround x)"
  shows "requiresGround marriage"
  using assms by blast

lemma different_moral_assessments_with_one_natural_kind_require_an_additional_moral_determination:
  fixes marriageAct fornication :: "'e"
    and naturalKind :: "'e \<Rightarrow> 'f"
    and morallyHonorable :: "'e \<Rightarrow> bool"
  assumes "naturalKind marriageAct = naturalKind fornication"
      "morallyHonorable marriageAct \<and> \<not> morallyHonorable fornication"
  shows "\<not> ((\<forall> x y. naturalKind x = naturalKind y \<longrightarrow> (morallyHonorable x \<longleftrightarrow> morallyHonorable y)))"
  using assms by blast

lemma different_immediate_motives_in_feeding_and_generation_can_explain_different_incentives_within_the_authors_teleology:
  fixes nutrition generation :: "'e"
    and immediatelyFeltLack incentiveOfPleasure :: "'e \<Rightarrow> bool"
  assumes "immediatelyFeltLack nutrition \<and> \<not> immediatelyFeltLack generation"
      "(\<forall> x. \<not> immediatelyFeltLack x \<longrightarrow> incentiveOfPleasure x)"
  shows "immediatelyFeltLack nutrition \<and> incentiveOfPleasure generation"
  using assms by blast

lemma a_good_intrinsic_to_an_institution_can_explain_its_own_honorableness_without_being_an_outward_addition:
  fixes good :: "'e"
    and constitutive groundsHonor externalAddition :: "'e \<Rightarrow> bool"
  assumes "constitutive good \<and> groundsHonor good"
      "(\<forall> x. constitutive x \<longrightarrow> \<not> externalAddition x)"
  shows "(\<exists> x. groundsHonor x \<and> \<not> externalAddition x)"
  using assms by blast

lemma the_goods_can_be_the_reason_why_the_natural_office_and_remedy_are_both_advantageous:
  fixes marriage :: "'e"
    and hasGoods performsOffice offersRemedy :: "'e \<Rightarrow> bool"
  assumes "hasGoods marriage"
      "(\<forall> x. hasGoods x \<longrightarrow> performsOffice x)"
      "(\<forall> x. hasGoods x \<longrightarrow> offersRemedy x)"
  shows "performsOffice marriage \<and> offersRemedy marriage"
  using assms by blast

lemma an_eliciting_virtue_and_the_formal_circumstances_can_contribute_together_to_the_honor_of_an_act:
  fixes act :: "'e"
    and virtue circumstances :: "'f"
    and elicits specifies :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and honorable :: "'e \<Rightarrow> bool"
  assumes "elicits virtue act"
      "specifies circumstances act"
      "(\<forall> x. ((\<exists> p. elicits p x)) \<longrightarrow> ((\<exists> c. specifies c x)) \<longrightarrow> honorable x)"
  shows "honorable act"
  using assms by blast

lemma a_shared_household_task_would_require_a_fourth_good_if_no_existing_good_included_the_secondary_end:
  fixes household offspring :: "'e"
    and namedGood includedInOffspring :: "'e \<Rightarrow> bool"
  assumes "\<not> includedInOffspring household"
      "namedGood offspring"
      "(\<forall> x. \<not> includedInOffspring x \<longrightarrow> namedGood x)"
  shows "namedGood offspring \<and> namedGood household"
  using assms by blast

lemma charitys_role_in_the_reality_signified_would_require_it_to_replace_fidelity_only_if_the_two_lists_shared_one_principle_of_naming:
  fixes charity :: "'e"
    and perfectsSignifiedUnion belongsInTriad :: "'e \<Rightarrow> bool"
  assumes "perfectsSignifiedUnion charity"
      "(\<forall> x. perfectsSignifiedUnion x \<longrightarrow> belongsInTriad x)"
  shows "belongsInTriad charity"
  using assms by blast

lemma the_justice_of_rendering_a_due_calls_for_an_extra_good_only_if_fidelity_does_not_already_include_it:
  fixes rendersDue :: "'e"
    and owed includedInFidelity needsAnotherGood :: "'e \<Rightarrow> bool"
  assumes "owed rendersDue"
      "\<not> includedInFidelity rendersDue"
      "(\<forall> x. owed x \<longrightarrow> \<not> includedInFidelity x \<longrightarrow> needsAnotherGood x)"
  shows "needsAnotherGood rendersDue"
  using assms by blast

lemma the_unitary_spousal_sign_calls_for_another_good_only_if_unity_is_unaccounted_for_by_both_fidelity_and_sacrament:
  fixes exclusiveUnion :: "'e"
    and required coveredByFidelity coveredBySacrament :: "'e \<Rightarrow> bool"
  assumes "required exclusiveUnion"
      "\<not> coveredByFidelity exclusiveUnion \<and> \<not> coveredBySacrament exclusiveUnion"
  shows "(\<exists> x. required x \<and> \<not> (coveredByFidelity x \<or> coveredBySacrament x))"
  using assms by blast

lemma the_redundancy_argument_depends_on_treating_conjugal_fidelity_as_the_single_eliciting_virtue_of_the_whole_act:
  fixes fidelity :: "'e"
    and oneElicitingVirtue sufficientAlone :: "'e \<Rightarrow> bool"
  assumes "oneElicitingVirtue fidelity"
      "(\<forall> x. oneElicitingVirtue x \<longrightarrow> sufficientAlone x)"
  shows "sufficientAlone fidelity"
  using assms by blast

lemma usefulness_would_exclude_honorableness_only_if_the_two_could_not_be_attributed_in_different_respects:
  fixes offspring :: "'e"
    and useful makesHonorable :: "'e \<Rightarrow> bool"
  assumes "useful offspring"
      "(\<forall> x. useful x \<longrightarrow> \<not> makesHonorable x)"
  shows "\<not> makesHonorable offspring"
  using assms by blast

lemma a_property_cannot_be_the_whole_thing_to_which_it_belongs_so_the_sacramental_good_requires_a_distinct_reading:
  fixes sacramentalGood marriage :: "'e"
    and conditionOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "conditionOf sacramentalGood marriage"
      "(\<forall> x. \<not> conditionOf x x)"
  shows "sacramentalGood \<noteq> marriage"
  using assms by metis

datatype marital_good = GoodOfOffspring | GoodOfFidelity | GoodOfSacrament
datatype marital_good_respect = AgentsEnd | ActsObject | SacredSign
fun respect_of_marital_good :: "marital_good \<Rightarrow> marital_good_respect" where
  "respect_of_marital_good GoodOfOffspring = AgentsEnd" |
  "respect_of_marital_good GoodOfFidelity = ActsObject" |
  "respect_of_marital_good GoodOfSacrament = SacredSign"
fun good_with_respect :: "marital_good_respect \<Rightarrow> marital_good" where
  "good_with_respect AgentsEnd = GoodOfOffspring" |
  "good_with_respect ActsObject = GoodOfFidelity" |
  "good_with_respect SacredSign = GoodOfSacrament"

lemma each_of_the_three_marital_goods_answers_a_distinct_question_about_agent_act_or_signification:
  "(respect_of_marital_good g = r \<longleftrightarrow> g = good_with_respect r) \<and> good_with_respect (respect_of_marital_good g) = g"
  by (cases g; cases r) simp_all

lemma household_cooperation_can_serve_the_good_of_offspring_through_the_intermediate_end_of_education:
  fixes domesticService education offspringGood :: "'e"
    and serves :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "serves domesticService education"
      "serves education offspringGood"
      "(\<forall> x y z. serves x y \<longrightarrow> serves y z \<longrightarrow> serves x z)"
  shows "serves domesticService offspringGood"
  using assms by blast

lemma faith_in_the_sense_of_keeping_a_promise_enters_justice_without_being_identified_with_the_theological_virtue:
  fixes fidelity :: "'e"
    and keepsPromise belongsToJustice theologicalFaith :: "'e \<Rightarrow> bool"
  assumes "keepsPromise fidelity"
      "(\<forall> x. keepsPromise x \<longrightarrow> belongsToJustice x)"
      "\<not> theologicalFaith fidelity"
  shows "belongsToJustice fidelity \<and> \<not> theologicalFaith fidelity"
  using assms by blast

lemma exclusivity_and_rendering_the_due_both_fall_under_fidelity_when_both_belong_to_the_same_promise:
  fixes exclusivity due :: "'e"
    and promised withinFidelity :: "'e \<Rightarrow> bool"
  assumes "promised exclusivity \<and> promised due"
      "(\<forall> x. promised x \<longrightarrow> withinFidelity x)"
  shows "withinFidelity exclusivity \<and> withinFidelity due"
  using assms by blast

lemma unity_can_be_accounted_for_either_by_the_whole_sign_or_by_fidelity_without_adding_a_fourth_marital_good:
  fixes unity :: "'e"
    and underSacramentalSign underFidelity covered :: "'e \<Rightarrow> bool"
  assumes "underSacramentalSign unity \<or> underFidelity unity"
      "(\<forall> x. underSacramentalSign x \<longrightarrow> covered x)"
      "(\<forall> x. underFidelity x \<longrightarrow> covered x)"
  shows "covered unity"
  using assms by blast

lemma a_condition_of_virtuous_activity_can_belong_to_justice_without_being_the_whole_eliciting_virtue:
  fixes fidelity :: "'e"
    and conditionOfVirtue wholeElicitingVirtue :: "'e \<Rightarrow> bool"
  assumes "conditionOfVirtue fidelity \<and> \<not> wholeElicitingVirtue fidelity"
  shows "\<not> ((\<forall> x. conditionOfVirtue x \<longrightarrow> wholeElicitingVirtue x))"
  using assms by blast

lemma an_ordered_use_of_a_useful_end_can_ground_honor_through_reason:
  fixes act :: "'e"
    and seeksUseful rationalOrder honorable :: "'e \<Rightarrow> bool"
  assumes "seeksUseful act \<and> rationalOrder act"
      "(\<forall> x. seeksUseful x \<longrightarrow> rationalOrder x \<longrightarrow> honorable x)"
  shows "seeksUseful act \<and> honorable act"
  using assms by blast

lemma the_sacramental_good_can_name_either_inseparability_or_the_respect_of_signification_distinct_from_marriages_natural_office:
  fixes indivisibility signification :: "'e"
    and signifiesUnion aspectBeyondNaturalOffice :: "'e \<Rightarrow> bool"
  assumes "signifiesUnion indivisibility"
      "signifiesUnion signification \<and> aspectBeyondNaturalOffice signification"
  shows "((\<exists> x. signifiesUnion x)) \<and> ((\<exists> x. signifiesUnion x \<and> aspectBeyondNaturalOffice x))"
  using assms by blast

end
