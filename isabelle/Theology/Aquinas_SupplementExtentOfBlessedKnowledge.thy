theory Aquinas_SupplementExtentOfBlessedKnowledge
  imports Aquinas_SupplementSeeingGodInCreatedThings Human_Knowledge Lombard_Fullness_And_Scope_Of_Wisdom_Arguments
begin

lemma isidores_angelic_foreknowledge_transfers_to_the_blessed_only_over_the_same_domain_and_under_an_epistemic_reading_of_equality:
  fixes angel saint :: "'person"
    and occurs :: "'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. occurs k \<longrightarrow> knows angel k"
    "\<forall> k. knows angel k \<longrightarrow> knows saint k"
  shows "\<forall> k. occurs k \<longrightarrow> knows saint k"
  using assms by auto

lemma knowing_the_knower_of_everything_gives_knowledge_of_everything_only_under_a_transmission_rule:
  fixes god saint :: "'person"
    and knowsPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knowsPerson saint god"
    "\<forall> k. knows god k"
    "\<forall> k. knowsPerson saint god \<longrightarrow> knows god k \<longrightarrow> knows saint k"
  shows "\<forall> k. knows saint k"
  using assms by auto

lemma greater_capacity_after_knowing_the_highest_does_not_yield_actual_knowledge_without_a_further_step:
  fixes lesser accessible known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. lesser k \<longrightarrow> accessible k"
    "\<forall> k. accessible k \<longrightarrow> known k"
  shows "\<forall> k. lesser k \<longrightarrow> known k"
  using assms by auto

lemma the_absence_of_excessive_difficulty_entails_universal_knowledge_only_if_there_are_no_other_impediments:
  fixes created exceeds known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. created k \<longrightarrow> \<not> exceeds k"
    "\<forall> k. \<not> known k \<longrightarrow> exceeds k"
  shows "\<forall> k. created k \<longrightarrow> known k"
  using assms by auto

lemma perfection_of_the_possible_intellect_implies_universal_actualization_only_under_an_exhaustive_criterion_of_perfection:
  fixes capable known :: "'kind \<Rightarrow> bool"
    and imperfect :: "bool"
  assumes "\<forall> k. capable k"
    "\<not> imperfect"
    "\<forall> k. capable k \<longrightarrow> \<not> known k \<longrightarrow> imperfect"
  shows "\<forall> k. known k"
  using assms by auto

lemma the_mirror_inference_requires_every_reflected_thing_to_be_visible_to_anyone_who_sees_the_mirror:
  fixes creature represented seen :: "'kind \<Rightarrow> bool"
    and seesMirror :: "bool"
  assumes "seesMirror"
    "\<forall> k. creature k \<longrightarrow> represented k"
    "\<forall> k. seesMirror \<longrightarrow> represented k \<longrightarrow> seen k"
  shows "\<forall> k. creature k \<longrightarrow> seen k"
  using assms by auto

lemma the_promise_to_satisfy_desire_entails_every_item_of_knowledge_only_on_a_distributive_reading_of_natural_desire:
  fixes desired known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. desired k"
    "\<forall> k. desired k \<longrightarrow> known k"
  shows "\<forall> k. known k"
  using assms by auto

lemma removal_of_every_penalty_eliminates_all_nescience_only_if_every_failure_to_know_is_penal:
  fixes known penal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. \<not> known k \<longrightarrow> penal k"
    "\<forall> k. \<not> penal k"
  shows "\<forall> k. known k"
  using assms by auto

lemma christlike_conformity_confers_an_equal_scope_of_knowledge_only_if_the_likeness_preserves_each_item:
  fixes christ saint :: "'person"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and actual :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. actual k \<longrightarrow> knows christ k"
    "\<forall> k. knows christ k \<longrightarrow> knows saint k"
  shows "\<forall> k. actual k \<longrightarrow> knows saint k"
  using assms by auto

lemma representation_of_everything_in_the_divine_form_yields_knowledge_of_each_only_if_each_is_apprehended_in_that_respect:
  fixes represented received known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. represented k"
    "\<forall> k. represented k \<longrightarrow> received k"
    "\<forall> k. received k \<longrightarrow> known k"
  shows "\<forall> k. known k"
  using assms by auto

lemma a_comparison_with_the_agent_intellect_presupposes_the_same_proportion_to_the_possible_intellect:
  fixes agentDomain divineDomain received known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. agentDomain k \<longrightarrow> divineDomain k"
    "\<forall> k. divineDomain k \<longrightarrow> received k"
    "\<forall> k. received k \<longrightarrow> known k"
  shows "(\<forall> k. divineDomain k \<longrightarrow> known k) \<and> (\<forall> k. agentDomain k \<longrightarrow> known k)"
  using assms by auto

lemma the_end_of_new_instruction_implies_no_remaining_unknown_only_if_every_unknown_would_continue_to_generate_instruction:
  fixes known taught :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. \<not> taught k"
    "\<forall> k. \<not> known k \<longrightarrow> taught k"
  shows "\<forall> k. known k"
  using assms by auto

lemma an_angel_who_sees_god_and_can_still_be_taught_is_a_counterexample_to_the_universal_claim:
  fixes angel :: "'person"
    and lesson :: "'kind"
    and sees :: "'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sees angel"
    "\<not> knows angel lesson"
  shows "\<not> (\<forall> p. sees p \<longrightarrow> (\<forall> k. knows p k))"
  using assms by auto

lemma johns_measureless_gift_selects_christ_if_exhaustive_knowledge_in_the_word_requires_that_gift:
  fixes christ :: "'person"
    and unmeasured exhaustive :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. unmeasured p \<longrightarrow> p = christ"
    "\<forall> p. exhaustive p \<longrightarrow> unmeasured p"
  shows "\<forall> p. exhaustive p \<longrightarrow> p = christ"
  using assms by auto

lemma strictly_greater_knowledge_of_effects_suffices_to_refute_universal_scope_for_every_seer:
  fixes high low :: "'person"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and sees :: "'person \<Rightarrow> bool"
  assumes "sees low"
    "\<exists> k. knows high k \<and> \<not> knows low k"
  shows "\<not> (\<forall> p. sees p \<longrightarrow> (\<forall> k. knows p k))"
  using assms by auto

lemma the_earlier_limit_on_comprehension_excludes_knowledge_of_every_possible_divine_effect_for_each_creature:
  fixes saint :: "'person"
    and created comprehends :: "'person \<Rightarrow> bool"
    and possible :: "'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. (\<forall> k. possible k \<longrightarrow> knows p k) \<longrightarrow> comprehends p"
    "\<forall> p. created p \<longrightarrow> \<not> comprehends p"
    "created saint"
  shows "\<exists> k. possible k \<and> \<not> knows saint k"
  using all_possible_effects_would_comprehend_power[where created=created and comprehends=comprehends and possibleEffect=possible and seen=knows, OF assms(1,2)] assms(3) by blast

lemma the_judicial_scope_of_christs_human_knowledge_includes_actual_things_without_exhausting_divine_power:
  fixes christ :: "'person"
    and created comprehends :: "'person \<Rightarrow> bool"
    and actual createdPossible possible judges :: "'kind \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "created christ"
    "\<forall> e. actual e \<longrightarrow> judges e"
    "\<forall> e. judges e \<longrightarrow> knows christ e"
    "\<forall> e. createdPossible e \<longrightarrow> knows christ e"
    "\<forall> p. (\<forall> e. possible e \<longrightarrow> knows p e) \<longrightarrow> comprehends p"
    "\<forall> p. created p \<longrightarrow> \<not> comprehends p"
  shows "(\<forall> e. actual e \<longrightarrow> knows christ e) \<and> (\<exists> e. possible e \<and> \<not> actual e \<and> \<not> knows christ e)"
  using the_judges_scope_and_unactualized_divine_possibilities[where christ=christ and created=created and comprehends=comprehends and actual=actual and created_possible=createdPossible and possible=possible and judges=judges and knows=knows, OF assms(1) assms(2)[rule_format] assms(3)[rule_format] assms(4)[rule_format] assms(5,6)] by blast

lemma present_angelic_learning_is_consistent_with_a_final_state_where_everyone_knows_every_actual_thing:
  shows "\<exists>knows::nat \<Rightarrow> nat \<Rightarrow> bool. (\<exists> e. \<not> knows 0 e) \<and> (\<forall> e. knows 1 e)"
  by (rule exI[where x="\<lambda>t::nat. \<lambda>e::nat. t=1"], simp)

lemma equal_coverage_of_objects_does_not_require_equal_clarity_about_their_intelligible_aspects:
  fixes higher lower :: "'person"
    and item :: "'kind"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and clarity :: "'person \<Rightarrow> 'kind \<Rightarrow> nat"
  assumes "\<forall> k. knows lower k \<longleftrightarrow> knows higher k"
    "clarity lower item < clarity higher item"
  shows "(\<forall> k. knows lower k \<longleftrightarrow> knows higher k) \<and> \<not> (\<forall> k. clarity lower k = clarity higher k)"
  using coextensive_knowledge_does_not_require_equal_clarity_of_knowing[where god=higher and soul=lower and object=item and knows=knows and clarity=clarity, OF assms] .

lemma universal_sufficiency_of_the_medium_can_coexist_with_a_receiver_missing_one_object:
  fixes item :: "'kind"
    and represented received known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. represented k"
    "\<not> received item"
    "\<forall> k. known k \<longrightarrow> received k"
  shows "\<exists> k. represented k \<and> \<not> known k"
  using assms by auto

lemma greater_intellectual_reach_can_still_have_a_finite_bound:
  fixes earlier later :: "nat"
  assumes "earlier < later"
  shows "earlier < later \<and> (\<exists> k. later < k)"
  using assms by (meson lessI)

lemma an_amendable_lack_of_presentation_explains_unknown_objects_even_when_the_objects_are_within_capacity:
  fixes stone :: "'kind"
    and withinRange presented known :: "'kind \<Rightarrow> bool"
  assumes "withinRange stone \<and> \<not> presented stone"
    "\<forall> k. known k \<longrightarrow> presented k"
  shows "\<exists> k. withinRange k \<and> \<not> known k"
  using assms by auto

lemma possession_of_the_final_intellectual_good_can_suffice_despite_the_absence_of_a_subordinate_perfection:
  fixes saint :: "'person"
    and seesGod blessed knowsCreature :: "'person \<Rightarrow> bool"
  assumes "seesGod saint"
    "\<forall> p. seesGod p \<longrightarrow> blessed p"
    "\<not> knowsCreature saint"
  shows "blessed saint \<and> \<not> knowsCreature saint"
  using assms by auto

lemma a_voluntary_mirror_can_represent_an_item_without_manifesting_it_to_this_observer:
  fixes item :: "'kind"
    and represented shown seen :: "'kind \<Rightarrow> bool"
  assumes "represented item"
    "\<not> shown item"
    "\<forall> k. seen k \<longrightarrow> shown k"
  shows "\<exists> k. represented k \<and> \<not> seen k"
  using assms by auto

lemma satisfaction_by_the_final_object_does_not_distribute_knowledge_over_each_subordinate_good:
  fixes saint :: "'person"
    and item :: "'kind"
    and seesGod fulfilled :: "'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "seesGod saint"
    "\<forall> p. seesGod p \<longrightarrow> fulfilled p"
    "\<not> knows saint item"
  shows "fulfilled saint \<and> \<not> (\<forall> k. knows saint k)"
  using assms by auto

lemma an_unknown_item_can_be_outside_the_set_of_things_one_is_obliged_to_know:
  fixes required known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. required k \<longrightarrow> known k"
    "\<exists> k. \<not> known k"
  shows "\<exists> k. \<not> known k \<and> \<not> required k"
  using assms by auto

lemma a_common_kind_of_glory_allows_unequal_degrees_of_brightness_or_knowledge:
  fixes saint christ :: "nat"
  assumes "0 < saint"
    "saint < christ"
  shows "(0 < saint \<and> 0 < christ) \<and> saint \<noteq> christ"
  using assms by auto

lemma an_essence_representing_everything_can_be_received_under_only_some_of_its_representative_aspects:
  fixes aspect :: "'kind"
    and represented received :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. represented k"
    "\<not> received aspect"
  shows "\<not> (\<forall> k. represented k \<longrightarrow> received k)"
  using assms by auto

lemma the_range_of_a_proportioned_agent_and_patient_does_not_bound_the_range_of_an_incommensurate_agent:
  fixes extra :: "'kind"
    and activeNatural passiveNatural divine human :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. activeNatural k \<longleftrightarrow> passiveNatural k"
    "divine extra \<and> \<not> human extra"
  shows "(\<forall> k. activeNatural k \<longleftrightarrow> passiveNatural k) \<and> \<not> (\<forall> k. divine k \<longrightarrow> human k)"
  using assms by auto

lemma a_set_of_truths_can_be_completely_known_by_a_stable_illumination_without_all_being_seen_in_the_word:
  fixes actual inWord communicated known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. actual k \<longrightarrow> inWord k \<or> communicated k"
    "\<forall> k. inWord k \<longrightarrow> known k"
    "\<forall> k. communicated k \<longrightarrow> known k"
    "\<exists> k. actual k \<and> \<not> inWord k"
  shows "(\<forall> k. actual k \<longrightarrow> known k) \<and> \<not> (\<forall> k. actual k \<longrightarrow> inWord k)"
  using assms by blast

end
