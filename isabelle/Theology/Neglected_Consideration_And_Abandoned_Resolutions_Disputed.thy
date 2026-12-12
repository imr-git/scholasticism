theory Neglected_Consideration_And_Abandoned_Resolutions_Disputed
  imports Privation_And_The_Kinds_Of_Imprudence_Disputed
begin

lemma an_unrestricted_reading_of_matthews_instruction_would_treat_omitting_consideration_as_divinely_prescribed:
  fixes prescribed fault :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "prescribed omission"
    "\<forall> a. prescribed a \<longrightarrow> \<not> fault a"
  shows "\<not> fault omission"
  using assms by blast

lemma the_objection_assimilates_haste_to_inconsideration_because_inquiry_involves_attending_to_particulars:
  fixes rash omitsConsideration inconsiderate :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. rash a \<longrightarrow> omitsConsideration a"
    "\<forall> a. omitsConsideration a \<longrightarrow> inconsiderate a"
  shows "\<forall> a. rash a \<longrightarrow> inconsiderate a"
  using assms by blast

lemma the_presence_of_consideration_in_speculative_thought_refutes_an_exclusively_practical_reading_of_the_word:
  fixes considers speculative practical :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "considers act \<and> speculative act"
    "\<forall> a. speculative a \<longrightarrow> \<not> practical a"
  shows "\<not> (\<forall> a. considers a \<longrightarrow> practical a)"
  using assms by blast

lemma the_proverbial_direction_to_look_before_stepping_supplies_a_practical_reading_of_attention:
  fixes requiresAttention disregardsRequired opposedToPrecept :: "'a \<Rightarrow> bool"
    and judgmentCase :: "'a"
  assumes "requiresAttention judgmentCase"
    "disregardsRequired judgmentCase"
    "\<forall> a. requiresAttention a \<longrightarrow> disregardsRequired a \<longrightarrow> opposedToPrecept a"
  shows "opposedToPrecept judgmentCase"
  using assms by blast

lemma reassurance_when_there_is_no_opportunity_to_prepare_does_not_release_a_person_who_has_that_opportunity:
  fixes opportunity owesConsideration :: "'a \<Rightarrow> bool"
    and surprising ordinary :: "'a"
  assumes "\<not> opportunity surprising \<and> opportunity ordinary"
    "\<forall> a. opportunity a \<longrightarrow> owesConsideration a"
  shows "owesConsideration ordinary \<and> surprising \<noteq> ordinary"
  using assms by metis

lemma the_judgment_can_be_defective_through_inattention_even_when_the_search_for_options_has_occurred:
  fixes inquiryOccurred attendsToFact wellGrounded :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "inquiryOccurred act"
    "\<not> attendsToFact act"
    "\<forall> a. wellGrounded a \<longrightarrow> attendsToFact a"
  shows "inquiryOccurred act \<and> \<not> wellGrounded act"
  using assms by (rule disregarding_a_required_fact_can_spoil_judgment_even_after_inquiry)

lemma a_general_term_for_consideration_can_be_restricted_to_its_practical_matter_without_claiming_every_exercise_is_practical:
  fixes considers practical specifiedCase :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "specifiedCase act"
    "\<forall> a. specifiedCase a \<longrightarrow> considers a \<and> practical a"
  shows "\<exists> a. considers a \<and> practical a"
  using assms by blast

lemma the_objection_from_difficulty_assigns_failure_to_persist_to_fortitude_and_assumes_exclusive_classification:
  fixes failsToPersist opposesFortitude opposesPrudence :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "failsToPersist act"
    "\<forall> a. failsToPersist a \<longrightarrow> opposesFortitude a"
    "\<forall> a. opposesFortitude a \<longrightarrow> \<not> opposesPrudence a"
  shows "\<not> opposesPrudence act"
  using assms by blast

lemma the_objection_from_james_confuses_an_appetitive_source_of_inconstancy_with_its_whole_formal_classification:
  fixes originatesInJealousy underImprudence :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "originatesInJealousy lapse"
    "\<forall> a. originatesInJealousy a \<longrightarrow> \<not> underImprudence a"
  shows "\<not> underImprudence lapse"
  using assms by blast

lemma the_objection_from_pleasure_or_sorrow_treats_the_kind_of_pressure_as_deciding_whether_reason_is_involved:
  fixes givesWayToPleasure givesWayToSorrow rationalFailure :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "givesWayToPleasure act \<or> givesWayToSorrow act"
    "\<forall> a. givesWayToPleasure a \<longrightarrow> \<not> rationalFailure a"
    "\<forall> a. givesWayToSorrow a \<longrightarrow> \<not> rationalFailure a"
  shows "\<not> rationalFailure act"
  using assms by blast

lemma turning_from_a_judged_greater_good_for_a_lesser_one_fails_the_prudential_order_of_preference:
  fixes better prefers :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and greater lesser :: "'g"
    and ordersRightly :: "bool"
  assumes "better greater lesser"
    "\<not> prefers greater lesser"
    "ordersRightly \<longrightarrow> (\<forall> x y. better x y \<longrightarrow> prefers x y)"
  shows "\<not> ordersRightly"
  using assms by blast

lemma the_special_importance_of_endurance_in_fortitude_can_coexist_with_its_wider_role_across_moral_virtues:
  fixes moral requiresPersistence greatestPressure :: "'h \<Rightarrow> bool"
    and fortitude :: "'h"
  assumes "moral fortitude"
    "\<forall> h. moral h \<longrightarrow> requiresPersistence h"
    "greatestPressure fortitude"
  shows "requiresPersistence fortitude \<and> greatestPressure fortitude"
  using assms by blast

lemma envy_or_anger_can_begin_a_withdrawal_in_appetite_while_reason_completes_the_abandonment_of_a_resolution:
  fixes passionOrigin rationalAbandonment inconstant :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "passionOrigin episode \<and> rationalAbandonment episode"
    "\<forall> a. rationalAbandonment a \<longrightarrow> inconstant a"
  shows "passionOrigin episode \<and> inconstant episode"
  using assms by blast

lemma an_agent_can_retain_a_resolution_under_pleasure_or_sorrow_despite_contrary_appetitive_pressure:
  fixes movedByDesire movedBySorrow holdsJudgment :: "'p \<Rightarrow> bool"
    and continent persevering :: "'p"
  assumes "movedByDesire continent \<and> holdsJudgment continent"
    "movedBySorrow persevering \<and> holdsJudgment persevering"
  shows "(\<exists> p. movedByDesire p \<and> holdsJudgment p) \<and> (\<exists> p. movedBySorrow p \<and> holdsJudgment p)"
  using assms by blast

lemma the_argument_from_envy_excludes_a_second_source_of_inconstancy_only_under_uniqueness_of_source:
  fixes sourceOfInconstancy :: "'v \<Rightarrow> bool"
    and envy lust :: "'v"
  assumes "sourceOfInconstancy envy"
    "\<forall> x y. sourceOfInconstancy x \<longrightarrow> sourceOfInconstancy y \<longrightarrow> x = y"
    "envy \<noteq> lust"
  shows "\<not> sourceOfInconstancy lust"
  using assms by blast

lemma the_argument_from_james_and_gregory_involves_a_causal_chain_from_greed_through_duplicity_to_inconstancy:
  fixes contributes :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and greed duplicity inconstancy :: "'v"
  assumes "contributes greed duplicity"
    "contributes duplicity inconstancy"
  shows "\<exists> v. contributes greed v \<and> contributes v inconstancy"
  using assms by blast

lemma the_objection_assumes_greater_proximity_to_reason_entails_greater_capacity_to_disrupt_it:
  fixes closerToReason greaterDisruption :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and spiritual bodily :: "'v"
  assumes "closerToReason spiritual bodily"
    "\<forall> x y. closerToReason x y \<longrightarrow> greaterDisruption x y"
  shows "greaterDisruption spiritual bodily"
  using assms by blast

lemma gregorys_classification_attributes_faults_of_prudential_direction_to_lust_as_a_source:
  fixes namedByGregory prudentialDefect :: "'v \<Rightarrow> bool"
    and inconstancy :: "'v"
  assumes "namedByGregory inconstancy"
    "prudentialDefect inconstancy"
  shows "\<exists> v. namedByGregory v \<and> prudentialDefect v"
  using assms by blast

lemma partial_attention_to_a_judgment_and_complete_inattention_can_distinguish_two_causal_routes:
  fixes attendsAtAll causesLapse :: "'a \<Rightarrow> bool"
    and anger desire :: "'a"
  assumes "attendsAtAll anger \<and> causesLapse anger"
    "\<not> attendsAtAll desire \<and> causesLapse desire"
  shows "causesLapse anger \<and> causesLapse desire \<and> anger \<noteq> desire"
  using assms by metis

lemma double_mindedness_in_the_sense_of_fickleness_can_be_present_without_the_intention_to_deceive:
  fixes unstable intendsDeceit doubleMinded :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "unstable person"
    "\<not> intendsDeceit person"
    "\<forall> p. unstable p \<longrightarrow> doubleMinded p"
  shows "doubleMinded person \<and> \<not> intendsDeceit person"
  using assms by blast

lemma an_absorbing_attraction_can_impair_deliberation_by_removing_attention_needed_for_practical_comparison:
  fixes absorbed availableAttention deliberate :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "absorbed episode"
    "\<forall> a. absorbed a \<longrightarrow> \<not> availableAttention a"
    "\<forall> a. deliberate a \<longrightarrow> availableAttention a"
  shows "\<not> deliberate episode"
  using assms by (rule capture_by_sensible_pleasure_can_impede_practical_judgment)

end
