theory Apparent_Prudence_Ends_And_Truthfulness_Disputed
  imports Solicitude_Omission_And_The_Gravity_Of_Negligence_Disputed Prudence_And_Its_Counterfeits
begin

lemma the_argument_from_the_nobility_of_prudence_assumes_a_qualified_use_of_its_name_inherits_the_virtues_praise:
  fixes namedPrudent trueVirtue sinful :: "'h \<Rightarrow> bool"
    and carnalPrudence :: "'h"
  assumes "namedPrudent carnalPrudence"
    "\<forall> h. namedPrudent h \<longrightarrow> trueVirtue h"
    "\<forall> h. trueVirtue h \<longrightarrow> \<not> sinful h"
  shows "\<not> sinful carnalPrudence"
  using assms by blast

lemma licensing_love_of_the_body_licenses_its_status_as_ultimate_only_under_a_further_principle:
  fixes mayLove mayMakeUltimate :: "'g \<Rightarrow> bool"
    and bodilyGood :: "'g"
  assumes "mayLove bodilyGood"
    "\<forall> g. mayLove g \<longrightarrow> mayMakeUltimate g"
  shows "mayMakeUltimate bodilyGood"
  using assms by blast

lemma the_objection_from_the_names_of_temptations_assumes_symmetry_among_corresponding_habit_names:
  fixes hasPrudenceName :: "'t \<Rightarrow> bool"
    and flesh devil :: "'t"
  assumes "\<not> hasPrudenceName devil"
    "hasPrudenceName flesh \<longrightarrow> hasPrudenceName devil"
  shows "\<not> hasPrudenceName flesh"
  using assms by blast

lemma the_reading_of_romans_and_wisdom_links_enmity_toward_god_with_iniquity:
  fixes inimical sinful :: "'h \<Rightarrow> bool"
    and carnalPrudence :: "'h"
  assumes "inimical carnalPrudence"
    "\<forall> h. inimical h \<longrightarrow> sinful h"
  shows "sinful carnalPrudence"
  using assms by blast

lemma a_qualified_name_may_refer_to_forethought_ordered_to_a_bad_end_without_ascribing_the_full_virtue:
  fixes forethought orderedToBad trueVirtue :: "'h \<Rightarrow> bool"
    and apparentPrudence :: "'h"
  assumes "forethought apparentPrudence \<and> orderedToBad apparentPrudence"
    "\<forall> h. trueVirtue h \<longrightarrow> \<not> orderedToBad h"
  shows "forethought apparentPrudence \<and> \<not> trueVirtue apparentPrudence"
  using assms by blast

lemma the_instrumental_order_of_the_bodily_good_is_compatible_with_loving_it_and_excludes_its_finality_in_that_respect:
  fixes subordinate :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and bodily operation :: "'g \<Rightarrow> bool"
    and bodyGood :: "'g"
  assumes "bodily bodyGood"
    "\<forall> b. bodily b \<longrightarrow> (\<exists> act. operation act \<and> subordinate b act)"
  shows "\<not> final_good subordinate bodyGood"
proof (rule bodily_goods_instrumental[where bodily=bodily and operation=operation])
  show "bodily bodyGood" by (rule assms(1))
  show "\<And>x. bodily x \<Longrightarrow> \<exists>act. operation act \<and> subordinate x act" using assms(2) by blast
qed

lemma a_suggestion_and_the_good_proposed_by_it_have_different_relations_to_prudential_language:
  fixes suggests proposedAsEnd :: "'e \<Rightarrow> bool"
    and suggester worldlyGood :: "'e"
  assumes "suggests suggester \<and> \<not> proposedAsEnd suggester"
    "proposedAsEnd worldlyGood"
  shows "suggests suggester \<and> proposedAsEnd worldlyGood \<and> suggester \<noteq> worldlyGood"
  using assms by metis

lemma taking_romans_as_describing_a_contemptuous_rebellion_yields_the_grave_case:
  fixes notSubject contemptuous mortal :: "'h \<Rightarrow> bool"
    and carnalPrudence :: "'h"
  assumes "notSubject carnalPrudence"
    "\<forall> h. notSubject h \<longrightarrow> contemptuous h"
    "\<forall> h. contemptuous h \<longrightarrow> mortal h"
  shows "mortal carnalPrudence"
  using assms by blast

lemma the_argument_for_irremissibility_requires_transferring_the_habits_incompatibility_to_every_future_state_of_its_bearer:
  fixes presentlyResists canConvert againstSpirit :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "presentlyResists person"
    "\<forall> p. presentlyResists p \<longrightarrow> \<not> canConvert p"
    "\<forall> p. \<not> canConvert p \<longrightarrow> againstSpirit p"
  shows "againstSpirit person"
  using assms by blast

lemma the_objection_from_rank_transfers_the_dignity_of_prudence_to_the_gravity_of_every_act_opposed_to_it:
  fixes principal :: "'h \<Rightarrow> bool"
    and opposes :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and grave :: "'a \<Rightarrow> bool"
    and prudence :: "'h"
    and act :: "'a"
  assumes "principal prudence"
    "opposes act prudence"
    "\<forall> a h. principal h \<longrightarrow> opposes a h \<longrightarrow> grave a"
  shows "grave act"
  using assms by blast

lemma a_moderating_aspect_of_bodily_care_does_not_by_itself_establish_mortal_gravity:
  fixes mitigates ofItselfMortal :: "'a \<Rightarrow> bool"
    and care :: "'a"
  assumes "mitigates care"
    "\<forall> a. mitigates a \<longrightarrow> \<not> ofItselfMortal a"
  shows "\<not> ofItselfMortal care"
  using assms by blast

lemma making_bodily_good_an_independent_ultimate_end_excludes_another_ultimate_good_outside_it:
  fixes ultimate desired :: "'g \<Rightarrow> bool"
    and within :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and bodilyGood divineGood :: "'g"
  assumes "\<forall> g. ultimate g \<longrightarrow> desired g"
    "\<forall> g. ultimate g \<longrightarrow> (\<forall> x. desired x \<longrightarrow> within x g)"
    "ultimate bodilyGood"
    "\<not> within divineGood bodilyGood"
  shows "\<not> ultimate divineGood"
proof (rule no_independent_last_ends[where desired=desired and within_good=within and x=bodilyGood])
  show "\<And>g. ultimate g \<Longrightarrow> desired g" using assms(1) by blast
  show "\<And>g x. ultimate g \<Longrightarrow> desired x \<Longrightarrow> within x g" using assms(2) by blast
  show "ultimate bodilyGood" by (rule assms(3))
  show "\<not> within divineGood bodilyGood" by (rule assms(4))
qed

datatype disposition_time = EarlierState | LaterState
lemma incompatibility_of_a_disposition_with_submission_does_not_imply_the_bearer_cannot_change:
  "\<exists>resisting receptive :: disposition_time \<Rightarrow> bool.
    (\<forall>t. resisting t \<longrightarrow> \<not> receptive t) \<and> resisting EarlierState \<and> receptive LaterState"
  by (intro exI[where x="\<lambda>t. t = EarlierState"] exI[where x="\<lambda>t. t = LaterState"]) simp

lemma opposition_to_prudence_admits_degrees_when_the_order_of_the_whole_life_is_not_altered_in_every_case:
  fixes disordered grave :: "'a \<Rightarrow> bool"
    and lesserFault :: "'a"
  assumes "disordered lesserFault \<and> \<not> grave lesserFault"
  shows "\<not> (\<forall> a. disordered a \<longrightarrow> grave a)"
  using assms by blast

lemma the_objection_from_proverbs_presumes_that_the_craftiness_commended_to_the_young_has_the_same_sense_as_the_moral_fault:
  fixes commended moralFault :: "'h \<Rightarrow> bool"
    and sagacity :: "'h"
  assumes "commended sagacity"
    "\<forall> h. commended h \<longrightarrow> \<not> moralFault h"
  shows "\<not> moralFault sagacity"
  using assms by blast

lemma dividing_only_by_the_goodness_of_the_end_can_exclude_another_fault_only_if_the_means_make_no_independent_difference:
  fixes goodEnd specialFault :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "goodEnd act \<or> \<not> goodEnd act"
    "goodEnd act \<longrightarrow> \<not> specialFault act"
    "\<not> goodEnd act \<longrightarrow> \<not> specialFault act"
  shows "\<not> specialFault act"
  using assms by blast

lemma overlap_between_worldly_prudence_and_cunning_identifies_them_only_if_a_common_instance_is_sufficient_for_identity:
  fixes includesAct :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and worldlyPrudence cunning :: "'h"
    and dishonestAct :: "'a"
  assumes "includesAct worldlyPrudence dishonestAct"
    "includesAct cunning dishonestAct"
    "\<forall> x y a. includesAct x a \<longrightarrow> includesAct y a \<longrightarrow> x = y"
  shows "worldlyPrudence = cunning"
  using assms by blast

lemma pauls_renunciation_of_cunning_in_second_corinthians_supplies_its_unfavorable_moral_use:
  fixes renouncedByPaul morallyDisapproved :: "'h \<Rightarrow> bool"
    and cunning :: "'h"
  assumes "renouncedByPaul cunning"
    "\<forall> h. renouncedByPaul h \<longrightarrow> morallyDisapproved h"
  shows "morallyDisapproved cunning"
  using assms by blast

lemma one_term_can_have_a_favorable_extended_use_and_an_unfavorable_proper_use_in_different_texts:
  fixes commended :: "'h \<Rightarrow> bool"
    and proverbsUse paulineUse :: "'h"
  assumes "commended proverbsUse"
    "\<not> commended paulineUse"
  shows "proverbsUse \<noteq> paulineUse"
  using assms by metis

lemma a_good_end_does_not_remove_the_moral_defect_of_false_means:
  fixes goodEnd falseMeans soundPractice :: "'a \<Rightarrow> bool"
    and course :: "'a"
  assumes "goodEnd course"
    "falseMeans course"
    "\<forall> a. soundPractice a \<longrightarrow> \<not> falseMeans a"
  shows "goodEnd course \<and> \<not> soundPractice course"
  using assms by (rule a_bad_end_and_false_means_are_independent_sources_of_misjudgment)

lemma gregorys_broad_description_can_include_cunning_without_making_every_counterfeit_of_prudence_that_specific_fault:
  fixes worldlyPrudence cunning :: "'a \<Rightarrow> bool"
    and otherCase :: "'a"
  assumes "\<forall> a. cunning a \<longrightarrow> worldlyPrudence a"
    "worldlyPrudence otherCase \<and> \<not> cunning otherCase"
  shows "(\<forall> a. cunning a \<longrightarrow> worldlyPrudence a) \<and> \<not> (\<forall> a. worldlyPrudence a \<longrightarrow> cunning a)"
  using assms by blast

lemma taking_pauls_language_literally_as_an_example_of_his_own_deceit_would_undermine_an_unqualified_exclusion:
  fixes calledDeceitful mortalFault :: "'p \<Rightarrow> bool"
    and paul :: "'p"
  assumes "calledDeceitful paul"
    "\<not> mortalFault paul"
  shows "\<not> (\<forall> p. calledDeceitful p \<longrightarrow> mortalFault p)"
  using assms by blast

lemma restricting_deceit_to_spoken_signs_and_cunning_to_reason_excludes_connection_only_if_intention_and_expression_cannot_be_related:
  fixes verbal rational connectedToCunning :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "verbal utterance"
    "\<forall> a. verbal a \<longrightarrow> \<not> rational a"
    "\<forall> a. connectedToCunning a \<longrightarrow> rational a"
  shows "\<not> connectedToCunning utterance"
  using assms by blast

lemma the_objection_from_proverbs_infers_a_counterexample_only_if_every_wrong_intention_counts_as_deceit:
  fixes intendsWrong deceit cunning :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "intendsWrong act \<and> \<not> cunning act"
    "\<forall> a. intendsWrong a \<longrightarrow> deceit a"
  shows "\<not> (\<forall> a. deceit a \<longrightarrow> cunning a)"
  using assms by blast

lemma ephesians_places_intention_to_mislead_within_the_moral_description_shared_by_deceit_and_cunning:
  fixes directedToward :: "'h \<Rightarrow> 'e \<Rightarrow> bool"
    and cunning deceit :: "'h"
    and error :: "'e"
  assumes "directedToward cunning error"
    "directedToward deceit error"
  shows "\<exists> e. directedToward cunning e \<and> directedToward deceit e"
  using assms by blast

lemma the_extended_use_of_deceit_in_a_text_need_not_be_the_moral_description_of_a_deliberately_dishonest_act:
  fixes calledDeceit morallyDishonest :: "'h \<Rightarrow> bool"
    and extendedUse :: "'h"
  assumes "calledDeceit extendedUse"
    "\<not> morallyDishonest extendedUse"
  shows "\<not> (\<forall> h. calledDeceit h \<longrightarrow> morallyDishonest h)"
  using assms by blast

lemma the_psalm_and_sirach_allow_different_uses_of_the_word_deceit_about_signs_and_inward_intention:
  fixes calledDeceit inward :: "'a \<Rightarrow> bool"
    and expression intention :: "'a"
  assumes "calledDeceit expression \<and> \<not> inward expression"
    "calledDeceit intention \<and> inward intention"
  shows "calledDeceit expression \<and> calledDeceit intention \<and> expression \<noteq> intention"
  using assms by metis

lemma a_frequent_connection_between_wrongdoing_and_deceit_is_compatible_with_exceptions:
  fixes wrongdoing deceit :: "'a \<Rightarrow> bool"
    and deceptive openWrong :: "'a"
  assumes "wrongdoing deceptive \<and> deceit deceptive"
    "wrongdoing openWrong \<and> \<not> deceit openWrong"
  shows "(\<exists> a. wrongdoing a \<and> deceit a) \<and> \<not> (\<forall> a. wrongdoing a \<longrightarrow> deceit a)"
  using assms by blast

end
