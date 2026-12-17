theory Aquinas_WhatCreatedEffectsCanEstablishAboutDivinePersons
  imports Lombard_Created_Vestige_Arguments Lombard_Trinitarian_Witness_Arguments Aquinas_PersonalExclusionsInScriptureAndPrayer
begin

lemma a_philosophical_three_a_word_and_a_return_of_love_count_as_personal_knowledge_only_under_an_identification_of_senses:
  fixes philosopher :: "'person"
    and word personalOrigin :: "'kind"
    and grasps :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and corresponds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "grasps philosopher word \<and> corresponds word personalOrigin"
    "\<forall> p k j. grasps p k \<longrightarrow> corresponds k j \<longrightarrow> grasps p j"
  shows "grasps philosopher personalOrigin \<and> (\<exists> k. grasps philosopher k \<and> corresponds k personalOrigin)"
  using assms by blast

lemma failing_at_a_third_sign_does_not_entail_demonstrating_two_persons_without_two_further_identifications:
  fixes first second third :: "'kind"
    and father son :: "'person"
    and performs :: "'kind \<Rightarrow> bool"
    and indicates :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> bool"
  assumes "performs first \<and> performs second \<and> \<not> performs third"
    "indicates first father \<and> indicates second son"
    "\<forall> k p. performs k \<longrightarrow> indicates k p \<longrightarrow> knows p"
    "father \<noteq> son"
  shows "(\<exists> p q. knows p \<and> knows q \<and> p \<noteq> q) \<and> \<not> performs third"
  using assms by blast

lemma the_existence_of_a_necessary_reason_and_its_discovery_by_a_human_inquirer_are_separate_claims:
  fixes reason :: "'kind"
    and necessary accessible :: "'kind \<Rightarrow> bool"
  assumes "necessary reason"
    "\<forall> k. necessary k \<longrightarrow> \<not> accessible k"
  shows "(\<exists> k. necessary k) \<and> \<not> (\<exists> k. necessary k \<and> accessible k)"
  using assms by blast

lemma the_nonsuperfluity_of_revelation_entails_natural_access_only_under_a_rule_identifying_its_purpose_with_demonstration:
  fixes mystery :: "'kind"
    and taught useful discoverable :: "'kind \<Rightarrow> bool"
  assumes "taught mystery \<and> useful mystery"
    "\<forall> k. taught k \<longrightarrow> \<not> discoverable k \<longrightarrow> \<not> useful k"
  shows "discoverable mystery \<and> (\<exists> k. taught k \<and> useful k)"
  using assms by blast

lemma an_unresolved_mode_of_generation_blocks_a_method_required_to_reach_each_distinguishing_origin:
  fixes investigator :: "'person"
    and generation :: "'kind"
    and explains :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and establishesTrinity :: "'person \<Rightarrow> bool"
  assumes "\<not> explains investigator generation"
    "\<forall> p. establishesTrinity p \<longrightarrow> explains p generation"
  shows "\<not> establishesTrinity investigator \<and> \<not> (\<forall> p k. \<not> explains p k \<longrightarrow> establishesTrinity p)"
  using assms by blast

lemma the_inference_from_a_created_effect_cannot_single_out_a_personal_property_when_its_causal_power_is_common:
  fixes production origin :: "'kind"
    and natural byEffects shared personal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. natural k \<longrightarrow> byEffects k"
    "\<forall> k. byEffects k \<longrightarrow> shared k"
    "\<forall> k. personal k \<longrightarrow> \<not> shared k"
    "natural production \<and> personal origin"
  shows "(shared production \<and> \<not> natural origin) \<and> (\<forall> k. personal k \<longrightarrow> \<not> natural k)"
  proof -
  note h = natural_knowledge_reaches_common_causality[where byEffects=byEffects and properToPerson=personal and shared=shared, OF assms(2,3)]
  show ?thesis using h assms(1,2,4) by blast
qed

lemma a_created_vestige_can_be_recognized_without_either_revelatory_route_to_sufficient_personal_knowledge:
  fixes observer :: "'kind"
    and vestige taught inspired sufficient :: "'kind \<Rightarrow> bool"
  assumes "vestige observer"
    "\<not> taught observer"
    "\<not> inspired observer"
    "\<forall> p. sufficient p \<longrightarrow> taught p \<or> inspired p"
  shows "(\<exists> p. vestige p \<and> \<not> sufficient p) \<and> \<not> (\<forall> p. vestige p \<longrightarrow> sufficient p)"
  using recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge[where observer=observer and seesVestige=vestige and instructed=taught and inspired=inspired and sufficient=sufficient, OF assms] by blast

lemma a_shared_scriptural_authority_can_warrant_faith_even_when_one_hearer_cannot_supply_a_natural_defense:
  fixes mystery :: "'kind"
    and learner questioner :: "'person"
    and attested believed :: "'kind \<Rightarrow> bool"
    and grasps :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "attested mystery"
    "\<forall> k. attested k \<longrightarrow> believed k"
    "\<not> grasps questioner mystery"
    "grasps learner mystery"
  shows "believed mystery \<and> (\<exists> p. grasps p mystery) \<and> \<not> (\<forall> k. believed k \<longrightarrow> (\<forall> p. grasps p k))"
  using scriptural_warrant_for_a_doctrine_does_not_depend_on_every_hearer_finding_its_defense[where article=mystery and questioner=questioner and learner=learner and scripturallyAttested=attested and heldInFaith=believed and graspsDefense=grasps, OF assms] by blast

lemma the_failure_of_a_proposed_demonstration_does_not_establish_impossibility_when_a_coherent_case_remains:
  fixes withClaim withoutClaim :: "'kind"
    and meetsAssumptions claim :: "'kind \<Rightarrow> bool"
  assumes "meetsAssumptions withClaim \<and> claim withClaim"
    "meetsAssumptions withoutClaim \<and> \<not> claim withoutClaim"
  shows "\<not> (\<forall> k. meetsAssumptions k \<longrightarrow> claim k) \<and> \<not> (\<forall> k. meetsAssumptions k \<longrightarrow> \<not> claim k)"
  using assms by blast

lemma a_threefold_act_of_worship_does_not_count_three_subjects_of_worship:
  fixes first middle last :: "'kind"
    and addressedTo :: "'kind \<Rightarrow> 'kind"
    and objectOfWorship :: "'kind"
  assumes "first \<noteq> middle \<and> middle \<noteq> last \<and> first \<noteq> last"
    "addressedTo first = objectOfWorship \<and> addressedTo middle = objectOfWorship \<and> addressedTo last = objectOfWorship"
  shows "(first \<noteq> last \<and> addressedTo first = addressedTo last) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> addressedTo x \<noteq> addressedTo y)"
  using assms by metis

lemma apprehending_the_divine_exemplar_as_word_does_not_yet_apprehend_the_word_as_a_begotten_person:
  fixes philosopher :: "'person"
    and exemplar personalWord :: "'kind"
    and understands :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "understands philosopher exemplar"
    "\<not> understands philosopher personalWord"
  shows "exemplar \<noteq> personalWord \<and> \<not> (\<forall> p. understands p exemplar \<longleftrightarrow> understands p personalWord)"
  using assms by auto

lemma the_missing_third_sign_admits_a_moral_and_a_metaphysical_reading_with_distinct_premises:
  fixes philosopher first mind father son :: "'person"
    and knowsGood givesGlory :: "'person \<Rightarrow> bool"
    and substance :: "'person \<Rightarrow> 'kind"
  assumes "knowsGood philosopher \<and> \<not> givesGlory philosopher"
    "substance first \<noteq> substance mind"
    "substance father = substance son"
  shows "(\<not> (\<forall> p. knowsGood p \<longrightarrow> givesGlory p)) \<and> \<not> (substance first = substance father \<and> substance mind = substance son)"
  using assms by metis

lemma one_source_producing_one_world_can_fit_the_monad_saying_without_a_personal_generation:
  fixes worldOrigin :: "'kind"
    and fitsSaying outward immanent :: "'kind \<Rightarrow> bool"
  assumes "fitsSaying worldOrigin \<and> outward worldOrigin"
    "\<forall> k. outward k \<longrightarrow> \<not> immanent k"
  shows "(\<exists> k. fitsSaying k \<and> \<not> immanent k) \<and> \<not> (\<forall> k. fitsSaying k \<longrightarrow> immanent k)"
  using assms by blast

lemma two_different_hypotheses_can_save_the_same_appearances_without_demonstrating_either_from_the_data:
  fixes first second :: "'person"
    and predicts :: "'person \<Rightarrow> 'kind"
    and appearances :: "'kind"
  assumes "predicts first = appearances \<and> predicts second = appearances"
    "first \<noteq> second"
  shows "(predicts first = predicts second \<and> first \<noteq> second) \<and> \<not> (\<forall> p q. predicts p = predicts q \<longrightarrow> p = q)"
  using assms by metis

lemma creation_from_nothing_can_exhibit_unbounded_power_without_a_recipient_of_unbounded_perfection:
  fixes god world :: "'kind"
    and infinite fromNothing :: "'kind \<Rightarrow> bool"
    and communicates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "infinite god"
    "fromNothing world \<and> communicates god world"
    "\<not> infinite world"
  shows "(\<exists> p q. infinite p \<and> communicates p q \<and> fromNothing q) \<and> \<not> (\<forall> p q. infinite p \<longrightarrow> communicates p q \<longrightarrow> infinite q)"
  using assms by blast

lemma the_need_for_anothers_good_to_complete_joy_depends_on_a_deficiency_in_ones_own_good:
  fixes human god :: "'kind"
    and joyful complete needsAnother :: "'kind \<Rightarrow> bool"
  assumes "joyful human \<and> needsAnother human"
    "joyful god \<and> complete god"
    "\<forall> p. needsAnother p \<longrightarrow> \<not> complete p"
  shows "(\<exists> p. joyful p \<and> needsAnother p) \<and> \<not> needsAnother god \<and> \<not> (\<forall> p. joyful p \<longrightarrow> needsAnother p)"
  using assms by blast

lemma one_human_mind_with_an_inward_word_and_love_does_not_supply_an_identity_assignment_to_distinct_divine_persons:
  fixes self :: "'kind"
    and father son :: "'person"
    and assignment :: "'kind \<Rightarrow> 'person"
    and word love :: "'kind \<Rightarrow> bool"
  assumes "word self \<and> love self"
    "father \<noteq> son"
  shows "(\<exists> p. word p \<and> love p) \<and> \<not> (assignment self = father \<and> assignment self = son)"
  using one_human_bearer_cannot_represent_each_divine_person_by_identity[where self=self and father=father and son=son and assigned=assignment, OF assms(2)] assms(1) by blast

lemma the_revelation_of_word_and_love_rules_out_two_different_explanations_of_creation:
  fixes making :: "'kind"
    and byWord forLove naturalNecessity externalNeed :: "'kind \<Rightarrow> bool"
  assumes "byWord making \<and> forLove making"
    "\<forall> k. byWord k \<longrightarrow> \<not> naturalNecessity k"
    "\<forall> k. forLove k \<longrightarrow> \<not> externalNeed k"
  shows "(\<not> naturalNecessity making \<and> \<not> externalNeed making) \<and> \<not> (\<forall> k. byWord k \<longrightarrow> externalNeed k)"
  using assms by blast

lemma a_revelation_needed_to_understand_salvation_can_have_a_purpose_beyond_natural_discovery:
  fixes trinitarianTeaching :: "'kind"
    and makesKnownMission makesKnownGift aidsSalvation demonstrable :: "'kind \<Rightarrow> bool"
  assumes "makesKnownMission trinitarianTeaching \<and> makesKnownGift trinitarianTeaching"
    "\<forall> k. makesKnownMission k \<longrightarrow> makesKnownGift k \<longrightarrow> aidsSalvation k"
    "\<not> demonstrable trinitarianTeaching"
  shows "aidsSalvation trinitarianTeaching \<and> \<not> (\<forall> k. aidsSalvation k \<longrightarrow> demonstrable k)"
  using assms by blast

end
