theory Aquinas_CognitiveReachAndReflexiveUnderstanding
  imports Aquinas_TheNameInExodusAndAffirmativeJudgment
begin

lemma knowledge_as_an_acquired_habit_would_put_an_intermediate_actuality_in_god:
  fixes god :: "'kind"
    and hasScience hasHabit admitsUnexercisedCapacity :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. hasScience x \<longrightarrow> hasHabit x"
    "\<forall> x. hasHabit x \<longrightarrow> admitsUnexercisedCapacity x"
    "\<not> admitsUnexercisedCapacity god"
  shows "\<not> hasScience god"
  using assms by auto

lemma if_all_science_is_derived_from_principles_then_divine_science_would_have_a_cause:
  fixes god :: "'kind"
    and knowsScientifically learnsFromPrinciples hasCausedCognition :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. knowsScientifically x \<longrightarrow> learnsFromPrinciples x"
    "\<forall> x. learnsFromPrinciples x \<longrightarrow> hasCausedCognition x"
    "\<not> hasCausedCognition god"
  shows "\<not> knowsScientifically god"
  using assms by auto

lemma the_division_into_universal_and_particular_must_exhaust_all_modes_to_exclude_divine_science:
  fixes god :: "'kind"
    and science universalMode particularMode :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. science x \<longrightarrow> (universalMode x \<or> particularMode x)"
    "\<not> universalMode god \<and> \<not> particularMode god"
  shows "\<not> science god"
  using assms by auto

lemma pauls_doxology_attributes_both_wisdom_and_knowledge_to_god:
  fixes god :: "'kind"
    and creditedWithWisdom creditedWithKnowledge humanlyUnsearchable knows :: "'kind \<Rightarrow> bool"
  assumes "creditedWithWisdom god \<and> creditedWithKnowledge god \<and> humanlyUnsearchable god"
    "\<forall> x. creditedWithKnowledge x \<longrightarrow> knows x"
  shows "knows god \<and> humanlyUnsearchable god"
  using assms by auto

lemma reception_of_another_things_form_distinguishes_cognitive_from_merely_material_possession:
  fixes perceiver objectInSense :: "'person"
    and ownForm :: "'person \<Rightarrow> 'kind"
    and intentionallyReceives :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and confinedToOwnForm :: "'person \<Rightarrow> bool"
  assumes "intentionallyReceives perceiver (ownForm objectInSense)"
    "ownForm objectInSense \<noteq> ownForm perceiver"
    "\<forall> p f. confinedToOwnForm p \<longrightarrow> intentionallyReceives p f \<longrightarrow> f = ownForm p"
  shows "\<not> confinedToOwnForm perceiver"
  using assms by auto

lemma the_order_of_immateriality_transfers_known_forms_to_the_highest_knower:
  fixes god sense intellect :: "'person"
    and intelligible sensible :: "'kind"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and atLeastAsImmaterial :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. atLeastAsImmaterial god x"
    "\<forall> x y f. atLeastAsImmaterial x y \<longrightarrow> knows y f \<longrightarrow> knows x f"
    "knows sense sensible"
    "knows intellect intelligible"
    "\<not> knows sense intelligible"
  shows "knows god sensible \<and> knows god intelligible \<and> \<not> (\<forall> f. knows god f \<longrightarrow> knows sense f)"
  using immateriality_and_cognitive_reach[OF assms(1,2), rule_format, of sense sensible] immateriality_and_cognitive_reach[OF assms(1,2), rule_format, of intellect intelligible] assms(3,4,5) by blast

lemma the_perfection_of_knowing_can_be_present_without_the_created_mode_of_a_habit:
  fixes god :: "'person"
    and knowledgeName :: "'kind"
    and pureName fromCreature :: "'kind \<Rightarrow> bool"
    and perfectionFits modeFits :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> n. pureName n \<longrightarrow> perfectionFits n god"
    "\<forall> n. pureName n \<longrightarrow> fromCreature n"
    "\<forall> n. fromCreature n \<longrightarrow> \<not> modeFits n god"
    "pureName knowledgeName"
  shows "perfectionFits knowledgeName god \<and> \<not> modeFits knowledgeName god"
  using perfection_and_mode_of_signifying[where god=god and simpleName=pureName and fromCreature=fromCreature and thingFits=perfectionFits and modeFits=modeFits, OF assms(1,2,3)] assms(4) by blast

lemma distinct_objects_of_intelligence_science_wisdom_and_counsel_need_not_require_distinct_divine_acts:
  fixes principles conclusions highestCause practicalThings :: "'kind"
    and divineAct :: "'person"
    and actFor :: "'kind \<Rightarrow> 'person"
  assumes "\<forall> k. actFor k = divineAct"
    "principles \<noteq> conclusions"
  shows "(actFor principles = actFor conclusions \<and> actFor highestCause = actFor practicalThings) \<and> \<not> (\<forall> k l. actFor k = actFor l \<longrightarrow> k = l)"
  using assms(1)[rule_format, of principles] assms(1)[rule_format, of conclusions] assms(1)[rule_format, of highestCause] assms(1)[rule_format, of practicalThings] assms(2) by auto

lemma the_mode_of_a_divine_knower_does_not_follow_from_the_created_objects_it_knows:
  fixes god creature :: "'person"
    and modeOf :: "'person \<Rightarrow> 'kind"
    and modeOfKnowing :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind"
    and knows :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "knows god creature"
    "modeOf god \<noteq> modeOf creature"
    "\<forall> x y. knows x y \<longrightarrow> modeOfKnowing x y = modeOf x"
  shows "modeOfKnowing god creature \<noteq> modeOf creature"
  using assms(1,2) assms(3)[rule_format, of god creature] by simp

lemma the_objection_from_return_requires_complete_reversion_to_involve_departure:
  fixes god :: "'kind"
    and knowsOwnEssence returnsCompletely hasDeparted :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. knowsOwnEssence x \<longrightarrow> returnsCompletely x"
    "\<forall> x. returnsCompletely x \<longrightarrow> hasDeparted x"
    "\<not> hasDeparted god"
  shows "\<not> knowsOwnEssence god"
  using assms by auto

lemma self_cognition_would_require_self_perfection_if_every_intellection_completed_a_prior_lack:
  fixes god :: "'kind"
    and understands receivesPerfectionFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x y. understands x y \<longrightarrow> receivesPerfectionFrom x y"
    "\<forall> x. \<not> receivesPerfectionFrom x x"
  shows "\<not> understands god god"
  using assms by auto

lemma the_inference_from_the_human_image_depends_on_transferring_a_mode_of_self_knowledge:
  fixes human god :: "'kind"
    and imageOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and requiresOtherObject :: "'kind \<Rightarrow> bool"
  assumes "imageOf human god"
    "requiresOtherObject human"
    "\<forall> x y. imageOf x y \<longrightarrow> requiresOtherObject x \<longrightarrow> requiresOtherObject y"
  shows "requiresOtherObject god"
  using assms by auto

lemma pauls_comparison_attributes_knowledge_of_divine_things_to_the_spirit_of_god:
  fixes spirit :: "'person"
    and depths :: "'kind"
    and searches :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and knowsDivine :: "'person \<Rightarrow> bool"
  assumes "searches spirit depths"
    "\<forall> p. searches p depths \<longrightarrow> knowsDivine p"
    "\<forall> p. knowsDivine p \<longrightarrow> p = spirit"
  shows "knowsDivine spirit \<and> (\<forall> p. knowsDivine p \<longrightarrow> p = spirit)"
  using assms by auto

lemma pure_actuality_rules_out_both_absence_and_accidental_addition_of_the_intelligible_form:
  fixes god :: "'person"
    and intellect species :: "'kind"
    and presentTo :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and understandsThrough :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and potentialToReceive :: "'person \<Rightarrow> bool"
  assumes "presentTo species god"
    "\<not> potentialToReceive god"
    "species \<noteq> intellect \<longrightarrow> potentialToReceive god"
    "\<forall> x f. presentTo f x \<longrightarrow> understandsThrough x f"
  shows "presentTo intellect god \<and> understandsThrough god intellect"
  proof -
  have same: "species = intellect" using assms(2,3) by blast
  show ?thesis using self_understanding_through_its_own_form[where god=god and intellect=intellect and species=species and intellectuallyPresent=presentTo and understandsThrough=understandsThrough, OF assms(1) same assms(4)] .
qed

lemma the_complete_return_in_the_book_of_causes_has_a_subsisting_subject_without_local_motion:
  fixes god :: "'kind"
    and subsists cognitive moves returnsInSubstance knowsSelf :: "'kind \<Rightarrow> bool"
  assumes "subsists god \<and> cognitive god \<and> \<not> moves god"
    "\<forall> x. subsists x \<longrightarrow> returnsInSubstance x"
    "\<forall> x. cognitive x \<longrightarrow> subsists x \<longrightarrow> knowsSelf x"
  shows "knowsSelf god \<and> returnsInSubstance god \<and> \<not> moves god"
  using assms by auto

lemma immanent_actuality_does_not_require_the_receptive_change_of_an_imperfect_intellect:
  fixes god :: "'kind"
    and understands inPotency receivesPerfection :: "'kind \<Rightarrow> bool"
  assumes "understands god"
    "\<not> inPotency god"
    "\<forall> x. receivesPerfection x \<longrightarrow> inPotency x"
  shows "understands god \<and> \<not> receivesPerfection god"
  using assms by auto

lemma the_human_intellect_knows_its_power_through_an_act_but_pure_act_requires_no_received_species:
  fixes human god :: "'kind"
    and knowsObject knowsOwnAct knowsPower needsReceivedSpecies isPotential :: "'kind \<Rightarrow> bool"
  assumes "knowsObject human"
    "\<forall> x. knowsObject x \<longrightarrow> knowsOwnAct x"
    "\<forall> x. knowsOwnAct x \<longrightarrow> knowsPower x"
    "\<forall> x. needsReceivedSpecies x \<longrightarrow> isPotential x"
    "\<not> isPotential god"
  shows "knowsPower human \<and> \<not> needsReceivedSpecies god"
  using assms by auto

end
