theory Providence_Life_And_The_Scope_Of_Penal_Analogies_Disputed
  imports Honor_Mercy_And_Impartial_Judgment_Disputed Justice_And_Life
begin

lemma an_unrestricted_reading_of_providential_preservation_would_conflict_with_any_disposition_that_interrupts_an_individual_life:
  fixes interruptsIndividualLife opposesProvidence prohibited :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "interruptsIndividualLife act"
    "\<forall> a. interruptsIndividualLife a \<longrightarrow> opposesProvidence a"
    "\<forall> a. opposesProvidence a \<longrightarrow> prohibited a"
  shows "prohibited act"
  using assms by blast

lemma sharing_life_with_other_organisms_does_not_settle_the_scope_of_the_human_precept_without_a_scope_premise:
  fixes living underPrecept :: "'b \<Rightarrow> bool"
    and plant :: "'b"
  assumes "living plant"
    "\<forall> b. living b \<longrightarrow> underPrecept b"
  shows "underPrecept plant"
  using assms by blast

lemma the_exodus_penalty_indicates_a_wrong_in_the_case_without_yet_identifying_which_ground_explains_the_wrong:
  fixes citedPenalty wrongful :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "citedPenalty caseInPoint"
    "\<forall> c. citedPenalty c \<longrightarrow> wrongful c"
  shows "wrongful caseInPoint"
  using assms by blast

lemma augustines_reading_of_the_commandment_restricts_its_immediate_reference_to_human_life:
  fixes immediateReferent human :: "'b \<Rightarrow> bool"
    and plant :: "'b"
  assumes "\<not> human plant"
    "\<forall> b. immediateReferent b \<longrightarrow> human b"
  shows "\<not> immediateReferent plant"
  using assms by blast

lemma providential_conservation_and_a_scriptural_food_grant_can_both_be_affirmed_in_aquinas_teleological_reading:
  fixes grantedForFood :: "'k \<Rightarrow> bool"
    and plants animals :: "'k"
  assumes "grantedForFood plants"
    "grantedForFood animals"
    "plants \<noteq> animals"
  shows "\<exists> x y. grantedForFood x \<and> grantedForFood y \<and> x \<noteq> y"
  using assms by (rule the_genesis_food_grants_include_two_different_scriptural_examples)

lemma common_possession_of_life_does_not_make_life_and_rational_self_direction_coextensive_in_aquinas_classification:
  fixes lives rationalSelfDirection :: "'b \<Rightarrow> bool"
    and plant :: "'b"
  assumes "lives plant \<and> \<not> rationalSelfDirection plant"
  shows "\<not> (\<forall> b. lives b \<longrightarrow> rationalSelfDirection b)"
  using assms by blast

lemma a_penalty_for_damaging_anothers_livestock_can_concern_an_injury_to_the_owner:
  fixes damagesOwnersGoods propertyWrong homicide :: "'c \<Rightarrow> bool"
    and dispute :: "'c"
  assumes "damagesOwnersGoods dispute"
    "\<forall> c. damagesOwnersGoods c \<longrightarrow> propertyWrong c"
    "\<not> homicide dispute"
  shows "propertyWrong dispute \<and> \<not> homicide dispute"
  using assms by blast

lemma reading_matthews_parable_as_an_unrestricted_prohibition_would_cover_every_case_the_objection_assimilates_to_the_weeds:
  fixes underParable prohibited :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "underParable caseInPoint"
    "\<forall> c. underParable c \<longrightarrow> prohibited c"
  shows "prohibited caseInPoint"
  using assms by blast

lemma the_ezekiel_objection_takes_opportunity_for_repentance_as_the_norm_for_the_human_judgment_it_compares_to_divine_justice:
  fixes divineModelFavorsRepentance humanJudgmentShouldAllowTime :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "divineModelFavorsRepentance caseInPoint"
    "\<forall> c. divineModelFavorsRepentance c \<longrightarrow> humanJudgmentShouldAllowTime c"
  shows "humanJudgmentShouldAllowTime caseInPoint"
  using assms by blast

lemma a_good_end_cannot_justify_an_act_already_classified_as_intrinsically_wrong_under_the_objectors_premise:
  fixes intrinsicallyWrong goodEnd excusedByEnd :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "intrinsicallyWrong deed"
    "goodEnd deed"
    "\<forall> a. intrinsicallyWrong a \<longrightarrow> \<not> excusedByEnd a"
  shows "goodEnd deed \<and> \<not> excusedByEnd deed"
  using assms by blast

lemma the_exodus_citation_blocks_a_claim_that_every_old_law_penal_case_was_textually_prohibited:
  fixes citedInOldLaw textuallyPrescribed textuallyProhibited :: "'r \<Rightarrow> bool"
    and citedPrecept :: "'r"
  assumes "citedInOldLaw citedPrecept \<and> textuallyPrescribed citedPrecept"
    "\<forall> r. textuallyProhibited r \<longrightarrow> \<not> textuallyPrescribed r"
  shows "\<not> (\<forall> r. citedInOldLaw r \<longrightarrow> textuallyProhibited r)"
  using assms by blast

lemma the_protection_of_the_wheat_limits_the_appeal_to_the_community_in_the_parable_of_the_weeds:
  fixes concernsMember harmsCommonGood preservesCommonGood fitsAnalogy :: "'c \<Rightarrow> bool"
    and countercase :: "'c"
  assumes "concernsMember countercase"
    "harmsCommonGood countercase"
    "\<forall> c. harmsCommonGood c \<longrightarrow> \<not> preservesCommonGood c"
    "\<forall> c. fitsAnalogy c \<longrightarrow> preservesCommonGood c"
  shows "concernsMember countercase \<and> \<not> fitsAnalogy countercase"
  using assms by (rule a_part_whole_analogy_needs_a_further_premise_about_the_good_of_the_community)

lemma the_opportunity_for_repentance_is_preserved_in_the_class_of_cases_aquinas_distinguishes_in_his_reply_to_ezekiel:
  fixes repentantOpportunity sparedForRepentance :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "repentantOpportunity caseInPoint"
    "\<forall> c. repentantOpportunity c \<longrightarrow> sparedForRepentance c"
  shows "sparedForRepentance caseInPoint"
  using assms by blast

lemma an_analogical_reference_to_beasts_does_not_change_a_persons_natural_kind:
  fixes kind :: "'b \<Rightarrow> 'k"
    and comparedByConduct :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and person animal :: "'b"
  assumes "comparedByConduct person animal"
    "kind person \<noteq> kind animal"
  shows "comparedByConduct person animal \<and> person \<noteq> animal"
  using assms by metis

end
