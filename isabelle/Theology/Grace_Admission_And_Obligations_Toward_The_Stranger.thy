theory Grace_Admission_And_Obligations_Toward_The_Stranger
  imports Judicial_Testimony_Responsibility_And_The_Inquiry_Of_The_Elders
begin

lemma peters_recognition_of_righteousness_in_every_nation_conflicts_with_any_exclusion_identifying_eligibility_for_grace_with_civil_admission:
  fixes stranger :: "'p"
    and fearsGod actsJustly accepted excludedFromCouncil :: "'p \<Rightarrow> bool"
  assumes "fearsGod stranger \<and> actsJustly stranger"
    "\<forall> p. fearsGod p \<longrightarrow> actsJustly p \<longrightarrow> accepted p"
    "excludedFromCouncil stranger"
  shows "(accepted stranger \<and> excludedFromCouncil stranger) \<and> \<not> (\<forall> p. accepted p \<longrightarrow> \<not> excludedFromCouncil p)"
  using assms by blast

lemma an_individual_dispensation_and_a_rule_limited_to_men_agree_about_ruth_but_only_the_dispensation_can_apply_to_achior:
  fixes ruth achior :: "'p"
    and woman admitted dispensed eligibleBySexRule :: "'p \<Rightarrow> bool"
  assumes "woman ruth \<and> \<not> woman achior"
    "dispensed ruth \<and> dispensed achior"
    "\<forall> p. dispensed p \<longrightarrow> admitted p"
    "\<forall> p. eligibleBySexRule p \<longleftrightarrow> woman p"
  shows "(admitted ruth \<and> eligibleBySexRule ruth) \<and> (admitted achior \<and> \<not> eligibleBySexRule achior) \<and> \<not> (\<forall> p. admitted p \<longrightarrow> eligibleBySexRule p)"
  using assms by blast

lemma the_principle_that_an_uncontrolled_condition_cannot_be_a_personal_fault_prevents_a_desert_based_penalty_for_birth_status:
  fixes person :: "'p"
    and birthCondition :: "'c"
    and hasCondition controls personallyAtFault punishedAsFault :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "hasCondition person birthCondition \<and> \<not> controls person birthCondition"
    "\<forall> p c. personallyAtFault p c \<longrightarrow> controls p c"
    "\<forall> p c. punishedAsFault p c \<longrightarrow> personallyAtFault p c"
  shows "hasCondition person birthCondition \<and> \<not> personallyAtFault person birthCondition \<and> \<not> punishedAsFault person birthCondition"
  using assms by blast

lemma isaiahs_promise_to_the_eunuch_and_the_foreigner_separates_an_inherited_political_exclusion_from_access_to_divine_grace:
  fixes eunuch stranger :: "'p"
    and resides deliberativeOffice adheres promiseOfGrace :: "'p \<Rightarrow> bool"
  assumes "resides eunuch \<and> \<not> deliberativeOffice eunuch"
    "adheres eunuch \<and> adheres stranger"
    "\<forall> p. adheres p \<longrightarrow> promiseOfGrace p"
  shows "(resides eunuch \<and> promiseOfGrace eunuch \<and> \<not> deliberativeOffice eunuch) \<and> promiseOfGrace stranger \<and> \<not> (\<forall> p. promiseOfGrace p \<longrightarrow> deliberativeOffice p)"
  using assms by blast

lemma a_prohibition_of_afflicting_strangers_reaches_an_oppressive_loan_on_the_premise_that_its_terms_afflict_the_recipient:
  fixes transaction :: "'a"
    and permitted afflicts forbiddenByMercy :: "'a \<Rightarrow> bool"
  assumes "permitted transaction"
    "afflicts transaction"
    "\<forall> a. afflicts a \<longrightarrow> forbiddenByMercy a"
  shows "(permitted transaction \<and> forbiddenByMercy transaction) \<and> \<not> (\<forall> a. permitted a \<longrightarrow> \<not> forbiddenByMercy a)"
  using assms by blast

lemma a_loan_tolerated_under_a_concession_and_the_peace_intended_by_the_lawgiver_have_distinct_normative_status:
  fixes loan :: "'a"
    and peace gain :: "'e"
    and tolerated :: "'a \<Rightarrow> bool"
    and interestOf :: "'a \<Rightarrow> 'e"
    and intendedEnd :: "'e \<Rightarrow> bool"
  assumes "tolerated loan"
    "interestOf loan = gain"
    "intendedEnd peace \<and> \<not> intendedEnd gain"
  shows "(tolerated loan \<and> \<not> intendedEnd (interestOf loan)) \<and> (intendedEnd peace \<and> peace \<noteq> gain)"
  using assms by metis

lemma sirachs_priority_of_the_human_neighbor_challenges_an_inference_from_protection_of_trees_to_lower_concern_for_human_life:
  fixes tree neighbor :: "'b"
    and closer :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and spared shouldProtect :: "'b \<Rightarrow> bool"
  assumes "closer neighbor tree"
    "spared tree"
    "\<forall> x y. closer x y \<longrightarrow> spared y \<longrightarrow> shouldProtect x"
  shows "shouldProtect neighbor"
  using assms by blast

lemma the_preservation_of_a_fruit_tree_for_its_use_does_not_by_itself_place_it_above_a_human_being_in_a_comparison_of_dignity:
  fixes tree person :: "'b"
    and servesFutureUse spared ranksHigherThanPerson :: "'b \<Rightarrow> bool"
  assumes "servesFutureUse tree \<and> \<not> ranksHigherThanPerson tree"
    "\<forall> x. servesFutureUse x \<longrightarrow> spared x"
    "tree \<noteq> person"
  shows "(spared tree \<and> tree \<noteq> person) \<and> \<not> (\<forall> x. spared x \<longrightarrow> ranksHigherThanPerson x)"
  using assms by blast

lemma a_private_good_conflicts_with_a_common_obligation_only_when_the_same_person_is_under_both_claims_in_the_same_circumstances:
  fixes householder :: "'p"
    and privateGood commonClaim takesPriority exempt :: "'p \<Rightarrow> bool"
  assumes "privateGood householder"
    "commonClaim householder"
    "\<forall> p. commonClaim p \<longrightarrow> privateGood p \<longrightarrow> takesPriority p"
    "\<forall> p. takesPriority p \<longrightarrow> \<not> exempt p"
  shows "takesPriority householder \<and> \<not> exempt householder"
  using assms by blast

lemma a_good_about_to_be_enjoyed_can_make_its_frustration_a_source_of_particular_grief_to_a_household:
  fixes newlyBetrothed :: "'p"
    and marriage :: "'g"
    and closeTo deprived householdGrief :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and specialHardship :: "'p \<Rightarrow> bool"
  assumes "closeTo newlyBetrothed marriage"
    "deprived newlyBetrothed marriage"
    "\<forall> p g. closeTo p g \<longrightarrow> deprived p g \<longrightarrow> householdGrief p g"
    "\<forall> p g. householdGrief p g \<longrightarrow> specialHardship p"
  shows "householdGrief newlyBetrothed marriage \<and> specialHardship newlyBetrothed"
  using assms by blast

lemma the_objection_from_fear_and_cowardice_requires_treating_an_exemption_as_a_reward_for_the_trait:
  fixes agent :: "'p"
    and culpableFear rewardedForFear exempt :: "'p \<Rightarrow> bool"
  assumes "culpableFear agent"
    "\<forall> p. culpableFear p \<longrightarrow> \<not> rewardedForFear p"
    "\<forall> p. exempt p \<longrightarrow> rewardedForFear p"
  shows "\<not> rewardedForFear agent \<and> \<not> exempt agent"
  using assms by blast

lemma a_relief_granted_for_the_communitys_sake_does_not_identify_the_recipients_trait_as_deserving_reward:
  fixes relieved :: "'p"
    and exempt benefits communityPurpose personalReward :: "'p \<Rightarrow> bool"
  assumes "exempt relieved \<and> communityPurpose relieved"
    "\<forall> p. exempt p \<longrightarrow> benefits p"
    "\<forall> p. communityPurpose p \<longrightarrow> \<not> personalReward p"
  shows "(benefits relieved \<and> \<not> personalReward relieved) \<and> \<not> (\<forall> p. benefits p \<longrightarrow> personalReward p)"
  using assms by blast

lemma calling_wisdoms_words_upright_reaches_a_disputed_rule_for_strangers_through_the_premise_of_its_divine_source:
  fixes foreignerRule :: "'r"
    and fromWisdom upright perverse :: "'r \<Rightarrow> bool"
  assumes "fromWisdom foreignerRule"
    "\<forall> r. fromWisdom r \<longrightarrow> upright r \<and> \<not> perverse r"
  shows "upright foreignerRule \<and> \<not> perverse foreignerRule"
  using assms by blast

lemma a_foreign_resident_can_already_have_a_claim_of_mercy_before_having_a_right_to_deliberate_in_the_polity:
  fixes arrival :: "'p"
    and travels resides mercy newlyArrived mayDeliberate :: "'p \<Rightarrow> bool"
  assumes "resides arrival \<and> newlyArrived arrival"
    "\<forall> p. travels p \<longrightarrow> mercy p"
    "\<forall> p. resides p \<longrightarrow> mercy p"
    "\<forall> p. newlyArrived p \<longrightarrow> \<not> mayDeliberate p"
  shows "(mercy arrival \<and> \<not> mayDeliberate arrival) \<and> \<not> (\<forall> p. mercy p \<longrightarrow> mayDeliberate p)"
proof -
  have caseR: "travels arrival \<or> resides arrival" using assms(1) by blast
  note spared = mercy_applies_to_passing_and_resident_strangers[where traveling=travels and residentNewcomer=resides and owedMercy=mercy and guest=arrival, OF caseR assms(2,3)]
  from spared assms(1,4) show ?thesis by blast
qed

end
