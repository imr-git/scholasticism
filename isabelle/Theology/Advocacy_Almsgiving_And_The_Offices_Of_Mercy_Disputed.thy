theory Advocacy_Almsgiving_And_The_Offices_Of_Mercy_Disputed
  imports Competence_Testimony_And_Factual_Error_Disputed Justice_And_Advocates
begin

lemma the_comparison_in_exodus_uses_the_greater_need_of_a_person_whose_just_cause_is_oppressed:
  fixes assistanceDue :: "'c \<Rightarrow> bool"
    and burdenedAnimal poorLitigant :: "'c"
  assumes "assistanceDue burdenedAnimal"
    "assistanceDue burdenedAnimal \<longrightarrow> assistanceDue poorLitigant"
  shows "assistanceDue poorLitigant"
  using assms by blast

lemma gregorys_reading_of_the_talents_makes_the_power_of_advocacy_a_good_to_be_used_for_others:
  fixes canIntercede entrustedGift owesFaithfulUse :: "'p \<Rightarrow> bool"
    and advocate :: "'p"
  assumes "canIntercede advocate"
    "\<forall> p. canIntercede p \<longrightarrow> entrustedGift p"
    "\<forall> p. entrustedGift p \<longrightarrow> owesFaithfulUse p"
  shows "owesFaithfulUse advocate"
  using assms by blast

lemma an_affirmative_precept_generates_a_particular_duty_only_when_its_relevant_occasion_arises:
  fixes oppressed appropriateOccasion duty :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "oppressed caseInPoint"
    "\<forall> c. oppressed c \<longrightarrow> appropriateOccasion c"
    "\<forall> c. appropriateOccasion c \<longrightarrow> duty c"
  shows "duty caseInPoint"
  using assms by blast

lemma the_contrarys_comparison_with_food_rules_out_a_universal_duty_for_every_person_able_to_help:
  fixes couldAssist personallyBound :: "'c \<Rightarrow> bool"
    and alternativeProvider :: "'c"
  assumes "couldAssist alternativeProvider"
    "\<not> personallyBound alternativeProvider"
  shows "\<not> (\<forall> c. couldAssist c \<longrightarrow> personallyBound c)"
  using assms by blast

lemma the_passing_traveler_in_exodus_supplies_a_case_of_unmet_need_with_help_at_hand:
  fixes vulnerable noOtherHelp canAssist duty :: "'c \<Rightarrow> bool"
    and presentCase :: "'c"
  assumes "vulnerable presentCase"
    "noOtherHelp presentCase"
    "canAssist presentCase"
    "\<forall> c. vulnerable c \<longrightarrow> noOtherHelp c \<longrightarrow> canAssist c \<longrightarrow> duty c"
  shows "duty presentCase"
  using assms by (rule the_affirmative_duty_of_advocacy_depends_on_unmet_need)

lemma the_duty_to_use_a_talent_faithfully_does_not_require_every_possible_use_at_every_moment:
  fixes usesGift appropriate currentlyOwed :: "'c \<Rightarrow> bool"
    and opportunity :: "'c"
  assumes "usesGift opportunity"
    "\<not> appropriate opportunity"
    "\<forall> c. currentlyOwed c \<longrightarrow> appropriate c"
  shows "usesGift opportunity \<and> \<not> currentlyOwed opportunity"
  using assms by blast

lemma a_need_met_by_another_person_does_not_satisfy_the_condition_of_having_no_help_available:
  fixes needy alternativeHelp personallyOwed :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "needy caseInPoint"
    "alternativeHelp caseInPoint"
    "\<forall> c. personallyOwed c \<longrightarrow> \<not> alternativeHelp c"
  shows "needy caseInPoint \<and> \<not> personallyOwed caseInPoint"
  using assms by blast

lemma the_argument_from_mercy_needs_an_assumption_that_every_person_can_perform_each_work_of_mercy:
  fixes workOfMercy openToAll :: "'a \<Rightarrow> bool"
    and advocacy :: "'a"
  assumes "workOfMercy advocacy"
    "\<forall> a. workOfMercy a \<longrightarrow> openToAll a"
  shows "openToAll advocacy"
  using assms by blast

lemma different_reasons_for_exclusion_can_coincide_in_the_same_procedural_result:
  fixes excludesFromOffice :: "'g \<Rightarrow> bool"
    and higherObligation personalFault :: "'g"
  assumes "higherObligation \<noteq> personalFault"
    "excludesFromOffice higherObligation"
    "excludesFromOffice personalFault"
  shows "\<exists> x y. x \<noteq> y \<and> excludesFromOffice x \<and> excludesFromOffice y"
  using assms by blast

lemma the_objection_from_love_of_neighbor_requires_every_permission_to_represent_oneself_to_transfer_to_representation_of_others:
  fixes selfRepresentation representsOthers :: "'p \<Rightarrow> bool"
    and party :: "'p"
  assumes "selfRepresentation party"
    "\<forall> p. selfRepresentation p \<longrightarrow> representsOthers p"
  shows "representsOthers party"
  using assms by blast

lemma the_cited_canonical_collection_reports_historical_exclusions_from_the_office_of_advocate:
  fixes namedInCanon eligibleInCitedRule :: "'p \<Rightarrow> bool"
    and historicalParty :: "'p"
  assumes "namedInCanon historicalParty"
    "\<forall> p. namedInCanon p \<longrightarrow> \<not> eligibleInCitedRule p"
  shows "\<exists> p. \<not> eligibleInCitedRule p"
  using assms by blast

lemma a_duty_of_mercy_does_not_equip_a_person_to_teach_a_subject_they_do_not_know:
  fixes knows canTeachCompetently :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and teacher :: "'p"
    and subject :: "'s"
  assumes "\<not> knows teacher subject"
    "\<forall> p s. canTeachCompetently p s \<longrightarrow> knows p s"
  shows "\<not> canTeachCompetently teacher subject"
  using assms by blast

lemma an_interval_can_be_missed_from_below_or_above_without_identifying_the_two_causes:
  fixes low mean high :: "nat"
  assumes "low < mean"
    "mean < high"
  shows "low \<noteq> mean \<and> high \<noteq> mean \<and> low \<noteq> high"
  using assms by arith

lemma one_partys_own_necessity_and_anothers_available_alternative_can_ground_different_permissions:
  fixes alternativeProvider :: "'p \<Rightarrow> bool"
    and self neighbor :: "'p"
  assumes "\<not> alternativeProvider self"
    "alternativeProvider neighbor"
  shows "self \<noteq> neighbor"
  using assms by metis

end
