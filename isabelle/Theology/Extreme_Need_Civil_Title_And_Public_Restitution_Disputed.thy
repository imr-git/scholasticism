theory Extreme_Need_Civil_Title_And_Public_Restitution_Disputed
  imports Biblical_Judgment_Restitution_And_Gravity_Of_Theft_Disputed
begin

lemma the_decretal_objection_infers_fault_from_an_imposed_penance_in_the_case_the_decretal_describes:
  fixes assignedPenance fault :: "'c \<Rightarrow> bool"
    and caseInText :: "'c"
  assumes "assignedPenance caseInText"
    "\<forall> c. assignedPenance c \<longrightarrow> fault c"
  shows "fault caseInText"
  using assms by blast

lemma a_good_end_cannot_justify_an_act_that_remains_within_an_intrinsically_wrong_species:
  fixes theft intrinsicallyWrong legitimate reliefIntended :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "theft act"
    "reliefIntended act"
    "\<forall> a. theft a \<longrightarrow> intrinsicallyWrong a"
    "\<forall> a. intrinsicallyWrong a \<longrightarrow> \<not> legitimate a"
  shows "reliefIntended act \<and> \<not> legitimate act"
  using assms by blast

lemma the_objection_from_almsgiving_depends_on_transferring_a_prohibition_between_two_beneficiaries:
  fixes forbiddenMeans :: "'p \<Rightarrow> bool"
    and self neighbor :: "'p"
  assumes "forbiddenMeans neighbor"
    "forbiddenMeans neighbor \<longleftrightarrow> forbiddenMeans self"
  shows "forbiddenMeans self"
  using assms by blast

lemma a_good_available_in_common_for_urgent_relief_cannot_be_withheld_under_an_unqualified_exclusive_right:
  fixes commonForNecessity mayExcludeEveryone :: "'g \<Rightarrow> bool"
    and provision :: "'g"
  assumes "commonForNecessity provision"
    "\<forall> g. commonForNecessity g \<longrightarrow> \<not> mayExcludeEveryone g"
  shows "\<not> mayExcludeEveryone provision"
  using assms by blast

lemma a_decretal_applying_to_nonurgent_cases_does_not_settle_the_extreme_case_by_subsumption:
  fixes urgent withinDecretal :: "'c \<Rightarrow> bool"
    and emergency :: "'c"
  assumes "urgent emergency"
    "\<forall> c. withinDecretal c \<longrightarrow> \<not> urgent c"
  shows "\<not> withinDecretal emergency"
  using assms by blast

lemma the_prior_due_of_sustenance_changes_the_alienness_condition_in_the_moral_description:
  fixes sustenanceDue alienInUse theft :: "'a \<Rightarrow> bool"
    and relief :: "'a"
  assumes "sustenanceDue relief"
    "\<forall> a. sustenanceDue a \<longrightarrow> \<not> alienInUse a"
    "\<forall> a. theft a \<longrightarrow> alienInUse a"
  shows "\<not> theft relief"
  using assms by blast

lemma the_claim_of_extreme_need_applies_to_a_neighbor_as_well_as_to_the_person_giving_aid:
  fixes endangered hasClaim :: "'p \<Rightarrow> bool"
    and helper neighbor :: "'p"
  assumes "helper \<noteq> neighbor"
    "endangered neighbor"
    "\<forall> p. endangered p \<longrightarrow> hasClaim p"
  shows "\<exists> p. p \<noteq> helper \<and> hasClaim p"
  using assms by metis

lemma ambroses_rule_about_goods_held_for_distribution_does_not_give_the_holder_a_private_title:
  fixes heldForDistribution personallyOwned :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "heldForDistribution goods"
    "\<not> personallyOwned goods"
  shows "\<not> (\<forall> g. heldForDistribution g \<longrightarrow> personallyOwned g)"
  using assms by blast

lemma the_augustinian_citation_refers_to_an_earthly_judgment_in_the_case_it_names:
  fixes addressedInLetter subjectToJudgment universalReligiousRule :: "'c \<Rightarrow> bool"
    and historicalCase :: "'c"
  assumes "addressedInLetter historicalCase"
    "subjectToJudgment historicalCase"
    "\<not> universalReligiousRule historicalCase"
  shows "\<exists> c. addressedInLetter c \<and> subjectToJudgment c \<and> \<not> universalReligiousRule c"
  using assms by blast

lemma a_widespread_princely_practice_needs_a_further_premise_before_frequency_can_establish_justice:
  fixes widespread just :: "'a \<Rightarrow> bool"
    and exaction :: "'a"
  assumes "widespread exaction"
    "\<not> just exaction"
  shows "\<not> (\<forall> a. widespread a \<longrightarrow> just a)"
  using assms by blast

lemma isaiahs_rejection_of_an_offering_supplies_the_contrarys_argument_against_its_lawful_origin:
  fixes lawfullyAcquired possibleOffering :: "'g \<Rightarrow> bool"
    and extortedGood :: "'g"
  assumes "\<not> possibleOffering extortedGood"
    "\<forall> g. lawfullyAcquired g \<longrightarrow> possibleOffering g"
  shows "\<not> lawfullyAcquired extortedGood"
  using assms by blast

lemma the_moral_assessment_of_a_public_cause_still_depends_on_the_actors_intention:
  fixes publicAuthority justCause rightIntention meetsConditions :: "'a \<Rightarrow> bool"
    and caseUnderReview :: "'a"
  assumes "publicAuthority caseUnderReview"
    "justCause caseUnderReview"
    "\<not> rightIntention caseUnderReview"
    "\<forall> a. meetsConditions a \<longrightarrow> rightIntention a"
  shows "publicAuthority caseUnderReview \<and> justCause caseUnderReview \<and> \<not> meetsConditions caseUnderReview"
  using assms by (rule authority_and_cause_do_not_compensate_for_a_wrong_intention)

lemma a_cited_historical_judgment_does_not_make_religious_difference_itself_a_private_title:
  fixes humanGroundAfter validAfter :: "'t \<Rightarrow> bool"
    and title :: "'t"
  assumes "humanGroundAfter title"
    "\<forall> t. humanGroundAfter t \<longrightarrow> validAfter t"
  shows "\<exists> t. validAfter t \<and> humanGroundAfter t"
  using assms by (rule an_existing_title_can_survive_a_change_of_confession)

lemma a_prince_who_violates_a_subjects_due_owes_restitution_under_the_same_principle_as_others:
  fixes officialTaking violatesDue owesReturn :: "'a \<Rightarrow> bool"
    and unjustExaction :: "'a"
  assumes "officialTaking unjustExaction"
    "violatesDue unjustExaction"
    "\<forall> a. violatesDue a \<longrightarrow> owesReturn a"
  shows "\<exists> a. officialTaking a \<and> owesReturn a"
  using assms by (rule public_office_does_not_make_an_unjust_seizure_just)

end
