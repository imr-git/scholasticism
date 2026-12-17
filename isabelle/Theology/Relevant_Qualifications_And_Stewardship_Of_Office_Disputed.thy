theory Relevant_Qualifications_And_Stewardship_Of_Office_Disputed
  imports Causal_Responsibility_And_The_Time_Of_Restitution_Disputed Justice_And_Partiality
begin

lemma identifying_every_consideration_of_a_person_with_a_relevant_qualification_would_remove_the_distinction_from_partiality:
  fixes personal qualification admissible :: "'g \<Rightarrow> bool"
    and ground :: "'g"
  assumes "personal ground"
    "\<forall> g. personal g \<longrightarrow> qualification g"
    "\<forall> g. qualification g \<longrightarrow> admissible g"
  shows "admissible ground"
  using assms by blast

lemma the_precedence_of_persons_over_things_supports_the_objection_only_if_general_excellence_decides_relevance_to_a_given_distribution:
  fixes superiorInGeneral aptForThisCase :: "'g \<Rightarrow> bool"
    and personalGround :: "'g"
  assumes "superiorInGeneral personalGround"
    "\<forall> g. superiorInGeneral g \<longrightarrow> aptForThisCase g"
  shows "aptForThisCase personalGround"
  using assms by blast

lemma the_appeal_to_different_gifts_of_grace_requires_grace_to_fall_under_a_rule_for_owed_shares:
  fixes gratuitous governedByShareRule :: "'g \<Rightarrow> bool"
    and grace :: "'g"
  assumes "gratuitous grace"
    "\<forall> g. gratuitous g \<longrightarrow> governedByShareRule g"
  shows "governedByShareRule grace"
  using assms by blast

lemma deuteronomys_prohibition_of_personal_favor_places_it_under_the_contrarys_rule_for_a_divine_prohibition:
  fixes favorsPerson prohibited sinful :: "'a \<Rightarrow> bool"
    and decision :: "'a"
  assumes "favorsPerson decision"
    "\<forall> a. favorsPerson a \<longrightarrow> prohibited a"
    "\<forall> a. prohibited a \<longrightarrow> sinful a"
  shows "sinful decision"
  using assms by blast

datatype allocation_context = FamilyInheritance | TeachingOffice
datatype candidate_attribute = Kinship | Learning
fun relevant_qualification :: "allocation_context \<Rightarrow> candidate_attribute \<Rightarrow> bool" where
  "relevant_qualification FamilyInheritance Kinship = True"
| "relevant_qualification TeachingOffice Learning = True"
| "relevant_qualification _ _ = False"

lemma kinship_can_be_relevant_to_a_family_inheritance_and_irrelevant_to_a_teaching_appointment:
  "relevant_qualification FamilyInheritance Kinship \<and>
   \<not> relevant_qualification TeachingOffice Kinship \<and> relevant_qualification TeachingOffice Learning"
  by simp

lemma a_persons_general_dignity_does_not_determine_fitness_for_every_particular_office:
  fixes betterInGeneral fitterForOffice :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "betterInGeneral first second"
    "fitterForOffice second first"
    "\<forall> p q. fitterForOffice p q \<longrightarrow> \<not> fitterForOffice q p"
  shows "\<not> (\<forall> p q. betterInGeneral p q \<longrightarrow> fitterForOffice p q)"
  using assms by (rule fitness_for_a_spiritual_office_can_differ_from_a_comparison_of_personal_excellence)

lemma a_gratuitous_divine_gift_and_an_amount_owed_in_justice_have_different_conditions_of_claim:
  fixes gratuitous alreadyOwed settlesDebt :: "'g \<Rightarrow> bool"
    and grace :: "'g"
  assumes "gratuitous grace"
    "\<forall> g. gratuitous g \<longrightarrow> \<not> alreadyOwed g"
    "\<forall> g. settlesDebt g \<longrightarrow> alreadyOwed g"
  shows "gratuitous grace \<and> \<not> settlesDebt grace"
  using assms by blast

lemma customary_appointment_of_relatives_would_justify_the_practice_only_if_custom_itself_established_its_justice:
  fixes customary just :: "'a \<Rightarrow> bool"
    and appointment :: "'a"
  assumes "customary appointment"
    "\<forall> a. customary a \<longrightarrow> just a"
  shows "just appointment"
  using assms by blast

lemma a_difference_in_dispensations_for_persons_of_rank_would_be_partial_if_rank_were_the_sole_irrelevant_ground:
  fixes basedOnRank irrelevantGround showsPartiality :: "'a \<Rightarrow> bool"
    and dispensation :: "'a"
  assumes "basedOnRank dispensation"
    "\<forall> a. basedOnRank a \<longrightarrow> irrelevantGround a"
    "\<forall> a. irrelevantGround a \<longrightarrow> showsPartiality a"
  shows "showsPartiality dispensation"
  using assms by blast

lemma the_objection_to_requiring_the_best_candidate_reads_judicial_validity_as_exhausting_the_electors_moral_responsibility:
  fixes legallyValid morallyJustified :: "'a \<Rightarrow> bool"
    and election :: "'a"
  assumes "legallyValid election"
    "\<forall> a. legallyValid a \<longrightarrow> morallyJustified a"
  shows "morallyJustified election"
  using assms by blast

lemma a_rule_favoring_an_internal_candidate_might_exclude_a_more_qualified_outsider_under_the_objectors_comparison:
  fixes member chosen :: "'p \<Rightarrow> bool"
    and outsider :: "'p"
  assumes "\<not> member outsider"
    "\<forall> p. chosen p \<longrightarrow> member p"
  shows "\<not> chosen outsider"
  using assms by blast

lemma the_gloss_on_james_condemns_an_ecclesial_preference_for_wealth_that_displaces_the_more_suitable_candidate:
  fixes prefersForWealth displacesQualified showsPartiality :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "prefersForWealth choice \<and> displacesQualified choice"
    "\<forall> a. prefersForWealth a \<longrightarrow> displacesQualified a \<longrightarrow> showsPartiality a"
  shows "showsPartiality choice"
  using assms by blast

lemma a_stewards_duty_to_allocate_for_the_common_good_excludes_a_family_preference_for_a_less_suitable_candidate:
  fixes kinPreference losesRelevantFitness allowedForSteward :: "'a \<Rightarrow> bool"
    and appointment :: "'a"
  assumes "kinPreference appointment \<and> losesRelevantFitness appointment"
    "\<forall> a. allowedForSteward a \<longrightarrow> \<not> losesRelevantFitness a"
  shows "kinPreference appointment \<and> \<not> allowedForSteward appointment"
  using assms by blast

lemma the_historical_defense_of_a_dispensation_invokes_the_public_good_of_peace_as_a_ground_distinct_from_wealth_itself:
  fixes allegedPeaceBenefit relevantToCommunity wealthAlone :: "'a \<Rightarrow> bool"
    and dispensation :: "'a"
  assumes "allegedPeaceBenefit dispensation"
    "\<not> wealthAlone dispensation"
    "\<forall> a. allegedPeaceBenefit a \<longrightarrow> relevantToCommunity a"
  shows "relevantToCommunity dispensation \<and> \<not> wealthAlone dispensation"
  using assms by blast

lemma a_qualified_election_can_meet_a_minimum_public_standard_while_failing_the_comparative_duty_of_conscience:
  "\<exists>chosen alternative threshold :: nat. threshold \<le> chosen \<and> threshold \<le> alternative \<and> \<not> alternative \<le> chosen"
  by (rule exI[where x=2], rule exI[where x=3], rule exI[where x=1]) simp

lemma familiarity_with_a_local_church_can_count_when_it_bears_on_service_to_that_community:
  fixes localAttachment supportsService relevantQualification :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "localAttachment candidate"
    "localAttachment candidate \<longrightarrow> supportsService candidate"
    "\<forall> p. supportsService p \<longrightarrow> relevantQualification p"
  shows "relevantQualification candidate"
  using assms by blast

end
