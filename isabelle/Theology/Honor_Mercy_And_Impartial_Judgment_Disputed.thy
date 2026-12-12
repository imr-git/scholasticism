theory Honor_Mercy_And_Impartial_Judgment_Disputed
  imports Relevant_Qualifications_And_Stewardship_Of_Office_Disputed
begin

lemma honor_shown_to_a_parent_or_official_without_personal_virtue_challenges_an_unqualified_personal_virtue_test:
  fixes honorDue personallyVirtuous :: "'p \<Rightarrow> bool"
    and official :: "'p"
  assumes "honorDue official"
    "\<not> personallyVirtuous official"
  shows "\<not> (\<forall> p. honorDue p \<longrightarrow> personallyVirtuous p)"
  using assms by blast

lemma the_scriptural_example_of_an_unjust_elder_shows_that_age_is_a_fallible_sign_of_virtue:
  fixes elder personallyVirtuous :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "elder person \<and> \<not> personallyVirtuous person"
  shows "\<not> (\<forall> p. elder p \<longrightarrow> personallyVirtuous p)"
  using assms by blast

lemma the_appeal_to_the_common_seating_custom_in_james_requires_more_than_frequency_to_make_wealth_a_proper_ground_of_honor:
  fixes customary honorsWealthAlone appropriate :: "'a \<Rightarrow> bool"
    and seating :: "'a"
  assumes "customary seating \<and> honorsWealthAlone seating"
    "\<forall> a. customary a \<longrightarrow> appropriate a"
  shows "\<exists> a. honorsWealthAlone a \<and> appropriate a"
  using assms by blast

lemma honor_for_wealth_alone_fails_the_test_of_a_relevant_ground_in_the_gloss_on_james:
  fixes relevantGround :: "'g \<Rightarrow> bool"
    and office wealthAlone :: "'g"
  assumes "relevantGround office"
    "\<not> relevantGround wealthAlone"
  shows "office \<noteq> wealthAlone"
  using assms by (rule honor_due_to_a_public_office_can_differ_from_favor_for_personal_wealth)

lemma office_can_ground_a_sign_of_honor_without_attesting_the_holders_personal_moral_excellence:
  fixes representsOffice receivesHonor personallyVirtuous :: "'p \<Rightarrow> bool"
    and holder :: "'p"
  assumes "representsOffice holder"
    "\<forall> p. representsOffice p \<longrightarrow> receivesHonor p"
    "\<not> personallyVirtuous holder"
  shows "receivesHonor holder \<and> \<not> personallyVirtuous holder"
  using assms by blast

lemma placing_every_judgment_exclusively_under_commutative_justice_would_preclude_assessing_its_distributive_form:
  fixes commutativeMatter distributiveForm :: "'j \<Rightarrow> bool"
    and finding :: "'j"
  assumes "commutativeMatter finding"
    "\<forall> j. commutativeMatter j \<longrightarrow> \<not> distributiveForm j"
  shows "\<not> distributiveForm finding"
  using assms by blast

lemma different_amounts_assessed_for_different_injuries_can_follow_one_compensatory_standard:
  fixes amountDue paid :: "'c \<Rightarrow> nat"
    and first second :: "'c"
  assumes "amountDue first \<noteq> amountDue second"
    "paid first = amountDue first"
    "paid second = amountDue second"
  shows "paid first \<noteq> paid second"
  using assms by (rule a_personal_condition_can_change_the_amount_of_a_claim_while_the_rule_of_equal_recompense_stays_fixed)

lemma the_objection_from_sirach_requires_mercy_to_an_orphan_to_count_as_preference_in_the_merits_of_the_case:
  fixes mercyInCourt givesMeritsAdvantage :: "'a \<Rightarrow> bool"
    and assistance :: "'a"
  assumes "mercyInCourt assistance"
    "\<forall> a. mercyInCourt a \<longrightarrow> givesMeritsAdvantage a"
  shows "givesMeritsAdvantage assistance"
  using assms by blast

lemma the_proverb_against_respect_of_persons_applies_to_a_finding_that_favors_irrelevant_identity_over_equal_claims:
  fixes irrelevantFavor preservesEquality justFinding :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "irrelevantFavor caseInPoint"
    "\<forall> c. irrelevantFavor c \<longrightarrow> \<not> preservesEquality c"
    "\<forall> c. justFinding c \<longrightarrow> preservesEquality c"
  shows "\<not> justFinding caseInPoint"
  using assms by (rule a_finding_based_on_irrelevant_identity_fails_equal_judgment)

lemma a_judgment_on_commutative_restitution_can_itself_order_an_award_between_litigants:
  fixes decidesRestitution :: "'j \<Rightarrow> bool"
    and givesAwardTo :: "'j \<Rightarrow> 'p \<Rightarrow> bool"
    and debtor creditor :: "'p"
    and verdict :: "'j"
  assumes "decidesRestitution verdict"
    "givesAwardTo verdict creditor"
    "debtor \<noteq> creditor"
  shows "\<exists> j p. decidesRestitution j \<and> givesAwardTo j p \<and> debtor \<noteq> p"
  using assms by blast

lemma a_relevant_difference_in_the_assessed_injury_can_explain_different_rulings_under_one_impartial_rule:
  fixes relation :: "'i \<Rightarrow> 'r"
    and redress :: "'r \<Rightarrow> 'd"
    and first second :: "'i"
  assumes "relation first \<noteq> relation second"
    "\<forall> r s. redress r = redress s \<longrightarrow> r = s"
  shows "redress (relation first) \<noteq> redress (relation second)"
  using assms by (rule applying_one_rule_to_different_objective_relations_can_yield_different_measures_of_redress)

lemma sirachian_assistance_to_a_poor_litigant_may_be_given_within_the_limit_of_justice_stated_in_exodus:
  fixes assistsPoor prejudicesJustice allowedInCourt :: "'a \<Rightarrow> bool"
    and favor assistance :: "'a"
  assumes "prejudicesJustice favor"
    "\<forall> a. allowedInCourt a \<longrightarrow> \<not> prejudicesJustice a"
    "assistsPoor assistance \<and> allowedInCourt assistance"
  shows "(assistsPoor assistance \<and> allowedInCourt assistance) \<and> \<not> allowedInCourt favor"
  using assms by blast

end
