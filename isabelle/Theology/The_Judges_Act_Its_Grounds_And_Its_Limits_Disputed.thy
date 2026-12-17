theory The_Judges_Act_Its_Grounds_And_Its_Limits_Disputed
  imports Consent_Material_Inequality_And_Culpability_Disputed Justice_And_Judgment
begin

lemma assigning_a_judgment_only_to_its_cognitive_power_would_exclude_attribution_to_the_virtue_of_the_will:
  fixes cognitive fromPrudence fromJustice :: "'a \<Rightarrow> bool"
    and verdict :: "'a"
  assumes "cognitive verdict"
    "\<forall> a. cognitive a \<longrightarrow> fromPrudence a"
    "\<forall> a. fromPrudence a \<longrightarrow> \<not> fromJustice a"
  shows "\<not> fromJustice verdict"
  using assms by blast

lemma pauls_account_of_the_spiritual_person_and_charity_yields_a_spiritual_judgment_but_needs_a_further_premise_to_exclude_justice:
  fixes hasCharity spiritual judgesSpiritually :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasCharity person"
    "\<forall> p. hasCharity p \<longrightarrow> spiritual p"
    "\<forall> p. spiritual p \<longrightarrow> judgesSpiritually p"
  shows "judgesSpiritually person"
  using assms by blast

lemma each_virtues_capacity_for_right_judgment_in_its_own_matter_excludes_an_unrestricted_monopoly_of_judgment_by_justice:
  fixes judgesOwnMatter :: "'v \<Rightarrow> bool"
    and temperance justice :: "'v"
  assumes "judgesOwnMatter temperance"
    "temperance \<noteq> justice"
  shows "\<not> (\<forall> v. judgesOwnMatter v \<longrightarrow> v = justice)"
  using assms by blast

lemma the_existence_of_just_people_without_judicial_office_challenges_the_claim_that_every_just_person_rules_publicly:
  fixes just personInOffice givesVerdict :: "'p \<Rightarrow> bool"
    and subjectPerson :: "'p"
  assumes "just subjectPerson \<and> \<not> personInOffice subjectPerson"
    "\<forall> p. givesVerdict p \<longrightarrow> personInOffice p"
  shows "\<not> (\<forall> p. just p \<longrightarrow> givesVerdict p)"
  using assms by blast

lemma the_psalmists_movement_from_justice_to_judgment_admits_the_reading_of_a_disposition_coming_to_expression_in_a_verdict:
  fixes just :: "'p \<Rightarrow> bool"
    and determinesDue :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and caseInPoint :: "'a"
    and person :: "'p"
  assumes "just person"
    "\<forall> p. just p \<longrightarrow> determinesDue p caseInPoint"
  shows "\<exists> p. just p \<and> determinesDue p caseInPoint"
  using assms by blast

lemma a_judgment_can_come_from_justice_as_disposition_and_from_prudence_as_the_power_that_pronounces_it:
  fixes inclines pronounces :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and justice prudence :: "'h"
    and verdict :: "'a"
  assumes "inclines justice verdict"
    "pronounces prudence verdict"
    "justice \<noteq> prudence"
  shows "\<exists> v w. v \<noteq> w \<and> inclines v verdict \<and> pronounces w verdict"
  using assms by blast

lemma charity_can_ground_the_affinity_through_which_wisdom_judges_by_divine_rules:
  fixes lovesGod hasAffinity judgesThroughAffinity :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "lovesGod person"
    "\<forall> p. lovesGod p \<longrightarrow> hasAffinity p"
    "\<forall> p. hasAffinity p \<longrightarrow> judgesThroughAffinity p"
  shows "hasAffinity person \<and> judgesThroughAffinity person"
  using assms by (rule the_role_of_charity_as_cause_of_connatural_judgment_explains_the_affective_language_ascribed_to_augustine)

lemma being_responsible_for_ones_own_conduct_does_not_give_public_jurisdiction_over_a_second_person:
  fixes directsOwn mayJudgeOthers holdsOffice :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "directsOwn person"
    "\<not> holdsOffice person"
    "\<forall> p. mayJudgeOthers p \<longrightarrow> holdsOffice p"
  shows "directsOwn person \<and> \<not> mayJudgeOthers person"
  using assms by (rule a_person_can_be_responsible_for_their_own_conduct_without_holding_office_over_others)

lemma execution_of_a_just_obligation_by_a_subject_and_public_declaration_of_it_are_distinct_offices:
  fixes directs executes rendersDue :: "'p \<Rightarrow> bool"
    and subjectPerson :: "'p"
  assumes "executes subjectPerson \<and> \<not> directs subjectPerson"
    "\<forall> p. executes p \<longrightarrow> rendersDue p"
  shows "rendersDue subjectPerson \<and> \<not> directs subjectPerson"
  using assms by (rule the_person_who_executes_a_just_order_can_render_the_due_without_issuing_the_order)

lemma taking_matthews_warning_to_cover_every_act_of_judgment_would_imply_an_unrestricted_prohibition:
  fixes rendersVerdict underWarning licit :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. rendersVerdict a \<longrightarrow> underWarning a"
    "\<forall> a. underWarning a \<longrightarrow> \<not> licit a"
  shows "\<forall> a. rendersVerdict a \<longrightarrow> \<not> licit a"
  using assms by blast

lemma pauls_reference_to_anothers_servant_would_exclude_human_judgment_if_the_divine_lordship_ruled_out_delegation:
  fixes divineServant :: "'p \<Rightarrow> bool"
    and mayJudge :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and humanJudge :: "'p"
  assumes "\<forall> p. divineServant p"
    "\<forall> p. divineServant p \<longrightarrow> \<not> mayJudge humanJudge p"
  shows "\<forall> p. \<not> mayJudge humanJudge p"
  using assms by blast

lemma reading_romans_on_the_sinner_who_judges_as_disqualifying_every_sinner_yields_a_universal_exclusion_with_first_john:
  fixes sinner mayJudge :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. sinner p"
    "\<forall> p. sinner p \<longrightarrow> \<not> mayJudge p"
  shows "\<forall> p. \<not> mayJudge p"
  using assms by blast

lemma deuteronomys_command_to_appoint_judges_and_judge_justly_supports_the_possibility_of_a_right_judgment:
  fixes appointed :: "'p \<Rightarrow> bool"
    and judgesJustly :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and judgesUnderCommission :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and official :: "'p"
    and ruling :: "'a"
  assumes "appointed official"
    "judgesJustly official ruling"
    "\<forall> p a. appointed p \<longrightarrow> judgesJustly p a \<longrightarrow> judgesUnderCommission p a"
  shows "\<exists> p a. judgesUnderCommission p a"
  using assms by blast

lemma matthews_warning_against_rash_judgment_can_prohibit_a_verdict_about_a_hidden_intention_on_slender_evidence:
  fixes slightOnly sufficientEvidence warrantedCondemnation :: "'c \<Rightarrow> bool"
    and doubtful :: "'c"
  assumes "slightOnly doubtful"
    "\<forall> c. slightOnly c \<longrightarrow> \<not> sufficientEvidence c"
    "\<forall> c. warrantedCondemnation c \<longrightarrow> sufficientEvidence c"
  shows "\<not> warrantedCondemnation doubtful"
  using assms by (rule slight_indications_do_not_warrant_a_definitive_condemnation)

lemma a_judge_can_exercise_ministerial_authority_under_the_divine_judgment_named_in_deuteronomy:
  fixes commissioned exercisesOfficiaryAuthority originalSource :: "'p \<Rightarrow> bool"
    and official :: "'p"
  assumes "commissioned official"
    "\<forall> p. commissioned p \<longrightarrow> exercisesOfficiaryAuthority p"
    "\<not> originalSource official"
  shows "exercisesOfficiaryAuthority official \<and> \<not> originalSource official"
  using assms by blast

lemma the_public_scandal_of_a_fault_and_the_private_obligation_of_office_are_distinct_conditions_in_the_reply:
  fixes hiddenFault dutyToJudge actsHumbly qualifiedPermission :: "'p \<Rightarrow> bool"
    and official :: "'p"
  assumes "hiddenFault official \<and> dutyToJudge official"
    "actsHumbly official"
    "\<forall> p. hiddenFault p \<longrightarrow> dutyToJudge p \<longrightarrow> actsHumbly p \<longrightarrow> qualifiedPermission p"
  shows "dutyToJudge official \<and> qualifiedPermission official"
  using assms by blast

end
