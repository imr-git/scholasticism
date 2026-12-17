theory Common_Moral_Principles_Exceptional_Cases_And_Renewal_Of_Judgment
  imports Lombard_Consent_And_Free_Judgment_Arguments Lombard_Providence The_Habit_Of_Principles_And_The_Many_Precepts_Of_One_Practical_Reason
begin

lemma not_obeying_the_gospel_excludes_possession_of_natural_law_only_if_everyone_with_natural_law_must_obey_the_gospel_as_a_whole:
  fixes hearer :: "'p"
    and hasNaturalLaw obeysGospel :: "'p \<Rightarrow> bool"
  assumes "\<not> obeysGospel hearer"
    "\<forall> p. hasNaturalLaw p \<longrightarrow> obeysGospel p"
  shows "\<not> (\<forall> p. hasNaturalLaw p)"
  using assms by blast

lemma the_golden_rule_in_gratians_definition_exemplifies_natural_right_in_scripture_without_making_every_revealed_teaching_natural:
  fixes reciprocity mystery :: "'t"
    and natural revealed :: "'t \<Rightarrow> bool"
  assumes "natural reciprocity"
    "\<forall> t. natural t \<longrightarrow> revealed t"
    "revealed mystery \<and> \<not> natural mystery"
  shows "(natural reciprocity \<and> revealed reciprocity) \<and> \<not> (\<forall> t. revealed t \<longrightarrow> natural t)"
  using assms by blast

lemma the_variability_of_a_just_determination_challenges_an_invariant_natural_law_only_if_every_just_determination_is_a_first_principle:
  fixes first second :: "'c"
    and justHere :: "'c \<Rightarrow> bool"
  assumes "justHere first \<and> \<not> justHere second"
  shows "\<not> (\<forall> c d. justHere c \<longrightarrow> justHere d)"
  using assms by blast

lemma an_exception_to_the_ordinary_rule_of_returning_a_deposit_leaves_the_requirement_of_rational_action_in_force:
  fixes uncommon :: "'c"
    and deposit harmful due subjectToReason :: "'c \<Rightarrow> bool"
  assumes "deposit uncommon"
    "harmful uncommon"
    "\<forall> c. harmful c \<longrightarrow> \<not> due c"
    "\<forall> c. subjectToReason c"
  shows "subjectToReason uncommon \<and> \<not> (\<forall> c. deposit c \<longrightarrow> due c)"
proof -
  note exceptional = exception_to_returning_a_deposit_leaves_the_common_principle[where dangerousCase=uncommon and deposit=deposit and harmfulReturn=harmful and dueReturn=due, OF assms(1-3)]
  from exceptional assms(4) show ?thesis by blast
qed

lemma different_dominant_inclinations_generate_incompatible_standards_only_if_each_persons_strongest_inclination_sets_the_entire_standard:
  fixes first second :: "'p"
    and inclination standard :: "'p \<Rightarrow> 'g"
  assumes "inclination first \<noteq> inclination second"
    "\<forall> p. standard p = inclination p"
  shows "standard first \<noteq> standard second"
  using assms by metis

lemma diverse_inclinations_of_different_people_can_remain_under_one_requirement_of_rational_direction:
  fixes first second :: "'p"
    and impulse :: "'p \<Rightarrow> 'g"
    and regulatedByReason :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "impulse first \<noteq> impulse second"
    "\<forall> p. regulatedByReason p (impulse p)"
  shows "(regulatedByReason first (impulse first) \<and> regulatedByReason second (impulse second)) \<and> first \<noteq> second"
  using assms by metis

lemma isidores_common_right_applies_the_same_natural_rule_across_two_nations_without_requiring_one_civic_enactment:
  fixes first second :: "'n"
    and rule :: "'r"
    and natural :: "'r \<Rightarrow> bool"
    and inForce :: "'n \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "natural rule"
    "\<forall> n r. natural r \<longrightarrow> inForce n r"
  shows "inForce first rule \<and> inForce second rule"
  using assms by blast

lemma caesars_qualification_about_outside_the_community_restricts_the_historical_example_of_an_obscured_secondary_judgment:
  fixes outside inside :: "'c"
    and foreignContext disapproved wrongful :: "'c \<Rightarrow> bool"
  assumes "foreignContext outside \<and> \<not> foreignContext inside"
    "\<forall> c. foreignContext c \<longrightarrow> \<not> disapproved c"
    "wrongful outside"
  shows "(wrongful outside \<and> \<not> disapproved outside) \<and> outside \<noteq> inside \<and> \<not> (\<forall> c. wrongful c \<longrightarrow> disapproved c)"
  using assms by metis

lemma the_gloss_on_sirachs_written_law_implies_a_change_in_natural_law_if_the_object_corrected_is_the_rule_itself:
  fixes naturalLaw :: "'x"
    and corrected changed :: "'x \<Rightarrow> bool"
  assumes "corrected naturalLaw"
    "\<forall> x. corrected x \<longrightarrow> changed x"
  shows "changed naturalLaw"
  using assms by blast

lemma addition_of_written_instruction_and_correction_of_a_persons_error_are_two_distinct_ways_to_speak_of_repairing_natural_law:
  fixes before after :: "'t"
    and deed :: "'a"
    and approved wrong :: "'t \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "approved before deed \<and> \<not> approved after deed"
    "\<forall> t. wrong t deed"
  shows "(wrong before deed \<and> wrong after deed) \<and> before \<noteq> after \<and> \<not> (\<forall> t a. approved t a \<longrightarrow> \<not> wrong t a)"
  using assms by metis

lemma the_scriptural_cases_would_exhibit_a_changed_precept_if_the_morally_defining_circumstances_were_identical_at_both_times:
  fixes event :: "'a"
    and forbidden prescribed :: "'a \<Rightarrow> bool"
  assumes "forbidden event \<and> prescribed event"
  shows "\<not> (\<forall> a. prescribed a \<longrightarrow> \<not> forbidden a)"
  using assms by blast

lemma the_exceptional_biblical_narratives_require_distinguishing_the_command_from_its_completion_and_the_property_from_taking_without_the_owners_will:
  fixes trial transfer :: "'a"
    and commands decrees occurs consent theft :: "'a \<Rightarrow> bool"
  assumes "commands trial"
    "\<not> occurs trial"
    "\<forall> a. decrees a \<longrightarrow> occurs a"
    "consent transfer"
    "\<forall> a. theft a \<longrightarrow> \<not> consent a"
  shows "(\<exists> a. commands a \<and> \<not> decrees a) \<and> (consent transfer \<and> \<not> theft transfer) \<and> \<not> (\<forall> a. commands a \<longrightarrow> decrees a)"
proof -
  note genesis = command_to_abraham_is_not_a_decree_of_completion[where immolation=trial and commands=commands and decrees=decrees and occurs=occurs, OF assms(1-3)]
  from genesis assms(4,5) show ?thesis by blast
qed

lemma legal_division_of_property_challenges_common_possession_as_an_unchangeable_precept_only_if_the_original_common_condition_commanded_its_permanence:
  fixes earlier later :: "'t"
    and commonPossession :: "'t \<Rightarrow> bool"
  assumes "commonPossession earlier \<and> \<not> commonPossession later"
  shows "\<not> (\<forall> s t. commonPossession s \<longrightarrow> commonPossession t)"
  using assms by blast

lemma the_invention_of_clothing_shows_why_natures_not_introducing_a_determination_does_not_make_introducing_it_a_violation:
  fixes clothing :: "'x"
    and givenByNature introduced forbidden :: "'x \<Rightarrow> bool"
  assumes "introduced clothing \<and> \<not> givenByNature clothing"
    "\<not> forbidden clothing"
  shows "(introduced clothing \<and> \<not> givenByNature clothing) \<and> \<not> (\<forall> x. \<not> givenByNature x \<longrightarrow> forbidden x)"
  using assms by blast

lemma gratians_claim_of_immutability_preserves_the_same_natural_right_across_a_later_time:
  fixes beginning later :: "'t"
    and norm :: "'n"
    and natural :: "'n \<Rightarrow> bool"
    and inForce :: "'t \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "inForce beginning norm"
    "natural norm"
    "\<forall> n t. natural n \<longrightarrow> inForce beginning n \<longrightarrow> inForce t n"
  shows "inForce beginning norm \<and> inForce later norm"
  using assms by blast

lemma the_pauline_gloss_on_a_law_rewritten_by_grace_supports_the_possibility_of_erasure_for_the_content_it_says_had_been_erased:
  fixes rule :: "'n"
    and erased reinscribed natural :: "'n \<Rightarrow> bool"
  assumes "erased rule \<and> reinscribed rule"
    "natural rule"
  shows "(\<exists> n. natural n \<and> erased n) \<and> (\<exists> n. erased n \<and> reinscribed n)"
  using assms by blast

lemma a_failed_application_by_one_who_knows_the_wrong_and_a_renewed_agent_with_faith_distinguish_particular_failure_from_total_erasure:
  fixes wrong right :: "'c"
    and good evil :: "'a"
    and chosen :: "'c \<Rightarrow> 'a"
    and judgesGood judgesEvil :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and aided written liable saved faith :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. judgesGood c good \<and> judgesEvil c evil"
    "\<forall> c a. judgesEvil c a \<longrightarrow> \<not> judgesGood c a"
    "chosen wrong = evil"
    "chosen right = good"
    "\<forall> c. chosen c = good \<longrightarrow> aided c"
    "\<not> written wrong"
    "\<forall> c. judgesEvil c (chosen c) \<longrightarrow> liable c"
    "saved right"
    "\<forall> c. saved c \<longrightarrow> aided c \<and> faith c"
  shows "(judgesGood wrong good \<and> judgesEvil wrong (chosen wrong) \<and> liable wrong \<and> \<not> written wrong) \<and> (chosen right = good \<and> aided right \<and> faith right) \<and> chosen wrong \<noteq> good"
proof -
  note readings = the_absence_of_the_written_law_does_not_excuse_a_recognized_wrong_or_supply_the_grace_and_faith_of_the_salvific_reading[where wrong=wrong and right=right and good=good and evil=evil and chosen=chosen and judgesGood=judgesGood and judgesEvil=judgesEvil and aided=aided and hasWritten=written and liable=liable and saved=saved and hasFaith=faith, OF assms]
  from readings assms(1,2) show ?thesis by metis
qed

lemma the_loss_of_grace_implies_loss_of_natural_principles_only_if_greater_efficacy_entails_greater_permanence:
  fixes grace nature :: "'r"
    and moreEffective :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and lost :: "'r \<Rightarrow> bool"
  assumes "moreEffective grace nature"
    "lost grace"
    "\<forall> a b. moreEffective a b \<longrightarrow> lost a \<longrightarrow> lost b"
  shows "lost nature"
  using assms by blast

lemma grace_can_be_more_efficacious_and_a_natural_principle_more_permanent_because_essentiality_and_efficacy_measure_different_things:
  fixes grace nature :: "'r"
    and moreEffective :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and essential lost :: "'r \<Rightarrow> bool"
  assumes "moreEffective grace nature"
    "essential nature"
    "\<forall> r. essential r \<longrightarrow> \<not> lost r"
    "lost grace"
  shows "(moreEffective grace nature \<and> lost grace \<and> \<not> lost nature) \<and> \<not> (\<forall> a b. moreEffective a b \<longrightarrow> lost a \<longrightarrow> lost b)"
  using assms by blast

lemma a_statute_proclaiming_a_wrong_as_just_establishes_a_discrepancy_in_the_legislators_judgment:
  fixes act :: "'a"
    and deemedJust naturallyJust :: "'a \<Rightarrow> bool"
  assumes "deemedJust act"
    "\<not> naturallyJust act"
  shows "\<not> (\<forall> a. deemedJust a \<longrightarrow> naturallyJust a)"
  using assms by blast

lemma an_unjust_statute_opposed_to_a_secondary_precept_can_coexist_with_retention_of_the_common_principle:
  fixes first secondary :: "'n"
    and recognized natural :: "'n \<Rightarrow> bool"
  assumes "recognized first \<and> natural first"
    "\<not> recognized secondary \<and> natural secondary"
  shows "(\<exists> n. natural n \<and> \<not> recognized n) \<and> (\<exists> n. natural n \<and> recognized n) \<and> first \<noteq> secondary"
  using assms by metis

lemma the_thief_who_objects_to_being_robbed_exhibits_recognition_of_a_norm_even_while_his_own_deed_violates_it:
  fixes thief :: "'p"
    and violates objectsWhenVictim recognizes :: "'p \<Rightarrow> bool"
  assumes "violates thief"
    "objectsWhenVictim thief"
    "\<forall> p. objectsWhenVictim p \<longrightarrow> recognizes p"
  shows "(violates thief \<and> recognizes thief) \<and> \<not> (\<forall> p. violates p \<longrightarrow> \<not> recognizes p)"
  using assms by blast

end
