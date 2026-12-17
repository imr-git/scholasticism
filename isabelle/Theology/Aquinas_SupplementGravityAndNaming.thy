theory Aquinas_SupplementGravityAndNaming
  imports Aquinas_SupplementCareAndLastingCommitment
begin

lemma judahs_avoidance_of_one_wrong_does_not_order_the_two_offenses_by_moral_gravity:
  fixes deception other :: "'e"
    and avoids :: "'e \<Rightarrow> bool"
    and severity :: "'e \<Rightarrow> nat"
  assumes "avoids deception \<and> \<not> avoids other"
      "severity other < severity deception"
  shows "((\<exists> x y. avoids x \<and> \<not> avoids y)) \<and> severity other \<noteq> severity deception"
  using assms by auto

lemma the_absence_of_a_capital_statute_entails_absence_of_mortal_guilt_only_if_the_two_penalties_are_coextensive:
  fixes act :: "'e"
    and capitalUnderCivilStatute mortalInTheology :: "'e \<Rightarrow> bool"
  assumes "\<not> capitalUnderCivilStatute act"
      "(\<forall> x. mortalInTheology x \<longrightarrow> capitalUnderCivilStatute x)"
  shows "\<not> mortalInTheology act"
  using assms by blast

lemma a_comparison_of_two_kinds_of_vice_cannot_order_every_individual_act_without_a_uniform_rule_for_their_members:
  fixes spiritual carnal :: "'e"
    and venial mortal :: "'e \<Rightarrow> bool"
  assumes "venial spiritual \<and> mortal carnal"
      "(\<forall> x. venial x \<longrightarrow> \<not> mortal x)"
  shows "mortal carnal \<and> \<not> mortal spiritual"
  using assms by blast

lemma a_comparison_by_strength_of_inducement_would_determine_gravity_only_if_the_object_of_the_act_supplied_no_distinct_ground:
  fixes first second :: "'e"
    and inducement :: "'e \<Rightarrow> nat"
    and mortal :: "'e \<Rightarrow> bool"
  assumes "inducement second < inducement first"
      "\<not> mortal second"
      "(\<forall> x y. inducement y < inducement x \<longrightarrow> mortal x \<longrightarrow> mortal y)"
  shows "\<not> mortal first"
  using assms by blast

lemma the_contrary_from_first_corinthians_requires_a_rule_linking_exclusion_from_the_kingdom_to_mortal_fault:
  fixes caseAtIssue :: "'e"
    and listedAsExcluded mortalFault :: "'e \<Rightarrow> bool"
  assumes "listedAsExcluded caseAtIssue"
      "(\<forall> x. listedAsExcluded x \<longrightarrow> mortalFault x)"
  shows "mortalFault caseAtIssue"
  using assms by blast

lemma the_argument_from_the_word_crime_in_tobit_depends_on_a_technical_classification_of_that_term:
  fixes conduct :: "'e"
    and calledCrimen mortalFault :: "'e \<Rightarrow> bool"
  assumes "calledCrimen conduct"
      "(\<forall> x. calledCrimen x \<longrightarrow> mortalFault x)"
  shows "mortalFault conduct"
  using assms by blast

lemma avoiding_one_offense_and_yielding_to_another_is_consistent_with_a_difference_in_temptation_and_does_not_rank_the_objects:
  fixes deception other :: "'e"
    and givesIn :: "'e \<Rightarrow> bool"
    and inducement :: "'e \<Rightarrow> nat"
  assumes "\<not> givesIn deception \<and> givesIn other"
      "inducement deception < inducement other"
  shows "deception \<noteq> other \<and> inducement deception < inducement other"
  using assms by auto

lemma theft_as_classified_in_the_reply_is_a_counterexample_to_a_necessary_temporal_death_penalty_for_a_mortal_sin:
  fixes theft :: "'e"
    and mortalSin civilCapitalPenalty :: "'e \<Rightarrow> bool"
  assumes "mortalSin theft \<and> \<not> civilCapitalPenalty theft"
  shows "\<not> ((\<forall> x. mortalSin x \<longrightarrow> civilCapitalPenalty x))"
  using assms by blast

lemma a_venial_first_movement_and_a_mortal_deliberate_act_can_belong_to_the_same_general_kind_of_vice:
  fixes movement act :: "'e"
    and sameBroadKind :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and mortal :: "'e \<Rightarrow> bool"
  assumes "sameBroadKind movement act"
      "\<not> mortal movement \<and> mortal act"
  shows "(\<exists> x y. sameBroadKind x y \<and> \<not> mortal x \<and> mortal y)"
  using assms by blast

lemma a_mitigating_difference_in_inducement_can_coexist_with_a_graver_object_under_the_authors_priority_of_matter:
  fixes sexualAct food :: "'e"
    and inducement harmToAssociation :: "'e \<Rightarrow> nat"
  assumes "inducement food < inducement sexualAct"
      "harmToAssociation food < harmToAssociation sexualAct"
  shows "(inducement food < inducement sexualAct \<and> harmToAssociation food < harmToAssociation sexualAct) \<and> sexualAct \<noteq> food"
  using assms by auto

lemma the_care_interval_failure_supplies_the_missing_parental_injury_in_the_classification_by_charity:
 fixes end_of_commitment end_of_care :: nat
 assumes shorter: "end_of_commitment < end_of_care"
   and care_principle: "\<not> (\<forall>t. t < end_of_care \<longrightarrow> t < end_of_commitment) \<Longrightarrow> injures_required_care"
   and moral_principle: "injures_required_care \<Longrightarrow> contrary_to_charity"
 shows "contrary_to_charity"
 using moral_principle care_principle a_shorter_commitment_cannot_cover_all_the_times_when_nurture_and_instruction_are_required[OF shorter] by blast

lemma dispensing_a_derived_precept_does_not_entail_a_power_to_dispense_every_precept_classified_as_natural:
  fixes first second :: "'e"
    and naturalRule dispensable :: "'e \<Rightarrow> bool"
  assumes "naturalRule first \<and> naturalRule second"
      "dispensable first \<and> \<not> dispensable second"
  shows "(naturalRule first \<and> naturalRule second) \<and> first \<noteq> second"
  using assms by auto

lemma the_case_of_enslavement_excludes_marital_standing_only_if_the_two_statuses_are_assumed_incompatible_in_every_respect:
  fixes person :: "'e"
    and enslaved standsAsWife :: "'e \<Rightarrow> bool"
  assumes "enslaved person"
      "(\<forall> x. enslaved x \<longrightarrow> \<not> standsAsWife x)"
  shows "\<not> standsAsWife person"
  using assms by blast

lemma the_exclusion_of_ishmael_from_inheritance_would_decide_hagars_status_only_if_every_child_of_a_wife_were_an_heir:
  fixes hagar ishmael :: "'e"
    and wife childHeir :: "'e \<Rightarrow> bool"
  assumes "\<not> childHeir ishmael"
      "wife hagar \<longrightarrow> childHeir ishmael"
  shows "\<not> wife hagar"
  using assms by blast

lemma the_decalogue_argument_needs_the_inclusion_of_the_particular_case_under_the_prohibition:
  fixes arrangement :: "'e"
    and fallsUnderCommand everPermitted :: "'e \<Rightarrow> bool"
  assumes "fallsUnderCommand arrangement"
      "(\<forall> x. fallsUnderCommand x \<longrightarrow> \<not> everPermitted x)"
  shows "\<not> everPermitted arrangement"
  using assms by blast

lemma the_parity_argument_attributed_to_ambrose_transmits_the_stated_restriction_in_the_comparable_case:
  fixes husband wife :: "'e"
    and permittedInThisRespect :: "'e \<Rightarrow> bool"
  assumes "\<not> permittedInThisRespect wife"
      "permittedInThisRespect husband \<longrightarrow> permittedInThisRespect wife"
  shows "\<not> permittedInThisRespect husband"
  using assms by blast

lemma the_derived_precept_concession_cannot_extend_to_a_case_classified_under_primary_precepts:
  fixes pluralMarriage unmarriedUnion :: "'e"
    and withinDispensableClass :: "'e \<Rightarrow> bool"
  assumes "withinDispensableClass pluralMarriage"
      "\<not> withinDispensableClass unmarriedUnion"
  shows "pluralMarriage \<noteq> unmarriedUnion"
  using assms by auto

lemma standing_as_a_wife_relative_to_a_lasting_household_bond_can_coexist_with_the_lack_of_equal_social_standing_in_the_authors_account:
  fixes woman :: "'e"
    and durableBond equalHouseholdStanding :: "'e \<Rightarrow> bool"
  assumes "durableBond woman \<and> \<not> equalHouseholdStanding woman"
  shows "\<not> ((\<forall> p. durableBond p \<longrightarrow> equalHouseholdStanding p))"
  using assms by blast

lemma the_two_scriptural_counterexamples_show_that_neither_free_birth_nor_servile_birth_determines_inheritance_in_these_narratives:
  fixes esau jacobsChild :: "'e"
    and bornOfFreeWoman bornOfEnslavedWoman heir :: "'e \<Rightarrow> bool"
  assumes "bornOfFreeWoman esau \<and> \<not> heir esau"
      "bornOfEnslavedWoman jacobsChild \<and> heir jacobsChild"
  shows "\<not> ((\<forall> x. bornOfFreeWoman x \<longrightarrow> heir x)) \<and> \<not> ((\<forall> x. bornOfEnslavedWoman x \<longrightarrow> \<not> heir x))"
  using assms by blast

lemma narrative_occurrence_and_an_exception_to_a_derived_rule_do_not_supply_dispensation_from_a_primary_rule:
 assumes "recorded unapproved" "\<not> approved unapproved"
 shows "(\<not> (\<forall>e. recorded e \<longrightarrow> approved e)) \<and> \<not> permitted_as_exceptional_dispensation PrimaryPrecept need grant"
 using assms by auto

end
